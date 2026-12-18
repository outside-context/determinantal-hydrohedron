#!/usr/bin/env python3
"""Independent Zero-Dependency Verifier for determinantal-hydrohedron-v9.

Pure Python 3 (>= 3.9) standard library by default (zero third-party imports
required); optional `--with-arb` enables Suite 6 (Method 2 native `python-flint`
Arb ball enclosures refined to certified complex and radial root-ball
half-widths < 1e-70 at 80-digit working precision, exact square-free discriminant
verification, and 3,072 interval Rouche sheet-separation inequalities certifying
R_phys(V_*, H_*) = |w_0|^{1/2} exact, using the live-parsed Lean N5_P_int
polynomial directly and zero `float()` casts in any comparison). Contains ZERO
bare `assert` statements so every check remains active under `python3 -B -O`.

Usage:
    python3 -B -O verify.py
    python3 -B -O verify.py --with-arb
"""

from __future__ import annotations

import argparse
import cmath
import json
import math
import pathlib
import re
import sys
from fractions import Fraction
from itertools import permutations
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent


class VerificationError(RuntimeError):
    """Raised whenever any verification check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


# ---------------------------------------------------------------------------
# Exact Rational Linear Algebra & Machin pi Enclosure (Pure Stdlib)
# ---------------------------------------------------------------------------

def machin_pi_bracket(terms: int = 12) -> tuple[Fraction, Fraction]:
    """Self-proving rational bracket pi_lo < pi < pi_hi via Machin's formula:
        pi/4 = 4 arctan(1/5) - arctan(1/239)
    Using alternating-series truncation error bounds.
    """
    def arctan_bracket(inv_x: int, n_pairs: int) -> tuple[Fraction, Fraction]:
        # Partial sum of 2*n_pairs terms is a strict lower bound (last term negative);
        # adding the (2*n_pairs)-th positive term gives a strict upper bound.
        s = Fraction(0)
        p = Fraction(1, inv_x)
        inv_x2 = Fraction(1, inv_x * inv_x)
        for k in range(2 * n_pairs):
            term = p / (2 * k + 1)
            s = s + term if k % 2 == 0 else s - term
            p *= inv_x2
        lo = s
        hi = s + p / (4 * n_pairs + 1)
        return lo, hi

    a5_lo, a5_hi = arctan_bracket(5, terms)
    a239_lo, a239_hi = arctan_bracket(239, max(4, terms // 2))
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    require(pi_lo < pi_hi, "Machin pi bracket inverted")
    return pi_lo, pi_hi


def mat_mul_frac(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k_dim, n = len(A), len(A[0]), len(B[0])
    return [
        [sum(A[i][k] * B[k][j] for k in range(k_dim)) for j in range(n)]
        for i in range(m)
    ]


def mat_trans_frac(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def det_frac(M: list[list[Fraction]]) -> Fraction:
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        p = A[i][i]
        det *= p
        for r in range(i + 1, n):
            f = A[r][i] / p
            if f != 0:
                for c in range(i, n):
                    A[r][c] -= f * A[i][c]
    return det


def inv_frac(M: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(M)
    aug = [
        [M[i][j] for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for i in range(n):
        piv = next((r for r in range(i, n) if aug[r][i] != 0), None)
        require(piv is not None, "Singular matrix in inv_frac")
        if piv != i:
            aug[i], aug[piv] = aug[piv], aug[i]
        p = aug[i][i]
        for c in range(2 * n):
            aug[i][c] /= p
        for r in range(n):
            if r != i and aug[r][i] != 0:
                f = aug[r][i]
                for c in range(2 * n):
                    aug[r][c] -= f * aug[i][c]
    return [row[n:] for row in aug]


def is_sym_pd_frac(M: list[list[Fraction]]) -> bool:
    """Sylvester leading-principal-minor criterion for strict positive definiteness."""
    n = len(M)
    for i in range(n):
        for j in range(n):
            if M[i][j] != M[j][i]:
                return False
    for k in range(1, n + 1):
        sub = [[M[i][j] for j in range(k)] for i in range(k)]
        if det_frac(sub) <= 0:
            return False
    return True


def is_sym_psd_frac(M: list[list[Fraction]]) -> bool:
    """Exact rational LDL^T / symmetric pivoting check for positive semidefiniteness."""
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False
    for i in range(n):
        piv = max(range(i, n), key=lambda r: A[r][r])
        if A[piv][piv] < 0:
            return False
        if A[piv][piv] == 0:
            for r in range(i, n):
                for c in range(i, n):
                    if A[r][c] != 0:
                        return False
            return True
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            for r in range(n):
                A[r][i], A[r][piv] = A[r][piv], A[r][i]
        d = A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / d
            if f != 0:
                for c in range(i + 1, n):
                    A[r][c] -= f * A[i][c]
        for r in range(i + 1, n):
            A[r][i] = Fraction(0)
            A[i][r] = Fraction(0)
    return True


def feshbach_jet_frac(
    V: list[list[Fraction]],
    H: list[list[Fraction]],
    order: int,
) -> list[Fraction]:
    """Exact rational Feshbach perturbation jet (lambda_1, ..., lambda_order)
    of (H + z V - lambda(z) I) psi(z) = 0 with psi_0 = e_0, <e_0, psi_n> = delta_{n,0}.
    """
    n = len(V)
    require(len(H) == n and H[0][0] == 0, "Invalid pencil dimensions or H_00 != 0")
    for i in range(n):
        require(H[i][0] == 0 and H[0][i] == 0, "H is not block-diagonal 0 (+) H_perp")
    H_perp = [[H[i][j] for j in range(1, n)] for i in range(1, n)]
    H_inv = inv_frac(H_perp)

    psi: list[list[Fraction]] = [[Fraction(1 if i == 0 else 0) for i in range(n)]]
    lams: list[Fraction] = []
    for k in range(1, order + 1):
        # V * psi_{k-1}
        v_prev = [sum(V[i][j] * psi[k - 1][j] for j in range(n)) for i in range(n)]
        lam_k = v_prev[0]
        lams.append(lam_k)
        # RHS in e_0^perp: -P_perp V psi_{k-1} + sum_{j=1}^{k-1} lam_j psi_{k-j}
        rhs = [-v_prev[i] for i in range(1, n)]
        for j in range(1, k):
            lj = lams[j - 1]
            pkj = psi[k - j]
            for idx in range(n - 1):
                rhs[idx] += lj * pkj[idx + 1]
        psi_perp = [sum(H_inv[r][c] * rhs[c] for c in range(n - 1)) for r in range(n - 1)]
        psi.append([Fraction(0)] + psi_perp)
    return lams


# ---------------------------------------------------------------------------
# Suite 1: Certified Exact Rational 5x5 Nonreversible Separation Witness (Path 1)
# ---------------------------------------------------------------------------

def default_N5_data() -> dict[str, Any]:
    return {
        "B_f": [
            [Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0)],
        ],
        "HE_f": Fraction(1),
        "v1": [Fraction(-8, 25), Fraction(23, 25), Fraction(-3, 25)],
        "v2": [Fraction(1, 25), Fraction(1, 25), Fraction(2, 25)],
        "eps": Fraction(1, 625),
        "k_skew": (Fraction(0), Fraction(-5, 25), Fraction(-18, 25)),
        "R_rat": Fraction(284881, 1000000),
        "HO_int_expected": [[66, -183, -99], [-183, 531, -517], [151, 383, 14]],
        "D_expected": Fraction(25680625, 8450703),
        "beta4_expected": Fraction(-8780344227207143359375, 603501725401045578927),
        "rho2_expected": Fraction(938875, 92),
    }


def schur_cohn_check_exact(prim_coeffs: list[int], r_num: int, r_den: int) -> list[Fraction | None]:
    """Pure-Z d-step Schur-Cohn disk exclusion for prim_coeffs((r_num/r_den)^2 X) on |X| <= 1.

    Performs strictly exact integer arithmetic throughout (zero floating-point operations)
    and returns exact rational ratios |a_0|/|a_d| (or None if a_d == 0).
    """
    deg = len(prim_coeffs) - 1
    require(deg >= 1 and prim_coeffs[0] != 0, "Degenerate polynomial in Schur-Cohn")
    qn, qd = r_num * r_num, r_den * r_den
    sc = [prim_coeffs[i] * (qn ** i) * (qd ** (deg - i)) for i in range(deg + 1)]
    g = math.gcd(*[abs(x) for x in sc])
    require(g > 0, "Zero polynomial in Schur-Cohn")
    sc = [x // g for x in sc]
    ratios: list[Fraction | None] = []
    for step in range(deg, 0, -1):
        a0, ad = sc[0], sc[step]
        require(a0 * a0 > ad * ad, f"Schur-Cohn failed at degree {step}: a0^2 <= ad^2")
        ratios.append(Fraction(abs(a0), abs(ad)) if ad != 0 else None)
        nxt = [a0 * sc[j] - ad * sc[step - j] for j in range(step)]
        gn = math.gcd(*[abs(x) for x in nxt])
        require(gn > 0, f"Schur-Cohn collapsed to zero at step {step}")
        sc = [x // gn for x in nxt]
    require(len(sc) == 1 and sc[0] != 0, "Schur-Cohn final constant is zero")
    return ratios


def parse_lean_bivariate_poly(lean_src: str, def_name: str) -> dict[tuple[int, int], int]:
    """Parse an explicit Lean polynomial `def <def_name> ... (lam w : K) : K := ...`
    directly from `lean/DeterminantalHydrohedron.lean` into `{(deg_lam, deg_w): int_coeff}`.
    Fails closed if the definition is missing or contains any unparseable term.
    """
    pat = re.compile(
        rf"^def\s+{re.escape(def_name)}\b[^\n]*:=\s*\n(.*?)(?=\n\s*\n|\ndef\s|\ntheorem\s|\Z)",
        flags=re.MULTILINE | re.DOTALL,
    )
    m = pat.search(lean_src)
    require(m is not None, f"Could not find Lean definition `{def_name}`")
    body = " ".join(m.group(1).split())
    terms = [t.strip() for t in body.split("+")]
    require(len(terms) > 0, f"Empty Lean polynomial `{def_name}`")
    term_re = re.compile(
        r"^\(\s*(-?\d+)\s*:\s*K\s*\)(?:\s*\*\s*\(?([A-Za-z0-9^*\s]+?)\)?)?$"
    )
    out: dict[tuple[int, int], int] = {}
    for term in terms:
        tm = term_re.match(term)
        require(tm is not None, f"Unparseable term in Lean `{def_name}`: {term!r}")
        coeff = int(tm.group(1))
        mon = (tm.group(2) or "").strip()
        dl, dw = 0, 0
        if mon:
            for fac in [f.strip() for f in mon.split("*")]:
                if fac == "lam":
                    dl += 1
                elif fac == "w":
                    dw += 1
                elif fac.startswith("lam^"):
                    dl += int(fac[4:])
                elif fac.startswith("w^"):
                    dw += int(fac[2:])
                else:
                    raise VerificationError(f"Unexpected monomial factor {fac!r} in Lean `{def_name}`")
        key = (dl, dw)
        require(key not in out, f"Duplicate monomial lam^{dl} w^{dw} in Lean `{def_name}`")
        out[key] = coeff
    return out


def parse_lean_int_list(lean_src: str, def_name: str) -> list[int]:
    """Parse an explicit Lean `def <def_name> : List Int := [ ... ]` directly from Lean source."""
    pat = re.compile(
        rf"^def\s+{re.escape(def_name)}\s*:\s*List\s+Int\s*:=\s*\[(.*?)\]",
        flags=re.MULTILINE | re.DOTALL,
    )
    m = pat.search(lean_src)
    require(m is not None, f"Could not find Lean List Int definition `{def_name}`")
    raw_items = [x.strip() for x in m.group(1).split(",") if x.strip()]
    require(len(raw_items) > 0, f"Empty Lean List Int `{def_name}`")
    vals: list[int] = []
    for item in raw_items:
        require(re.fullmatch(r"-?\d+", item) is not None, f"Non-integer entry {item!r} in Lean `{def_name}`")
        vals.append(int(item))
    return vals


def suite_1_N5_witness_path1_exact(
    data: dict[str, Any] | None = None,
    root: pathlib.Path = ROOT,
) -> dict[str, Any]:
    d = default_N5_data() if data is None else data
    lean_file = root / "lean" / "DeterminantalHydrohedron.lean"
    require(lean_file.exists(), f"Missing Lean source for polynomial sync: {lean_file}")
    lean_src = lean_file.read_text(encoding="utf-8")
    lean_p_int = parse_lean_bivariate_poly(lean_src, "N5_P_int")
    lean_dp_int = parse_lean_bivariate_poly(lean_src, "N5_dP_int")
    lean_disc_coeffs = parse_lean_int_list(lean_src, "N5_disc_coeffs")
    B_f = d["B_f"]
    HE_f = d["HE_f"]
    v1, v2, eps = d["v1"], d["v2"], d["eps"]
    k01, k02, k12 = d["k_skew"]
    R_rat: Fraction = d["R_rat"]

    # Build 5x5 V_* and H_*
    V = [[Fraction(0)] * 5 for _ in range(5)]
    for i in range(2):
        for j in range(3):
            V[i][2 + j] = B_f[i][j]
            V[2 + j][i] = B_f[i][j]
    V2 = mat_mul_frac(V, V)
    I_minus_V2 = [[Fraction(1 if i == j else 0) - V2[i][j] for j in range(5)] for i in range(5)]
    require(is_sym_psd_frac(I_minus_V2), "Contraction I_5 - V_*^2 >= 0 failed")

    HOs = [
        [v1[i] * v1[j] + v2[i] * v2[j] + (eps if i == j else Fraction(0)) for j in range(3)]
        for i in range(3)
    ]
    HOk = [[Fraction(0), k01, k02], [-k01, Fraction(0), k12], [-k02, -k12, Fraction(0)]]
    HOf = [[HOs[i][j] + HOk[i][j] for j in range(3)] for i in range(3)]

    H = [[Fraction(0)] * 5 for _ in range(5)]
    H[1][1] = HE_f
    for i in range(3):
        for j in range(3):
            H[2 + i][2 + j] = HOf[i][j]

    # Strict coercivity: (H + H^T)/2 - eps * P_perp >= 0
    Hs_slack = [
        [
            Fraction(1, 2) * (H[i][j] + H[j][i]) - (eps if (i == j and i >= 1) else Fraction(0))
            for j in range(5)
        ]
        for i in range(5)
    ]
    require(is_sym_psd_frac(Hs_slack), "Strict coercivity H_s >= eps P_perp failed")
    require(eps > 0, "Coercivity constant eps must be strictly positive")

    # Strict integrality check before extracting integer matrix 625 * H_O (no silent int() truncation)
    scaled_HO = [[HOf[i][j] * 625 for j in range(3)] for i in range(3)]
    require(
        all(x.denominator == 1 for row in scaled_HO for x in row),
        "625 * H_O is not exactly integral",
    )
    HO_int = [[scaled_HO[i][j].numerator for j in range(3)] for i in range(3)]
    require(HO_int == d["HO_int_expected"], f"HO_int mismatch: {HO_int}")

    # Genuine nonnormality: H_O H_O^T != H_O^T H_O
    bbt_00 = sum(HO_int[0][k] ** 2 for k in range(3))
    btb_00 = sum(HO_int[k][0] ** 2 for k in range(3))
    require(bbt_00 != btb_00, "Witness is normal (expected genuinely nonnormal)")

    # Exact rational Kato sectoriality rho_*^2 = -(1/2) Tr((H_O^s^{-1} K_O)^2)
    require(is_sym_pd_frac(HOs), "H_O^s is not positive definite")
    HOs_inv = inv_frac(HOs)
    SK = mat_mul_frac(HOs_inv, HOk)
    SK2 = mat_mul_frac(SK, SK)
    rho2 = -Fraction(1, 2) * (SK2[0][0] + SK2[1][1] + SK2[2][2])
    require(rho2 == d["rho2_expected"], f"Exact rho_*^2 mismatch: {rho2}")

    # Exact Feshbach jet through order 4 (verifying D_* and beta_{4*} directly from matrices)
    jet4 = feshbach_jet_frac(V, H, 4)
    require(jet4[0] == 0 and jet4[2] == 0, "Odd jet coefficients must vanish by parity")
    D_f = -jet4[1]
    beta4_f = -jet4[3]
    require(D_f == d["D_expected"], f"D_* mismatch: {D_f}")
    require(beta4_f == d["beta4_expected"], f"beta4_* mismatch: {beta4_f}")

    # Exact symbolic 5x5 determinant P(lam, w) in Q[lam, w] (w = z^2)
    A = [[(Fraction(0), Fraction(0), Fraction(0)) for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            A[i][j] = (H[i][j], V[i][j], Fraction(-1 if i == j else 0))

    def poly_mul(p1: dict[tuple[int, int], Fraction], p2: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
        out: dict[tuple[int, int], Fraction] = {}
        for (a1, b1), x1 in p1.items():
            if x1 == 0:
                continue
            for (a2, b2), x2 in p2.items():
                if x2 == 0:
                    continue
                k = (a1 + a2, b1 + b2)
                out[k] = out.get(k, Fraction(0)) + x1 * x2
        return out

    P_zl: dict[tuple[int, int], Fraction] = {}
    for perm in permutations(range(5)):
        inv = sum(1 for i in range(5) for j in range(i + 1, 5) if perm[i] > perm[j])
        term: dict[tuple[int, int], Fraction] = {(0, 0): Fraction(1 if inv % 2 == 0 else -1)}
        zero = False
        for r in range(5):
            c0, cz, cl = A[r][perm[r]]
            if c0 == 0 and cz == 0 and cl == 0:
                zero = True
                break
            fac: dict[tuple[int, int], Fraction] = {}
            if c0 != 0:
                fac[(0, 0)] = c0
            if cz != 0:
                fac[(1, 0)] = cz
            if cl != 0:
                fac[(0, 1)] = cl
            term = poly_mul(term, fac)
        if not zero:
            for k, val in term.items():
                P_zl[k] = P_zl.get(k, Fraction(0)) + val

    for (dz, dl), val in P_zl.items():
        if val != 0:
            require(dz % 2 == 0, f"Unexpected odd z^{dz} term in P(lam, z)")

    c_lam = [[Fraction(0)] * 3 for _ in range(6)]
    for (dz, dl), val in P_zl.items():
        if val != 0:
            c_lam[dl][dz // 2] = val
    require(c_lam[5][0] == -1, "Leading lam^5 coefficient != -1")
    dc_lam = [[(j + 1) * c_lam[j + 1][dw] for dw in range(3)] for j in range(5)]

    # Cross-check 5^11 * P(lam, w) and 5^11 * dP/dlam DIRECTLY against Lean N5_P_int / N5_dP_int
    # parsed from lean/DeterminantalHydrohedron.lean (zero hard-coded duplicate dictionaries!)
    scale_p = 5 ** 11
    for dl in range(6):
        for dw in range(3):
            v_p = c_lam[dl][dw] * scale_p
            require(v_p.denominator == 1 and v_p.numerator == lean_p_int.get((dl, dw), 0),
                    f"5^11 * P(lam,w) coeff mismatch vs Lean N5_P_int at lam^{dl} w^{dw}: {v_p} vs {lean_p_int.get((dl, dw), 0)}")
    for (dl, dw), coeff in lean_p_int.items():
        require(0 <= dl <= 5 and 0 <= dw <= 2, f"Out-of-range monomial lam^{dl} w^{dw} in Lean N5_P_int")
    for dl in range(5):
        for dw in range(3):
            v_dp = dc_lam[dl][dw] * scale_p
            require(v_dp.denominator == 1 and v_dp.numerator == lean_dp_int.get((dl, dw), 0),
                    f"5^11 * dP/dlam coeff mismatch vs Lean N5_dP_int at lam^{dl} w^{dw}: {v_dp} vs {lean_dp_int.get((dl, dw), 0)}")
    for (dl, dw), coeff in lean_dp_int.items():
        require(0 <= dl <= 4 and 0 <= dw <= 2, f"Out-of-range monomial lam^{dl} w^{dw} in Lean N5_dP_int")

    def eval_poly(coeffs: list[Fraction], wv: Fraction) -> Fraction:
        s = Fraction(0)
        wp = Fraction(1)
        for c in coeffs:
            s += c * wp
            wp *= wv
        return s

    def sylv_det_at(fw: Fraction) -> Fraction:
        S = [[Fraction(0)] * 9 for _ in range(9)]
        p_ev = [eval_poly(c_lam[5 - k], fw) for k in range(6)]
        dp_ev = [eval_poly(dc_lam[4 - k], fw) for k in range(5)]
        for r in range(4):
            for k in range(6):
                S[r][r + k] = p_ev[k]
        for r in range(5):
            for k in range(5):
                S[4 + r][r + k] = dp_ev[k]
        return det_frac(S)

    # Degree bound: the discriminant in z has degree <= N(N-1) = 20, and parity makes it
    # a polynomial in w = z^2 of degree <= 10 => 13-point exact interpolation is unique.
    pts = list(range(13))
    vals = [sylv_det_at(Fraction(wv)) for wv in pts]
    dd = list(vals)
    for k in range(1, len(pts)):
        for i in range(len(pts) - 1, k - 1, -1):
            dd[i] = (dd[i] - dd[i - 1]) / Fraction(pts[i] - pts[i - k])
    res_poly = [Fraction(0)] * len(pts)
    basis = [Fraction(1)]
    for k in range(len(pts)):
        for j, b in enumerate(basis):
            res_poly[j] += dd[k] * b
        nb = [Fraction(0)] * (len(basis) + 1)
        for j, b in enumerate(basis):
            nb[j] -= b * pts[k]
            nb[j + 1] += b
        basis = nb
    while len(res_poly) > 1 and res_poly[-1] == 0:
        res_poly.pop()

    require(sylv_det_at(Fraction(-7)) == eval_poly(res_poly, Fraction(-7)), "Independent w=-7 resultant check failed")

    lcm_d = 1
    for c in res_poly:
        lcm_d = math.lcm(lcm_d, c.denominator)
    scaled_res = [c * lcm_d for c in res_poly]
    require(all(x.denominator == 1 for x in scaled_res), "Scaled resultant is not exactly integral")
    raw_int = [x.numerator for x in scaled_res]
    g_prim = math.gcd(*[abs(x) for x in raw_int])
    prim_coeffs = [x // g_prim for x in raw_int]
    if prim_coeffs[0] < 0:
        prim_coeffs = [-x for x in prim_coeffs]
    require(prim_coeffs == lean_disc_coeffs, "Primitive degree-8 resultant mismatch vs Lean N5_disc_coeffs")
    if "prim_expected" in d:
        require(prim_coeffs == d["prim_expected"], "Primitive degree-8 resultant mismatch vs expected")

    # Exact e_0-resolvent cofactor resultant Res_lam(P_int, C) (Remark 6.4 noncancellation certificate):
    # Compute minor (0,0) of H + zV - lam*I, verify parity in z and integrality after 5^11 scaling,
    # then interpolate the 9x9 Sylvester resultant over 14 points (deg_w <= 4*2 + 5*1 = 13).
    C_zl: dict[tuple[int, int], Fraction] = {}
    for perm4 in permutations(range(4)):
        inv4 = sum(1 for i in range(4) for j in range(i + 1, 4) if perm4[i] > perm4[j])
        term4: dict[tuple[int, int], Fraction] = {(0, 0): Fraction(1 if inv4 % 2 == 0 else -1)}
        zero4 = False
        for r in range(4):
            c0, cz, cl = A[r + 1][perm4[r] + 1]
            if c0 == 0 and cz == 0 and cl == 0:
                zero4 = True
                break
            fac4: dict[tuple[int, int], Fraction] = {}
            if c0 != 0:
                fac4[(0, 0)] = c0
            if cz != 0:
                fac4[(1, 0)] = cz
            if cl != 0:
                fac4[(0, 1)] = cl
            term4 = poly_mul(term4, fac4)
        if not zero4:
            for k, val in term4.items():
                C_zl[k] = C_zl.get(k, Fraction(0)) + val
    for (dz, dl), val in C_zl.items():
        if val != 0:
            require(dz % 2 == 0, f"Unexpected odd z^{dz} term in e_0 cofactor C(lam, z)")
    cof_lam = [[Fraction(0)] * 2 for _ in range(5)]
    for (dz, dl), val in C_zl.items():
        if val != 0:
            require(0 <= dl <= 4 and 0 <= dz // 2 <= 1, f"Out-of-range cofactor term lam^{dl} z^{dz}")
            cof_lam[dl][dz // 2] = val * scale_p
            require(cof_lam[dl][dz // 2].denominator == 1, "Scaled e_0 cofactor C is not integral")

    def sylv_cof_at(fw: Fraction) -> Fraction:
        S9 = [[Fraction(0)] * 9 for _ in range(9)]
        p_ev = [eval_poly([Fraction(lean_p_int.get((5 - k, dw), 0)) for dw in range(3)], fw) for k in range(6)]
        c_ev = [eval_poly(cof_lam[4 - k], fw) for k in range(5)]
        for r in range(4):
            for k in range(6):
                S9[r][r + k] = p_ev[k]
        for r in range(5):
            for k in range(5):
                S9[4 + r][r + k] = c_ev[k]
        return det_frac(S9)

    pts_c = list(range(14))
    vals_c = [sylv_cof_at(Fraction(wv)) for wv in pts_c]
    dd_c = list(vals_c)
    for k in range(1, len(pts_c)):
        for i in range(len(pts_c) - 1, k - 1, -1):
            dd_c[i] = (dd_c[i] - dd_c[i - 1]) / Fraction(pts_c[i] - pts_c[i - k])
    cof_res = [Fraction(0)] * len(pts_c)
    basis_c = [Fraction(1)]
    for k in range(len(pts_c)):
        for j, b in enumerate(basis_c):
            cof_res[j] += dd_c[k] * b
        nb_c = [Fraction(0)] * (len(basis_c) + 1)
        for j, b in enumerate(basis_c):
            nb_c[j] -= b * pts_c[k]
            nb_c[j + 1] += b
        basis_c = nb_c
    while len(cof_res) > 1 and cof_res[-1] == 0:
        cof_res.pop()
    require(sylv_cof_at(Fraction(-7)) == eval_poly(cof_res, Fraction(-7)), "Independent w=-7 cofactor resultant check failed")
    require(all(x.denominator == 1 for x in cof_res), "Cofactor resultant is not integral")
    cof_res_int = [x.numerator for x in cof_res]
    g_cof = math.gcd(*[abs(x) for x in cof_res_int])
    cof_prim = [x // g_cof for x in cof_res_int]
    if cof_prim[-1] < 0:
        cof_prim = [-x for x in cof_prim]
    # Exact primitive factor: w^5 * (174421875*w - 613723306) * (79013109375*w - 295458330808)
    expected_cof_prim = [
        0, 0, 0, 0, 0,
        613723306 * 295458330808,
        -(174421875 * 295458330808 + 79013109375 * 613723306),
        174421875 * 79013109375,
    ]
    require(cof_prim == expected_cof_prim, f"Cofactor resultant primitive polynomial mismatch: {cof_prim}")
    cof_w1 = Fraction(613723306, 174421875)
    cof_w2 = Fraction(295458330808, 79013109375)
    require(cof_w1 > Fraction(35, 10) and cof_w2 > Fraction(37, 10) and cof_w1 > R_rat * R_rat and cof_w2 > R_rat * R_rat,
            "Cofactor-cancellation roots not strictly outside certified disc")

    # Path 1 pure-Z 8-step Schur-Cohn disk exclusion
    sc_ratios = schur_cohn_check_exact(prim_coeffs, R_rat.numerator, R_rat.denominator)

    # Self-proving Machin pi bracket & exact rational separation R_rat * D_* > 8 / (3 * pi_lo)
    pi_lo, pi_hi = machin_pi_bracket(12)
    require(pi_lo > Fraction(3141592, 1000000), "Machin pi lower bound below 3.141592")
    wall_hi = Fraction(8, 3) / pi_lo
    rd_rat = R_rat * D_f
    require(rd_rat > wall_hi, f"Strict separation failed: {float(rd_rat)} <= {float(wall_hi)}")

    return {
        "D_star": str(D_f),
        "beta4_star": str(beta4_f),
        "rho_star_sq": str(rho2),
        "R_rat": str(R_rat),
        "RD_rat_float": float(rd_rat),
        "wall_hi_float": float(wall_hi),
        "margin_float": float(rd_rat - wall_hi),
        "schur_cohn_ratios": [round(float(x), 4) if x is not None else None for x in sc_ratios],
        "cofactor_resultant_nonzero_roots_w": [str(cof_w1), str(cof_w2)],
        "prim_coeffs": prim_coeffs,
        "lean_p_int": lean_p_int,
    }


# ---------------------------------------------------------------------------
# Suite 2: Theorem 3.1 Voiculescu Free R-Transform (Order 8 Exact Rational) & Hankel Certs
# ---------------------------------------------------------------------------

def free_cumulants_from_moments(moments: list[Fraction]) -> list[Fraction]:
    """Exact rational Speicher recurrence:
        m_n = sum_{k=1}^n kappa_k * sum_{i_1 + ... + i_k = n - k} m_{i_1} ... m_{i_k}
    where moments = [m_0=1, m_1, ..., m_N]. Returns [kappa_1, ..., kappa_N].
    """
    N = len(moments) - 1
    require(moments[0] == 1, "m_0 must equal 1")
    # Precompute convolution powers M_pow[k][r] = sum_{i_1+...+i_k = r} m_{i_1}...m_{i_k}
    M_pow: list[list[Fraction]] = [[Fraction(1 if r == 0 else 0) for r in range(N + 1)]]
    for k in range(1, N + 1):
        prev = M_pow[-1]
        cur = [Fraction(0)] * (N + 1)
        for r in range(N + 1):
            cur[r] = sum(prev[j] * moments[r - j] for j in range(r + 1))
        M_pow.append(cur)

    kappas: list[Fraction] = []
    for n in range(1, N + 1):
        # m_n = kappa_n * M_pow[n][0] + sum_{k=1}^{n-1} kappa_k * M_pow[k][n - k]
        s = sum(kappas[k - 1] * M_pow[k][n - k] for k in range(1, n))
        kappas.append(moments[n] - s)
    return kappas


def moments_from_free_cumulants(kappas: list[Fraction]) -> list[Fraction]:
    """Inverse exact rational Speicher recurrence: [kappa_1..kappa_N] -> [1, m_1..m_N]."""
    N = len(kappas)
    m: list[Fraction] = [Fraction(1)]
    for n in range(1, N + 1):
        # Compute M_pow[k][n-k] using already-known m[0..n-1]
        # M_pow[k] up to degree n-1:
        M_pow: list[list[Fraction]] = [[Fraction(1 if r == 0 else 0) for r in range(n)]]
        for k in range(1, n + 1):
            prev = M_pow[-1]
            cur = [Fraction(0)] * n
            for r in range(n):
                cur[r] = sum(prev[j] * m[r - j] for j in range(r + 1))
            M_pow.append(cur)
        val = sum(kappas[k - 1] * M_pow[k][n - k] for k in range(1, n + 1))
        m.append(val)
    return m


def rta_dispersion_jet_from_atomic_measure(
    weights: list[Fraction],
    atoms: list[Fraction],
    order: int = 8,
) -> list[Fraction]:
    """Compute the exact rational RTA dispersion jet (lambda_1, ..., lambda_order)
    of mu = sum w_j delta_{v_j} by exact power-series inversion of
    sum_j w_j / (1 - lambda(z) + z v_j) = 1 in Q[[z]].
    """
    require(len(weights) == len(atoms) and len(weights) > 0, "weights and atoms must be nonempty and of equal length")
    require(sum(weights) == 1, "Atomic measure weights must sum to 1")
    for w, v in zip(weights, atoms):
        require(w > 0 and Fraction(-1) <= v <= Fraction(1), "Invalid atom weight or support")

    # Solve F(lambda, z) := sum_j w_j / (1 - lambda + z v_j) = 1 via exact series inversion in Q[[z]]:
    # Write u(z) = lambda(z) - z v_j => 1/(1 - u) = sum_{r>=0} u^r.
    # For order N, compute lam = [0, lam_1, ..., lam_N] iteratively:
    lam = [Fraction(0)] * (order + 1)

    def series_mul(a: list[Fraction], b: list[Fraction], deg: int) -> list[Fraction]:
        out = [Fraction(0)] * (deg + 1)
        for i in range(deg + 1):
            if a[i] == 0:
                continue
            for j in range(deg + 1 - i):
                out[i + j] += a[i] * b[j]
        return out

    def series_inv_1_minus(u: list[Fraction], deg: int) -> list[Fraction]:
        # 1 / (1 - u) where u[0] = 0
        out = [Fraction(0)] * (deg + 1)
        out[0] = Fraction(1)
        for n in range(1, deg + 1):
            out[n] = sum(u[k] * out[n - k] for k in range(1, n + 1))
        return out

    for n in range(1, order + 1):
        # Evaluate coeff [z^n] of sum w_j / (1 - (lam_{<n} - z v_j)) with lam_n = 0;
        # the coefficient of lam_n in [z^n] is sum w_j = 1!
        total_n = Fraction(0)
        for w, v in zip(weights, atoms):
            u = [Fraction(0)] * (n + 1)
            for k in range(1, n):
                u[k] = lam[k]
            u[1] -= v
            inv_s = series_inv_1_minus(u, n)
            total_n += w * inv_s[n]
        lam[n] = -total_n
    return lam[1:]


def verify_voiculescu_atomic_witness(
    name: str,
    weights: list[Fraction],
    atoms: list[Fraction],
    order: int = 8,
    explicit_matrix: tuple[list[list[Fraction]], list[list[Fraction]]] | None = None,
) -> None:
    require(len(weights) == len(atoms) and len(weights) > 0, f"{name}: weights and atoms must be nonempty and of equal length")
    moments = [Fraction(1)] + [
        sum(w * (v ** n) for w, v in zip(weights, atoms)) for n in range(1, order + 1)
    ]
    kappas = free_cumulants_from_moments(moments)
    require(moments_from_free_cumulants(kappas) == moments, f"{name}: Speicher round-trip failed")
    lams_rta = rta_dispersion_jet_from_atomic_measure(weights, atoms, order)
    expected = [((-1) ** (n - 1)) * kappas[n - 1] for n in range(1, order + 1)]
    require(lams_rta == expected, f"{name}: lambda_n != (-1)^(n-1) kappa_n(mu)")
    if explicit_matrix is not None:
        V, H = explicit_matrix
        lams_mat = feshbach_jet_frac(V, H, order)
        require(lams_mat == expected, f"{name}: matrix pencil Feshbach jet mismatch vs (-1)^(n-1) kappa_n")


def suite_2_voiculescu_free_R_and_hankel() -> dict[str, Any]:
    order = 8

    # 1. 2-atom symmetric (Telegrapher, explicit 2x2 rational matrix)
    V_tel = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    H_tel = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]]
    verify_voiculescu_atomic_witness(
        "2-atom symmetric (Telegrapher)",
        [Fraction(1, 2), Fraction(1, 2)],
        [Fraction(-1), Fraction(1)],
        order=order,
        explicit_matrix=(V_tel, H_tel),
    )

    # 2. 2-atom asymmetric sound measure: mu = (1/3) delta_{-1/2} + (2/3) delta_{1}
    #    Explicit rational matrix in orthogonal basis {e_0, e_1} with e_0 = (sqrt(1/3), sqrt(2/3)):
    #    V = [[c_s, sigma], [sigma, v_1+v_2-c_s]] where c_s = 1/2, sigma^2 = (1/3)(2/3)(3/2)^2 = 1/2
    #    Use w = (1/5, 4/5) at atoms (-1/2, 1) so sqrt(w_1 w_2) = 2/5 is RATIONAL!
    #    c_s = 7/10, sigma = (2/5)*(3/2) = 3/5, v_11 = (-1/2 + 1) - 7/10 = -1/5.
    V_2asym = [[Fraction(7, 10), Fraction(3, 5)], [Fraction(3, 5), Fraction(-1, 5)]]
    H_2asym = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]]
    verify_voiculescu_atomic_witness(
        "2-atom asymmetric sound (explicit 2x2 rational matrix)",
        [Fraction(1, 5), Fraction(4, 5)],
        [Fraction(-1, 2), Fraction(1)],
        order=order,
        explicit_matrix=(V_2asym, H_2asym),
    )

    # 3. 3-atom asymmetric measure: weights (1/9, 4/9, 4/9) on (-1, 0, 1).
    #    All sqrt(w) = (1/3, 2/3, 2/3) are rational, giving exact rational orthogonal matrix Q3
    #    with col 0 = (1/3, 2/3, 2/3)^T (Q3^T Q3 = I_3).
    Q3 = [
        [Fraction(1, 3), Fraction(2, 3), Fraction(2, 3)],
        [Fraction(2, 3), Fraction(1, 3), Fraction(-2, 3)],
        [Fraction(2, 3), Fraction(-2, 3), Fraction(1, 3)],
    ]
    require(mat_mul_frac(mat_trans_frac(Q3), Q3) == [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)], "Q3 not orthogonal")
    D3 = [[Fraction(-1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(0), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)]]
    V_3asym = mat_mul_frac(mat_trans_frac(Q3), mat_mul_frac(D3, Q3))
    H_3asym = [[Fraction(1 if (i == j and i > 0) else 0) for j in range(3)] for i in range(3)]
    verify_voiculescu_atomic_witness(
        "3-atom asymmetric (explicit 3x3 rational matrix, w=(1/9,4/9,4/9))",
        [Fraction(1, 9), Fraction(4, 9), Fraction(4, 9)],
        [Fraction(-1), Fraction(0), Fraction(1)],
        order=order,
        explicit_matrix=(V_3asym, H_3asym),
    )

    # Also verify a symmetric 3-atom measure (1/4, 1/2, 1/4) on (-1, 0, 1)
    verify_voiculescu_atomic_witness(
        "3-atom symmetric (1/4, 1/2, 1/4)",
        [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)],
        [Fraction(-1), Fraction(0), Fraction(1)],
        order=order,
    )

    # 4. Continuum Uniform RTA measure dmu = (1/2) 1_{[-1, 1]} dv:
    #    Exact moments m_{2r} = 1/(2r+1), m_{2r+1} = 0.
    #    Exact dispersion relation: (1/(2z)) ln((1 - lam + z)/(1 - lam - z)) = 1
    #    <=> sum_{r>=0} z^{2r} / ((2r+1) (1 - lam)^{2r+1}) = 1!
    m_unif = [Fraction(1, n + 1) if n % 2 == 0 else Fraction(0) for n in range(order + 1)]
    k_unif = free_cumulants_from_moments(m_unif)
    # Independently invert sum_{r>=0} (1/(2r+1)) z^{2r} / (1 - lam)^{2r+1} = 1 in Q[[z]]
    lam_u = [Fraction(0)] * (order + 1)
    for n in range(1, order + 1):
        # Evaluate coeff [z^n] of sum_{r=0}^{n//2} (1/(2r+1)) z^{2r} * (1 - lam_{<n})^{-(2r+1)}
        # For r = 0, (1 - lam)^{-1} has coeff [z^n] = lam_n + rest!
        # Compute powers of inv1m = 1/(1 - lam_{<n})
        u_cur = [Fraction(0)] + lam_u[1:n] + [Fraction(0)]
        inv1m = [Fraction(0)] * (n + 1)
        inv1m[0] = Fraction(1)
        for j in range(1, n + 1):
            inv1m[j] = sum(u_cur[t] * inv1m[j - t] for t in range(1, j + 1))
        # Compute powers of inv1m
        acc = inv1m[n]
        pwr = list(inv1m)
        for r in range(1, n // 2 + 1):
            # multiply pwr by inv1m^2
            for _ in range(2):
                nxt = [Fraction(0)] * (n + 1)
                for a in range(n + 1):
                    if pwr[a] == 0:
                        continue
                    for b in range(n + 1 - a):
                        nxt[a + b] += pwr[a] * inv1m[b]
                pwr = nxt
            acc += Fraction(1, 2 * r + 1) * pwr[n - 2 * r]
        lam_u[n] = -acc
    expected_u = [((-1) ** (n - 1)) * k_unif[n - 1] for n in range(1, order + 1)]
    require(lam_u[1:] == expected_u, "Uniform RTA order-8 Voiculescu mismatch")
    # Spot check known Romatschke / RTA diffusion coefficients: D = 1/3, e = 1/45 (beta_4 = -e = -1/45)
    require(-lam_u[2] == Fraction(1, 3) and lam_u[4] == Fraction(1, 45), "Uniform RTA D/beta4 mismatch")

    # 5. Wigner semicircle measure dmu(v) = (2/pi) sqrt(1 - v^2) dv:
    #    Exact Catalan moments m_{2r} = C_r / 4^r, m_{2r+1} = 0 => kappa_2 = 1/4, kappa_n = 0 for all n >= 3.
    #    Also directly verify the Wigner RTA Cauchy-transform equation G_mu(s) = 2(s - sqrt(s^2 - 1)) = -z
    #    => s = -1/z - z/4 => lambda(z) = 1 + z s = -z^2/4 identically!
    def catalan(r: int) -> int:
        return math.comb(2 * r, r) // (r + 1)

    m_wig = [Fraction(catalan(n // 2), 4 ** (n // 2)) if n % 2 == 0 else Fraction(0) for n in range(order + 1)]
    k_wig = free_cumulants_from_moments(m_wig)
    require(k_wig[0] == 0 and k_wig[1] == Fraction(1, 4), "Wigner semicircle kappa_1/kappa_2 mismatch")
    for n in range(3, order + 1):
        require(k_wig[n - 1] == 0, f"Wigner semicircle kappa_{n} != 0: {k_wig[n-1]}")
    # Exact coefficientwise Laurent-polynomial identity in Q[z, z^{-1}]:
    # for s(z) = -z^{-1} - (1/4) z, verify (2 s(z) + z)^2 = 4 (s(z)^2 - 1) identically,
    # and check the asymptotic branch s(z) = -1/z + O(z) => G_mu(s) = 1/s + O(s^{-3}) = -z + O(z^3).
    def laurent_mul(a: dict[int, Fraction], b: dict[int, Fraction]) -> dict[int, Fraction]:
        out: dict[int, Fraction] = {}
        for ea, ca in a.items():
            for eb, cb in b.items():
                out[ea + eb] = out.get(ea + eb, Fraction(0)) + ca * cb
        return {e: c for e, c in out.items() if c != 0}

    def laurent_add(a: dict[int, Fraction], b: dict[int, Fraction]) -> dict[int, Fraction]:
        out = dict(a)
        for e, c in b.items():
            out[e] = out.get(e, Fraction(0)) + c
        return {e: c for e, c in out.items() if c != 0}

    s_laurent = {-1: Fraction(-1), 1: Fraction(-1, 4)}
    lhs_base = laurent_add({e: 2 * c for e, c in s_laurent.items()}, {1: Fraction(1)})
    lhs_sq = laurent_mul(lhs_base, lhs_base)
    rhs_sq = {e: 4 * c for e, c in laurent_add(laurent_mul(s_laurent, s_laurent), {0: Fraction(-1)}).items()}
    require(lhs_sq == rhs_sq and lhs_sq == {-2: Fraction(4), 0: Fraction(-2), 2: Fraction(1, 4)},
            f"Wigner RTA Laurent-polynomial Cauchy identity failed: lhs={lhs_sq}, rhs={rhs_sq}")
    # Verify physical branch sign: with branch sqrt(s^2 - 1) ~ s as s -> infinity,
    # 2 s(z) + z = -2/z + (1/2) z matches +2 sqrt(s^2 - 1) = 2 s (1 - 1/(2s^2) + ...) = -2/z + O(z),
    # giving 2s + z = +2 sqrt(s^2 - 1) <=> G_mu(s) = 2(s - sqrt(s^2 - 1)) = -z.
    require(lhs_base == {-1: Fraction(-2), 1: Fraction(1, 2)}, "Wigner RTA branch sign check failed")

    # 6. Non-RTA reversible matrix witnesses (H = P_perp + Delta with Delta != 0):
    #    Verify I - V^2 >= 0 AND H_nrta - P_perp >= 0 explicitly for multiple non-commuting
    #    dimensions (3x3, 4x4, 5x5, including rank-deficient and positive Delta), then check
    #    that each order-8 Feshbach jet maps under Speicher's bijection Phi to a valid truncated
    #    Hausdorff moment sequence on [-1, 1] (Order-8 Hankel PSD consistency checks).
    non_rta_instances = [
        (
            "4x4_dense_Delta",
            [
                [Fraction(1, 5), Fraction(2, 5), Fraction(1, 5), Fraction(0)],
                [Fraction(2, 5), Fraction(0), Fraction(1, 5), Fraction(1, 5)],
                [Fraction(1, 5), Fraction(1, 5), Fraction(-1, 5), Fraction(2, 5)],
                [Fraction(0), Fraction(1, 5), Fraction(2, 5), Fraction(0)],
            ],
            [
                [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(3, 2), Fraction(1, 4)],
                [Fraction(0), Fraction(0), Fraction(1, 4), Fraction(5, 2)],
            ],
        ),
        (
            "3x3_rank1_Delta",
            [
                [Fraction(0), Fraction(3, 5), Fraction(1, 5)],
                [Fraction(3, 5), Fraction(-1, 5), Fraction(2, 5)],
                [Fraction(1, 5), Fraction(2, 5), Fraction(1, 5)],
            ],
            [
                [Fraction(0), Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(3, 2), Fraction(-1, 2)],
                [Fraction(0), Fraction(-1, 2), Fraction(3, 2)],
            ],
        ),
        (
            "5x5_tridiag_Delta",
            [
                [Fraction(-1, 10), Fraction(1, 2), Fraction(0), Fraction(1, 5), Fraction(0)],
                [Fraction(1, 2), Fraction(1, 5), Fraction(1, 4), Fraction(0), Fraction(1, 10)],
                [Fraction(0), Fraction(1, 4), Fraction(-1, 5), Fraction(1, 3), Fraction(0)],
                [Fraction(1, 5), Fraction(0), Fraction(1, 3), Fraction(0), Fraction(1, 4)],
                [Fraction(0), Fraction(1, 10), Fraction(0), Fraction(1, 4), Fraction(1, 5)],
            ],
            [
                [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(2), Fraction(1, 2), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(3), Fraction(-1, 3)],
                [Fraction(0), Fraction(0), Fraction(0), Fraction(-1, 3), Fraction(4)],
            ],
        ),
    ]
    for label_nrta, V_nrta, H_nrta in non_rta_instances:
        dim_nrta = len(V_nrta)
        V2_nrta = mat_mul_frac(V_nrta, V_nrta)
        require(
            is_sym_psd_frac([[Fraction(1 if i == j else 0) - V2_nrta[i][j] for j in range(dim_nrta)] for i in range(dim_nrta)]),
            f"Non-RTA {label_nrta} V is not a contraction",
        )
        H_nrta_slack = [
            [H_nrta[i][j] - (Fraction(1) if (i == j and i >= 1) else Fraction(0)) for j in range(dim_nrta)]
            for i in range(dim_nrta)
        ]
        require(is_sym_psd_frac(H_nrta_slack), f"Non-RTA {label_nrta} H fails coercivity H >= P_perp")
        lams_nrta = feshbach_jet_frac(V_nrta, H_nrta, order)
        kappas_nrta = [((-1) ** (n - 1)) * lams_nrta[n - 1] for n in range(1, order + 1)]
        m_nrta = moments_from_free_cumulants(kappas_nrta)
        H4_m = [[m_nrta[i + j] for j in range(5)] for i in range(5)]
        H3_1mv2 = [[m_nrta[i + j] - m_nrta[i + j + 2] for j in range(4)] for i in range(4)]
        H3_1pv = [[m_nrta[i + j] + m_nrta[i + j + 1] for j in range(4)] for i in range(4)]
        H3_1mv = [[m_nrta[i + j] - m_nrta[i + j + 1] for j in range(4)] for i in range(4)]
        require(is_sym_psd_frac(H4_m), f"Non-RTA {label_nrta} H_4(m) not PSD")
        require(is_sym_psd_frac(H3_1mv2), f"Non-RTA {label_nrta} H_3((1-v^2)m) not PSD")
        require(is_sym_psd_frac(H3_1pv), f"Non-RTA {label_nrta} H_3((1+v)m) not PSD")
        require(is_sym_psd_frac(H3_1mv), f"Non-RTA {label_nrta} H_3((1-v)m) not PSD")

    # 7. Exact rational Hankel infeasibility certificates & Order-8 closed-form Schur slice
    # Order-6: (d, e, lam6) = (1/2, 1/10, 1/100) => mu = (1, 1/2, 2/5, 63/200)
    d6, e6, f6 = Fraction(1, 2), Fraction(1, 10), Fraction(1, 100)
    mu1 = d6
    mu2 = 2 * d6 * d6 - e6
    mu3 = 5 * d6 ** 3 - 6 * d6 * e6 - f6
    det_H2 = mu1 * mu3 - mu2 * mu2
    require(det_H2 == Fraction(-1, 400) and det_H2 < 0, f"Order-6 det H_2 mismatch: {det_H2}")
    v_wit = (Fraction(2, 5), Fraction(-1, 2))
    quad_H2 = v_wit[0] ** 2 * mu1 + 2 * v_wit[0] * v_wit[1] * mu2 + v_wit[1] ** 2 * mu3
    require(quad_H2 == Fraction(-1, 800) and quad_H2 < 0, f"Order-6 witness form mismatch: {quad_H2}")

    # Order-8 closed-form Schur-complement slice at (d, e, f) = (1/2, 1/10, -1/50):
    d8, e8, f8 = Fraction(1, 2), Fraction(1, 10), Fraction(-1, 50)
    m_s, q_s, t_s = d8, 2 * d8 * d8 - e8, 5 * d8 ** 3 - 6 * d8 * e8 - f8
    A_s = 14 * d8 ** 4 - 28 * d8 * d8 * e8 + 4 * e8 * e8 - 8 * d8 * f8
    lam8_lo = A_s - t_s + (q_s - t_s) ** 2 / (m_s - q_s)
    lam8_hi = A_s - (q_s ** 3 - 2 * m_s * q_s * t_s + t_s ** 2) / (q_s - m_s * m_s)
    require(lam8_lo == Fraction(-79, 4000) and lam8_hi == Fraction(-31, 6000),
            f"Order-8 closed-form slice mismatch: [{lam8_lo}, {lam8_hi}]")

    # Order-8 infeasibility at (d, e, f, lam8) = (1/2, 1/10, -1/50, 0) (above -31/6000):
    k8 = [Fraction(0), Fraction(1, 2), Fraction(0), Fraction(-1, 10), Fraction(0), Fraction(1, 50), Fraction(0), Fraction(0)]
    m8 = moments_from_free_cumulants(k8)
    mu_o8 = [m8[0], m8[2], m8[4], m8[6], m8[8]]
    require(mu_o8 == [Fraction(1), Fraction(1, 2), Fraction(2, 5), Fraction(69, 200), Fraction(59, 200)],
            f"Order-8 moments mismatch: {mu_o8}")
    H3_o8 = [[mu_o8[i + j] for j in range(3)] for i in range(3)]
    det_H3 = det_frac(H3_o8)
    require(det_H3 == Fraction(-31, 40000) and det_H3 < 0, f"Order-8 det H_3 mismatch: {det_H3}")

    return {
        "order": order,
        "atomic_witnesses": 4,
        "continuum_witnesses": 2,
        "non_rta_hankel_checks": len(non_rta_instances),
        "uniform_RTA_D": str(-lam_u[2]),
        "uniform_RTA_e": str(lam_u[4]),
        "wigner_kappas": [str(x) for x in k_wig],
        "order6_det_H2": str(det_H2),
        "order8_slice": [str(lam8_lo), str(lam8_hi)],
        "order8_det_H3": str(det_H3),
    }


# ---------------------------------------------------------------------------
# Suite 3: Theorem 4.1 (Order-4) & Corollary 4.3 (Drifting Order-3) Normal Witnesses
# ---------------------------------------------------------------------------

def suite_3_theorem_A1_coercive_witnesses() -> dict[str, Any]:
    # 3D normal non-Hermitian lower-branch witness at k = 1/2 (d = 4/5)
    k3 = Fraction(1, 2)
    d3 = Fraction(1, 1) / (1 + k3 * k3)
    V3 = [
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    H3 = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), k3],
        [Fraction(0), -k3, Fraction(1)],
    ]
    require(mat_mul_frac(H3, mat_trans_frac(H3)) == mat_mul_frac(mat_trans_frac(H3), H3), "3D witness not normal")
    V3_sq = mat_mul_frac(V3, V3)
    require(is_sym_psd_frac([[Fraction(1 if i == j else 0) - V3_sq[i][j] for j in range(3)] for i in range(3)]), "3D V not contractive")
    H3_sym_slack = [[Fraction(1, 2) * (H3[i][j] + H3[j][i]) - (Fraction(1) if (i == j and i >= 1) else Fraction(0)) for j in range(3)] for i in range(3)]
    require(is_sym_psd_frac(H3_sym_slack), "3D H fails coercivity gamma=1")
    jet3 = feshbach_jet_frac(V3, H3, 4)
    e3 = jet3[3]
    rev_lo3 = 2 * d3 * d3 - d3
    require(jet3[0] == 0 and -jet3[1] == d3 and jet3[2] == 0, "3D witness jet mismatch")
    require(e3 == d3 * d3 * (2 * d3 - 1) and e3 == Fraction(48, 125) and e3 < rev_lo3,
            f"3D lower cubic witness failed: e={e3}, rev_lo={rev_lo3}")

    # 4D normal non-Hermitian upper-branch witness at eta = 3 (d = 1/10)
    k4 = Fraction(3)
    d4 = Fraction(1, 1) / (1 + k4 * k4)
    V4 = [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
    ]
    H4 = [
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), k4, Fraction(0)],
        [Fraction(0), -k4, Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    require(mat_mul_frac(V4, V4) == [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)], "4D V^2 != I")
    require(mat_mul_frac(H4, mat_trans_frac(H4)) == mat_mul_frac(mat_trans_frac(H4), H4), "4D witness not normal")
    H4_sym_slack = [[Fraction(1, 2) * (H4[i][j] + H4[j][i]) - (Fraction(1) if (i == j and i >= 1) else Fraction(0)) for j in range(4)] for i in range(4)]
    require(is_sym_psd_frac(H4_sym_slack), "4D H fails coercivity gamma=1")
    jet4 = feshbach_jet_frac(V4, H4, 4)
    e4 = jet4[3]
    rev_hi4 = d4 * d4
    require(jet4[0] == 0 and -jet4[1] == d4 and jet4[2] == 0, "4D witness jet mismatch")
    require(e4 == d4 * (1 - 2 * d4 + 2 * d4 * d4) and e4 == Fraction(41, 500) and e4 > rev_hi4,
            f"4D upper cubic witness failed: e={e4}, rev_hi={rev_hi4}")

    # Corollary 4.3: Drifting Order-3 3x3 normal upper-boundary witness at c_s = 3/5, eta = 1, d = 8/25
    cs_d3 = Fraction(3, 5)
    s_d3 = Fraction(4, 5)  # sqrt(1 - cs^2) exact rational!
    eta_d3 = Fraction(1)
    d_d3 = (1 - cs_d3 * cs_d3) / (1 + eta_d3 * eta_d3)
    require(d_d3 == Fraction(8, 25), "Drifting Order-3 d mismatch")
    V_dr = [
        [cs_d3, s_d3, Fraction(0)],
        [s_d3, -cs_d3, Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-1)],
    ]
    H_dr = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), eta_d3],
        [Fraction(0), -eta_d3, Fraction(1)],
    ]
    require(mat_mul_frac(V_dr, V_dr) == [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)], "Drifting 3D V^2 != I")
    require(mat_mul_frac(H_dr, mat_trans_frac(H_dr)) == mat_mul_frac(mat_trans_frac(H_dr), H_dr), "Drifting 3D H not normal")
    H_dr_slack = [[Fraction(1, 2) * (H_dr[i][j] + H_dr[j][i]) - (Fraction(1) if (i == j and i >= 1) else Fraction(0)) for j in range(3)] for i in range(3)]
    require(is_sym_psd_frac(H_dr_slack), "Drifting 3D H fails coercivity gamma=1")
    jet_dr = feshbach_jet_frac(V_dr, H_dr, 3)
    lam3_dr = jet_dr[2]
    lam3_upper = (1 + cs_d3) * d_d3 - (1 + 3 * cs_d3) * d_d3 * d_d3 / (1 - cs_d3 * cs_d3)
    lam3_rev_upper = (1 - cs_d3) * d_d3 - d_d3 * d_d3 / (1 - cs_d3)
    require(jet_dr[0] == cs_d3 and -jet_dr[1] == d_d3, "Drifting 3D jet (c_s, d) mismatch")
    require(lam3_dr == lam3_upper and lam3_dr == Fraction(8, 125) and lam3_dr > lam3_rev_upper,
            f"Drifting 3D upper witness failed: lam3={lam3_dr}, expected={lam3_upper}, rev_max={lam3_rev_upper}")

    # Theorem 4.4: Egervary Finite Unitary Dilation & All-Order Normal Attainment (K = 8, M = K - 1 = 7)
    # Pure-stdlib verification on a genuinely nonnormal 2x2 coercive relaxation block H_perp = [[3,1],[-2,2]]
    # (||H_perp H_perp^T - H_perp^T H_perp||_F = 6.0) dilated to a normal operator H_til (Re H_til = I)
    # and its realification H_real (real normal, Re H_real = I), matching the full jet through order K = 8
    # to < 1e-14 while diverging at order K + 1 = 9 (demonstrating that matching need not extend to order K + 1 in this construction).
    def mat_mul_c(A: list[list[complex]], B: list[list[complex]]) -> list[list[complex]]:
        n, p, q = len(A), len(B), len(B[0])
        return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(q)] for i in range(n)]

    def mat_adj_c(A: list[list[complex]]) -> list[list[complex]]:
        n, m = len(A), len(A[0])
        return [[A[i][j].conjugate() for i in range(n)] for j in range(m)]

    def mat_inv_c(A: list[list[complex]]) -> list[list[complex]]:
        n = len(A)
        M = [[complex(A[i][j]) for j in range(n)] + [1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
        for col in range(n):
            piv = max(range(col, n), key=lambda r: abs(M[r][col]))
            require(abs(M[piv][col]) > 1e-15, "Singular complex matrix in Egervary dilation check")
            if piv != col:
                M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]
            M[col] = [x / pv for x in M[col]]
            for r in range(n):
                if r != col and M[r][col] != 0j:
                    f = M[r][col]
                    M[r] = [M[r][j] - f * M[col][j] for j in range(2 * n)]
        return [row[n:] for row in M]

    def sqrtm_2x2_real(A: list[list[float]]) -> list[list[float]]:
        a, b, c = A[0][0], A[0][1], A[1][1]
        det_val = a * c - b * b
        require(det_val > 0.0, "Non-positive-definite 2x2 defect matrix")
        s = math.sqrt(det_val)
        t = math.sqrt(a + c + 2.0 * s)
        return [[(a + s) / t, b / t], [b / t, (c + s) / t]]

    def feshbach_jet_c(v00: float, u_vec: list[complex], Vp: list[list[complex]], Hp: list[list[complex]], order: int) -> list[complex]:
        T_mat = mat_inv_c(Hp)
        n = len(Hp)
        lams: list[complex] = [0j] * (order + 1)
        psis: list[list[complex]] = [[0j] * n for _ in range(order + 1)]
        lams[1] = complex(v00)
        psis[1] = [-sum(T_mat[i][j] * u_vec[j] for j in range(n)) for i in range(n)]
        for k_ord in range(2, order + 1):
            lams[k_ord] = sum(u_vec[i].conjugate() * psis[k_ord - 1][i] for i in range(n))
            rhs = [-sum(Vp[i][j] * psis[k_ord - 1][j] for j in range(n)) for i in range(n)]
            for j_ord in range(1, k_ord):
                lam_j = lams[j_ord]
                psi_prev = psis[k_ord - j_ord]
                for i in range(n):
                    rhs[i] += lam_j * psi_prev[i]
            psis[k_ord] = [sum(T_mat[i][j] * rhs[j] for j in range(n)) for i in range(n)]
        return lams[1:]

    Hp_eg: list[list[complex]] = [[3.0 + 0j, 1.0 + 0j], [-2.0 + 0j, 2.0 + 0j]]
    v00_eg = 0.1
    u_eg: list[complex] = [0.3 + 0j, 0.4 + 0j]
    Vp_eg: list[list[complex]] = [[-0.1 + 0j, 0.2 + 0j], [0.2 + 0j, 0.5 + 0j]]
    K_eg = 8
    M_eg = K_eg - 1  # 7 (sufficient dilation order for jet order K = 8)
    m_eg = 2
    T_eg = mat_inv_c(Hp_eg)
    C_eg = [[2.0 * T_eg[i][j] - (1.0 if i == j else 0.0) for j in range(m_eg)] for i in range(m_eg)]
    CtC = mat_mul_c(mat_adj_c(C_eg), C_eg)
    CCt = mat_mul_c(C_eg, mat_adj_c(C_eg))
    DC_eg = sqrtm_2x2_real([[(1.0 if i == j else 0.0) - CtC[i][j].real for j in range(m_eg)] for i in range(m_eg)])
    DCs_eg = sqrtm_2x2_real([[(1.0 if i == j else 0.0) - CCt[i][j].real for j in range(m_eg)] for i in range(m_eg)])
    xi_eg = cmath.exp(0.7j)
    dimF = (M_eg + 1) * m_eg
    U_eg: list[list[complex]] = [[0j] * dimF for _ in range(dimF)]
    for i in range(m_eg):
        for j in range(m_eg):
            U_eg[i][j] = C_eg[i][j]
            U_eg[m_eg + i][j] = complex(DC_eg[i][j])
            U_eg[i][M_eg * m_eg + j] = xi_eg * DCs_eg[i][j]
            U_eg[m_eg + i][M_eg * m_eg + j] = -xi_eg * C_eg[j][i].conjugate()
    for blk in range(1, M_eg):
        for i in range(m_eg):
            U_eg[(blk + 1) * m_eg + i][blk * m_eg + i] = 1.0 + 0j

    UtU = mat_mul_c(mat_adj_c(U_eg), U_eg)
    unitary_err = max(abs(UtU[i][j] - (1.0 if i == j else 0.0)) for i in range(dimF) for j in range(dimF))
    require(unitary_err < 1e-14, f"Egervary dilation U not unitary: err={unitary_err}")
    T_til = [[0.5 * ((1.0 if i == j else 0.0) + U_eg[i][j]) for j in range(dimF)] for i in range(dimF)]
    H_til = mat_inv_c(T_til)
    HHt = mat_mul_c(H_til, mat_adj_c(H_til))
    HtH = mat_mul_c(mat_adj_c(H_til), H_til)
    normal_err = max(abs(HHt[i][j] - HtH[i][j]) for i in range(dimF) for j in range(dimF))
    reH_err = max(abs(0.5 * (H_til[i][j] + H_til[j][i].conjugate()) - (1.0 if i == j else 0.0)) for i in range(dimF) for j in range(dimF))
    require(normal_err < 1e-12 and reH_err < 1e-13, f"Egervary H_til normality/coercivity err: {normal_err}, {reH_err}")

    u_til = u_eg + [0j] * (dimF - m_eg)
    Vp_til: list[list[complex]] = [[0j] * dimF for _ in range(dimF)]
    for i in range(m_eg):
        for j in range(m_eg):
            Vp_til[i][j] = Vp_eg[i][j]
    jet_orig_9 = feshbach_jet_c(v00_eg, u_eg, Vp_eg, Hp_eg, K_eg + 1)
    jet_til_9 = feshbach_jet_c(v00_eg, u_til, Vp_til, H_til, K_eg + 1)
    eg_complex_diff_K8 = max(abs(jet_orig_9[idx] - jet_til_9[idx]) for idx in range(K_eg))
    eg_diff_K9 = abs(jet_orig_9[K_eg] - jet_til_9[K_eg])
    require(eg_complex_diff_K8 < 1e-14, f"Egervary complex dilation K=8 mismatch: {eg_complex_diff_K8}")
    require(eg_diff_K9 > 1e-12, f"Expected M=K-1 dilation to differ at order K+1=9, got {eg_diff_K9}")

    # Realification H_real = [[A, -B], [B, A]] on R^{2*dimF}
    H_real: list[list[complex]] = [[0j] * (2 * dimF) for _ in range(2 * dimF)]
    Vp_real: list[list[complex]] = [[0j] * (2 * dimF) for _ in range(2 * dimF)]
    for i in range(dimF):
        for j in range(dimF):
            a_ij, b_ij = H_til[i][j].real, H_til[i][j].imag
            H_real[i][j] = complex(a_ij)
            H_real[i][dimF + j] = complex(-b_ij)
            H_real[dimF + i][j] = complex(b_ij)
            H_real[dimF + i][dimF + j] = complex(a_ij)
            Vp_real[i][j] = complex(Vp_til[i][j].real)
            Vp_real[dimF + i][dimF + j] = complex(Vp_til[i][j].real)
    u_real = [complex(x.real) for x in u_til] + [0j] * dimF
    jet_real_8 = feshbach_jet_c(v00_eg, u_real, Vp_real, H_real, K_eg)
    eg_real_diff_K8 = max(abs(jet_orig_9[idx] - jet_real_8[idx]) for idx in range(K_eg))
    require(eg_real_diff_K8 < 1e-14, f"Egervary realified dilation K=8 mismatch: {eg_real_diff_K8}")

    return {
        "witness_3D": {"d": str(d3), "e": str(e3), "rev_min": str(rev_lo3)},
        "witness_4D": {"d": str(d4), "e": str(e4), "rev_max": str(rev_hi4)},
        "drifting_order3_3D": {
            "c_s": str(cs_d3),
            "d": str(d_d3),
            "lambda_3": str(lam3_dr),
            "rev_max": str(lam3_rev_upper),
        },
        "egervary_dilation_K8": {
            "K": K_eg,
            "M_blocks": M_eg,
            "complex_dim": dimF + 1,
            "real_dim": 2 * dimF + 1,
            "unitary_err": float(f"{unitary_err:.3e}"),
            "normal_err": float(f"{normal_err:.3e}"),
            "max_jet_diff_complex_K8": float(f"{eg_complex_diff_K8:.3e}"),
            "max_jet_diff_real_K8": float(f"{eg_real_diff_K8:.3e}"),
            "order_K9_diff_this_instance": float(f"{eg_diff_K9:.3e}"),
        },
    }


# ---------------------------------------------------------------------------
# Suite 4: Benchmarks & Numerical Sanity — Propositions 5.1, 5.2, 6.7, Theorems 6.1, 6.3 & App. C
# (Floating-point sanity checks + exact BDNK identity; mathematical proofs are classical in paper/main.pdf)
# ---------------------------------------------------------------------------

def suite_4_theorem_A4_A5_and_sound_witness() -> dict[str, Any]:
    pi_lo, pi_hi = machin_pi_bracket(12)
    hssw_max_lo = Fraction(16, 3) / pi_hi
    rev_max_hi = Fraction(8, 3) / pi_lo
    require(rev_max_hi < hssw_max_lo, "Reversible wall >= HSSW open-disc ceiling")

    # Verify Theorem 6.1 paired bound strictly < 16/(3pi) across finite rho values
    rho_star = math.sqrt(938875.0 / 92.0)
    hssw_val = 16.0 / (3.0 * math.pi)
    for rho in [0.0, 0.01, 0.1, 0.34, 1.0, 10.0, rho_star]:
        b_comp = 8.0 / (3.0 * math.pi) + 4.0 * rho / math.pi
        b_main = (4.0 / math.pi) * (1.0 + rho / (3.0 * math.sqrt(1.0 + rho * rho)))
        b_pair = min(b_comp, b_main)
        require(b_pair < hssw_val, f"Theorem 6.1 bound not < 16/(3pi) at rho={rho}")
    # Equality of the paired ceiling with 8/(3pi) at rho = 0
    require(abs(min(8.0 / (3.0 * math.pi), 4.0 / math.pi) - 8.0 / (3.0 * math.pi)) < 1e-15, "Mismatch at rho=0")

    # Verify Proposition 5.1 sound bound B_rev(0.5) and B_rev(1/sqrt(3)) via bisection on (2 alpha + sin(2 alpha))/pi = c_s
    # and regression-check against the published HSSW bound 32/(3pi) - pi*c_s^2 (arXiv:2305.07703 Eq. (12))
    def b_rev_sound(cs_target: float) -> float:
        lo_a, hi_a = 0.0, math.pi / 2.0
        for _ in range(80):
            mid = 0.5 * (lo_a + hi_a)
            if (2.0 * mid + math.sin(2.0 * mid)) / math.pi < cs_target:
                lo_a = mid
            else:
                hi_a = mid
        return (16.0 / (3.0 * math.pi)) * (math.cos(0.5 * (lo_a + hi_a)) ** 3)

    gs_rev_05 = b_rev_sound(0.5)
    gs_rev_conf = b_rev_sound(1.0 / math.sqrt(3.0))
    gs_hssw_05 = 32.0 / (3.0 * math.pi) - math.pi * 0.25
    require(abs(gs_rev_05 - 1.29952921) < 1e-7 and 2.0 * gs_rev_05 < gs_hssw_05,
            "Sound c_s=0.5 check against published HSSW bound failed")
    require(abs(gs_rev_conf - 1.16414739) < 1e-7, "Sound B_rev(1/sqrt(3)) mismatch")

    # Compute algebraic Table 1 diffusion & sound benchmarks directly from their defining matrices/polynomials
    # (1) N=2 Telegrapher / MC (v=1): V = [[0,1],[1,0]], H = diag(0,1), charpoly lam^2 - lam - w = 0, disc = 1 + 4w
    V_mc = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    H_mc = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]]
    jet_mc = feshbach_jet_frac(V_mc, H_mc, 4)
    D_mc, b4_mc, R_mc = float(-jet_mc[1]), float(-jet_mc[3]), 0.5
    require(abs(R_mc * D_mc - 0.5) < 1e-15 and abs((R_mc ** 3) * b4_mc - (-0.125)) < 1e-15, "MC v=1 mismatch")

    # (2) 3x3 SH toy diffusion (v1, v2, a) = (3/10, 19/20, 1/10): exact Feshbach jet + cubic discriminant in w = z^2
    v1_sh, v2_sh, a_sh = Fraction(3, 10), Fraction(19, 20), Fraction(1, 10)
    V_sh = [
        [Fraction(0), v1_sh, Fraction(0)],
        [v1_sh, Fraction(0), v2_sh],
        [Fraction(0), v2_sh, Fraction(0)],
    ]
    H_sh = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), a_sh],
    ]
    jet_sh = feshbach_jet_frac(V_sh, H_sh, 4)
    D_sh, b4_sh = float(-jet_sh[1]), float(-jet_sh[3])
    # Charpoly: -lam^3 + (1+a) lam^2 + ((v1^2+v2^2)w - a) lam - a v1^2 w = 0
    # Cubic discriminant in lam: b^2 c^2 - 4 a c^3 - 4 b^3 d - 27 a^2 d^2 + 18 a b c d with a=-1, b=1+a_sh, c=(v1^2+v2^2)w - a_sh, d=-a_sh*v1^2*w
    p_s = float(v1_sh * v1_sh + v2_sh * v2_sh)
    q_s = float(a_sh * v1_sh * v1_sh)
    b_s, a_f = 1.0 + float(a_sh), float(a_sh)
    # Expand disc(w) = d3*w^3 + d2*w^2 + d1*w + d0 directly from (a=-1, b=b_s, c=p_s*w - a_f, d=-q_s*w):
    d3_sh = 4.0 * (p_s ** 3)
    d2_sh = (b_s ** 2) * (p_s ** 2) - 12.0 * (p_s ** 2) * a_f - 27.0 * (q_s ** 2) + 18.0 * b_s * p_s * q_s
    d1_sh = -2.0 * (b_s ** 2) * p_s * a_f + 12.0 * p_s * (a_f ** 2) + 4.0 * (b_s ** 3) * q_s - 18.0 * b_s * a_f * q_s
    d0_sh = (b_s ** 2) * (a_f ** 2) - 4.0 * (a_f ** 3)
    # Find the unique real root of the cubic via bisection and factor out the remaining quadratic for the complex pair
    lo_c, hi_c = -10.0, 0.0
    for _ in range(100):
        mid_c = 0.5 * (lo_c + hi_c)
        if ((d3_sh * mid_c + d2_sh) * mid_c + d1_sh) * mid_c + d0_sh < 0.0:
            lo_c = mid_c
        else:
            hi_c = mid_c
    w_real_sh = 0.5 * (lo_c + hi_c)
    # Deflate cubic by (w - w_real_sh) -> q2*w^2 + q1*w + q0
    q2_sh = d3_sh
    q1_sh = d2_sh + d3_sh * w_real_sh
    q0_sh = d1_sh + q1_sh * w_real_sh
    # Complex conjugate roots satisfy |w|^2 = q0_sh / q2_sh
    require(q1_sh * q1_sh < 4.0 * q2_sh * q0_sh, "3x3 SH discriminant expected complex conjugate roots")
    # Note: 3x3 SH check computes the nearest discriminant-root modulus (sheet tracking is not run here).
    w_mod_sh = min(abs(w_real_sh), math.sqrt(q0_sh / q2_sh))
    R_sh = math.sqrt(w_mod_sh)
    rd_sh, r3b4_sh = R_sh * D_sh, (R_sh ** 3) * b4_sh
    require(abs(R_sh - 0.316100055) < 1e-7 and abs(rd_sh - 0.028449005) < 1e-7 and abs(r3b4_sh - 0.025398659) < 1e-7,
            f"3x3 SH computed values mismatch: R={R_sh}, RD={rd_sh}, R3b4={r3b4_sh}")

    # (3) Boosted MC (c_s in {0.5, 0.95}): w^2 - k^2 + i*gamma*(w - c_s*k) = 0
    #     Discriminant in w: -gamma^2 + 4*k^2 + 4*i*gamma*c_s*k = 0 -> k = (-i*gamma*c_s +- 1)/2 -> |k| = gamma/2 (since gamma^2 c_s^2 + 1 = gamma^2)
    def boosted_mc_rg(cs_v: float) -> float:
        gam = 1.0 / math.sqrt(1.0 - cs_v * cs_v)
        # Solve quadratic discriminant 4 k^2 + 4 i gamma c_s k - gamma^2 = 0 directly
        k_root = (-4j * gam * cs_v + cmath.sqrt(-16.0 * (gam ** 2) * (cs_v ** 2) + 16.0 * (gam ** 2))) / 8.0
        r_phys = abs(k_root)
        # Verify double root of P(w, k_root) = w^2 + i*gam*w - k_root^2 - i*gam*c_s*k_root = 0 at w = -i*gam/2
        w_dbl = -0.5j * gam
        require(abs(w_dbl * w_dbl - k_root * k_root + 1j * gam * (w_dbl - cs_v * k_root)) < 1e-14,
                f"Boosted MC double-root check failed at c_s={cs_v}")
        # Small-k expansion w = c_s k - (i/2) Gamma_s k^2: plug into P -> Gamma_s = 2*(1 - c_s^2)/gam
        gamma_s = 2.0 * (1.0 - cs_v * cs_v) / gam
        return r_phys * gamma_s

    # (4) Conformal MIS maximal-causality sound (c_eta = 1/2, c_s = 1/sqrt(3)):
    #     P_mis(w, k) = (w + i)(w^2 - k^2/3) - (2/3) w k^2 = w^3 + i w^2 - k^2 w - (i/3) k^2 = 0
    #     Cubic discriminant in w: (4/3) k^2 (3 k^4 - 3 k^2 + 1) -> roots k^2 = (3 +- i*sqrt(3))/6 -> |k^2| = 1/sqrt(3)
    #     (checks the displayed discriminant root; full branch identification is not run here)
    k2_mis = complex(0.5, math.sqrt(3.0) / 6.0)
    require(abs(3.0 * k2_mis * k2_mis - 3.0 * k2_mis + 1.0) < 1e-15, "Conformal MIS disc root check failed")
    R_mis = math.sqrt(abs(k2_mis))
    rg_mis = R_mis * (2.0 / 3.0)
    require(abs(rg_mis - 2.0 / (3.0 ** 1.25)) < 1e-15, "Conformal MIS R*Gamma_s mismatch")

    # (5) Conformal BDNK sound (Serantes arXiv:2612.02945 Section 7.3.1, nonnormal 4x4 pencil, Prop. 6.7):
    #     Exact rational matrix check at the causal corner (a1, a2) = (4, 4), bar_eta = 1 (c_s = 1/sqrt(3), Gamma_s = 4/3):
    #     Here chi = 0, c_s^2 = 1/3, phi^2 = 2/3, H_nh = (1/8)[[3, -1], [1, 1]].
    #     Conjugating s*I + p*V + H by diag(1, c_s, c_s*phi, c_s*phi) gives a purely rational 4x4 matrix with
    #     identical determinant P(s, w = -p^2) = (s^2 + s/4)^2 + w*(s^2 + s/4 + 1/48).
    for s_val in (Fraction(0), Fraction(1, 4), Fraction(-1, 8), Fraction(1, 2), Fraction(-3, 5)):
        for p_val in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 5)):
            w_val = -(p_val * p_val)
            M_bdnk = [
                [s_val, p_val * Fraction(1, 3), Fraction(0), Fraction(0)],
                [p_val, s_val, p_val * Fraction(2, 3), Fraction(0)],
                [Fraction(0), p_val, s_val + Fraction(3, 8), Fraction(-1, 8)],
                [Fraction(0), Fraction(0), Fraction(1, 8), s_val + Fraction(1, 8)],
            ]
            det_bdnk = det_frac(M_bdnk)
            u_bdnk = s_val * s_val + Fraction(1, 4) * s_val
            p_fac = u_bdnk * u_bdnk + w_val * (u_bdnk + Fraction(1, 48))
            require(det_bdnk == p_fac, f"BDNK (4,4) exact 4x4 matrix det mismatch at s={s_val}, p={p_val}")
    # Verify s = -1/8 is a double root of P(s, -3/64) = 0 (hydro-nonhydro collision at w = -3/64 -> R_phys = sqrt(3)/8):
    s_coll, w_coll = Fraction(-1, 8), Fraction(-3, 64)
    u_coll = s_coll * s_coll + Fraction(1, 4) * s_coll
    require(u_coll == Fraction(-1, 64) and u_coll * u_coll + w_coll * (u_coll + Fraction(1, 48)) == 0,
            "BDNK (4,4) collision root check failed")
    # dP/ds = (2s + 1/4)*(2u + w) vanishes at s = -1/8 because 2s + 1/4 = 0!
    require(2 * s_coll + Fraction(1, 4) == 0, "BDNK (4,4) double-root derivative check failed")
    R_bdnk_44 = math.sqrt(3.0) / 8.0
    rg_bdnk_44 = R_bdnk_44 * (4.0 / 3.0)  # sqrt(3)/6 ~ 0.28867513
    require(abs(rg_bdnk_44 - math.sqrt(3.0) / 6.0) < 1e-15 and rg_bdnk_44 < 0.25 * gs_rev_conf,
            "BDNK (4,4) R_phys*Gamma_s check failed")
    # Three scales on BDNK (4,4) nonhydrodynamic block H_nh = (1/8)[[3, -1], [1, 1]]:
    # Re H_nh = diag(3/8, 1/8) -> gamma_nh = 1/8, sigma_min = (sqrt(5) - 1)/8, eigenvalues = 1/4 (defective Jordan block).
    bdnk_gamma = 0.125
    bdnk_tau_inv = (math.sqrt(5.0) - 1.0) / 8.0
    bdnk_min_re = 0.25
    require(bdnk_gamma < bdnk_tau_inv < bdnk_min_re, "BDNK (4,4) scale ordering mismatch")
    # Explicit similarity S = diag(1, 1, 1, t) at t = 2 (Section 6.3):
    # Commutes with tridiagonal V (chi = 0), preserves spectral curve, and shifts H_nh(2) = (1/8)[[3, -1/2], [2, 1]]
    # whose Hermitian part [[3/8, 3/32], [3/32, 1/8]] has exact eigenvalues {3/32, 13/32} (gamma_nh: 1/8 -> 3/32).
    Hs_nh_t2 = [[Fraction(3, 8), Fraction(3, 32)], [Fraction(3, 32), Fraction(1, 8)]]
    tr_t2 = Hs_nh_t2[0][0] + Hs_nh_t2[1][1]
    det_t2 = Hs_nh_t2[0][0] * Hs_nh_t2[1][1] - Hs_nh_t2[0][1] * Hs_nh_t2[1][0]
    require(tr_t2 == Fraction(3, 32) + Fraction(13, 32) and det_t2 == Fraction(3, 32) * Fraction(13, 32),
            "BDNK (4,4) similarity t=2 Hermitian eigenvalues mismatch")
    for s_val in (Fraction(0), Fraction(-1, 8), Fraction(1, 2)):
        for p_val in (Fraction(0), Fraction(1, 4), Fraction(3, 5)):
            M_bdnk_t2 = [
                [s_val, p_val * Fraction(1, 3), Fraction(0), Fraction(0)],
                [p_val, s_val, p_val * Fraction(2, 3), Fraction(0)],
                [Fraction(0), p_val, s_val + Fraction(3, 8), Fraction(-1, 16)],
                [Fraction(0), Fraction(0), Fraction(1, 4), s_val + Fraction(1, 8)],
            ]
            u_bdnk = s_val * s_val + Fraction(1, 4) * s_val
            require(det_frac(M_bdnk_t2) == u_bdnk * u_bdnk - (p_val * p_val) * (u_bdnk + Fraction(1, 48)),
                    "BDNK (4,4) similarity t=2 spectral curve invariance failed")

    # Exact rational verification of Proposition 6.7's polynomial identities across the conformal BDNK causal window
    # (P_raw == P_id on a 5x5x5x5 grid uniquely pins the degree-4 polynomial identity in (x, y, r, Q)):
    sample_q = (Fraction(1, 20), Fraction(1, 10), Fraction(1, 7), Fraction(1, 5), Fraction(1, 4))
    for xv in sample_q:
        for yv in sample_q:
            for rv in (Fraction(1, 30), Fraction(1, 15), Fraction(1, 10), Fraction(1, 8), Fraction(1, 5)):
                for qv in (Fraction(0), Fraction(1, 128), Fraction(1, 64), Fraction(1, 32), Fraction(1, 16)):
                    p_raw = (rv * rv - qv) * ((xv - rv) * (yv - rv) - (1 - 4 * xv) * qv) - 4 * qv * rv * ((xv + yv) * rv - xv * yv)
                    a_rq = rv * rv - (1 - 4 * rv) * qv
                    p_id = a_rq * ((xv - rv) * (yv - rv) - qv) - 4 * qv * (qv - rv * rv) * (xv - rv)
                    require(p_raw == p_id, f"Prop. 6.7 BDNK polynomial identity mismatch at ({xv},{yv},{rv},{qv})")
                # Verify P(r, r^2/(1-4r)) == -16 r^5 (x-r) / (1-4r)^2
                q_test = (rv * rv) / (1 - 4 * rv)
                a_t = rv * rv - (1 - 4 * rv) * q_test
                p_t = a_t * ((xv - rv) * (yv - rv) - q_test) - 4 * q_test * (q_test - rv * rv) * (xv - rv)
                p_t_exp = (-16 * (rv ** 5) * (xv - rv)) / ((1 - 4 * rv) ** 2)
                require(p_t == p_t_exp, f"Prop. 6.7 BDNK test-value identity mismatch at ({xv},{yv},{rv})")
    # Verify corner Q_0 = 1/64 factorization P(1/4, 1/4; r, 1/64) == (8r-1)^2 (16r^2 - 4r - 1) / 1024
    q0_bdnk = Fraction(1, 64)
    for rv in (Fraction(1, 32), Fraction(1, 16), Fraction(1, 10), Fraction(1, 8), Fraction(3, 16), Fraction(7, 32)):
        a_c = rv * rv - (1 - 4 * rv) * q0_bdnk
        p_c = a_c * ((Fraction(1, 4) - rv) ** 2 - q0_bdnk) - 4 * q0_bdnk * (q0_bdnk - rv * rv) * (Fraction(1, 4) - rv)
        p_c_exp = ((8 * rv - 1) ** 2) * (16 * rv * rv - 4 * rv - 1) / Fraction(1024)
        require(p_c == p_c_exp and p_c <= 0, f"Prop. 6.7 BDNK corner factorization failed at r={rv}")
    # Auxiliary Q_-(r) numerical sanity grid (40 x 40 = 1,600 (x, y) points across 0 < x <= 1/4, 0 < y <= (1-x)/3;
    # samples the upper bound sqrt(3 max_r Q_-(r)) * 4/3 rather than independently computing every complex discriminant root)
    bdnk_grid_max_rg = 0.0
    bdnk_grid_pts = 0
    for ix in range(1, 41):
        xv_f = 0.25 * ix / 40.0
        ymax_f = (1.0 - xv_f) / 3.0
        for iy in range(1, 41):
            yv_f = ymax_f * iy / 40.0
            m_f = min(xv_f, yv_f)
            q_max_pt = 0.0
            for ir in range(1, 80):
                rf = m_f * ir / 80.0
                c2_b = 1.0 - 4.0 * xv_f
                c1_b = -4.0 * rf * rf * yv_f - 2.0 * rf * rf + 4.0 * rf * xv_f * yv_f + rf * xv_f + rf * yv_f - xv_f * yv_f
                c0_b = rf * rf * (xv_f - rf) * (yv_f - rf)
                if abs(c2_b) < 1e-14:
                    qm = -c0_b / c1_b
                else:
                    disc_b = max(0.0, c1_b * c1_b - 4.0 * c2_b * c0_b)
                    qm = (-c1_b - math.sqrt(disc_b)) / (2.0 * c2_b)
                if qm > q_max_pt:
                    q_max_pt = qm
            require(q_max_pt <= 1.0 / 64.0 + 1e-14, f"BDNK grid exceeded Q_0=1/64 at ({xv_f},{yv_f}): {q_max_pt}")
            rg_pt = math.sqrt(3.0 * q_max_pt) * (4.0 / 3.0)
            if rg_pt > bdnk_grid_max_rg:
                bdnk_grid_max_rg = rg_pt
            bdnk_grid_pts += 1
    require(bdnk_grid_max_rg <= math.sqrt(3.0) / 6.0 + 1e-12 and bdnk_grid_max_rg > 0.2885,
            f"BDNK causal-window grid scan max out of range: {bdnk_grid_max_rg}")

    # Published-value inequality checks (RTA_shear, RTA_charge, Wigner, N4_SYM values entered from cited literature;
    # MC_v1, SH_3x3, Boosted_MC, Conformal_MIS, Conformal_BDNK_4_4 computed above from defining polynomials/matrices)
    hssw_diff_parab = lambda x: (256.0 - 15.0 * math.pi * x * (8.0 + 3.0 * math.pi * x)) / (90.0 * math.pi)
    for name, rd_b, b4_b in [
        ("MC_v1", R_mc * D_mc, (R_mc ** 3) * b4_mc),
        ("SH_3x3", rd_sh, r3b4_sh),
        ("RTA_shear", 0.30, 0.019286),
        ("RTA_charge", math.pi / 6.0, -(math.pi ** 3) / 360.0),
        ("Wigner_2p1D_RTA", 0.5, 0.0),
        ("N4_SYM_shear", 0.7457, -0.2544),
    ]:
        require(0.0 < rd_b < 8.0 / (3.0 * math.pi), f"Table 1 diffusion benchmark {name} outside reversible wall")
        require(-64.0 / (15.0 * math.pi) <= b4_b <= hssw_diff_parab(-rd_b),
                f"Table 1 diffusion benchmark {name} violates HSSW bounds")
    for name, cs_b, gs_b in [
        ("Boosted_MC_05", 0.5, boosted_mc_rg(0.5)),
        ("Boosted_MC_095", 0.95, boosted_mc_rg(0.95)),
        ("Conformal_MIS_max_causal", 1.0 / math.sqrt(3.0), rg_mis),
        ("Conformal_BDNK_4_4", 1.0 / math.sqrt(3.0), rg_bdnk_44),
        ("N4_SYM_sound", 1.0 / math.sqrt(3.0), 2.0 * math.sqrt(2.0) / 3.0),
    ]:
        hssw_s = 32.0 / (3.0 * math.pi) - math.pi * (cs_b ** 2)
        require(0.0 < gs_b < hssw_s, f"Table 1 sound benchmark {name} violates published HSSW bound")

    # Verify HSSW boundary-pole open-disc extremizer omega_*(z) = i * [P(z) - (2/pi)*(1+z^2)/(1-z^2)]
    # (arXiv:2305.07703 App. A Eq. (32) at a_1 = 1)
    c2_coeff = Fraction(-4, 3) - Fraction(4, 1)
    require(c2_coeff == Fraction(-16, 3), "Open-disc extremizer z^2 coefficient != -16/3")
    def omega_star_disc(z: complex) -> complex:
        p_val = ((1.0 - z * z) / (math.pi * z)) * cmath.log((1.0 + z) / (1.0 - z))
        return 1j * (p_val - (2.0 / math.pi) * (1.0 + z * z) / (1.0 - z * z))

    for j in range(-199, 200):
        if j == 0:
            continue
        x = j / 200.0
        require(omega_star_disc(x).imag <= 1e-14, f"omega_*(x) real-axis violation at x={x}")
    for r in (0.1, 0.5, 0.9, 0.99, 0.999):
        for j in range(1, 360):
            th = 2.0 * math.pi * j / 360.0
            z = r * cmath.exp(1j * th)
            require(omega_star_disc(z).imag - abs(z.imag) <= 1e-13, f"omega_*(z) disc violation at r={r}, th={th}")
    z0 = 1e-2
    d_est = (omega_star_disc(z0) / (-1j * z0 * z0)).real
    require(abs(d_est - 16.0 / (3.0 * math.pi)) < 1e-3, f"omega_* small-z D mismatch: {d_est}")

    # Verify Proposition 5.2 (Appendix B): Chebyshev-U_n coupled reversible realization of lambda_a(z) = lambda_ext(a z) / a
    # Test A (a = 0.98): ||V_a|| <= 1, min h_a > 0, sampled grid isolation check on |z| <= 0.95,
    # Re(g_{a, e^{i phi}}(x)) > 0 on |z| = 1, and D_a = a * 8/(3pi).
    # Test B (a = 0.90, reported separately below): truncated 80-mode Chebyshev eigenvector residual < 1e-13.
    require(Fraction(8 * 1, 4 * 1 - 1) == Fraction(8, 3), "omega_ext D coeff != 8/3")
    def omega_ext_rev(k: complex) -> complex:
        if abs(k) < 1e-8:
            return -1j * (8.0 / (3.0 * math.pi)) * (k * k)
        return (-2j / math.pi) * (((k * k + 1.0) / (2.0 * k)) * cmath.log((1.0 + k) / (1.0 - k)) - 1.0)

    def lam_ext_rev(z: complex) -> complex:
        return 1j * omega_ext_rev(-1j * z)

    max_ext_I = 0.0
    for r in (0.1, 0.5, 0.85, 0.98):
        for j in range(1, 360):
            th = 2.0 * math.pi * j / 360.0
            k = r * cmath.exp(1j * th)
            om = omega_ext_rev(k)
            v_I = abs(om.real) - abs(k.real)
            v_II = k.real * (k.real * om.imag - k.imag * om.real)
            v_mc = om.imag - abs(k.imag)
            if v_I > max_ext_I:
                max_ext_I = v_I
            require(v_I <= 1e-13, f"omega_ext (I) violation at r={r}, th={th}: {v_I}")
            require(v_II <= 1e-13, f"omega_ext (II) violation at r={r}, th={th}: {v_II}")
            require(v_mc <= 1e-13, f"omega_ext microcausality violation at r={r}, th={th}: {v_mc}")
    k0_ext = 0.3 + 0.2j
    om_series = sum(-1j * (8.0 * n / (math.pi * (4 * n * n - 1))) * (k0_ext ** (2 * n)) for n in range(1, 40))
    require(abs(omega_ext_rev(k0_ext) - om_series) < 1e-14, "omega_ext closed-form vs series mismatch")

    a_cheb = 0.98
    def vh_cheb(a_val: float, x: float) -> tuple[float, float]:
        s = math.sqrt(max(0.0, 1.0 - x * x))
        if s > 1e-7:
            L = lam_ext_rev(a_val * complex(x, s)) / a_val
            v = L.imag / s
            h = L.real - x * v
            return v, h
        dL = (2.0 / math.pi) * (-(1.0 + a_val * a_val) / (a_val * a_val) * math.atan(a_val)
                                + (1.0 - a_val * a_val) / (a_val * (1.0 + a_val * a_val)))
        v = dL if x > 0.0 else -dL
        h = (lam_ext_rev(complex(a_val, 0.0)) / a_val).real - dL
        return v, h

    xs_cheb = [-1.0 + 2.0 * j / 200.0 for j in range(201)]
    vs_cheb = [vh_cheb(a_cheb, x)[0] for x in xs_cheb]
    hs_cheb = [vh_cheb(a_cheb, x)[1] for x in xs_cheb]
    cheb_max_v = max(abs(v) for v in vs_cheb)
    cheb_min_h = min(hs_cheb)
    require(cheb_max_v <= 1.0 and cheb_max_v > 0.99, f"Chebyshev-U_n ||V_a|| out of range: {cheb_max_v}")
    require(cheb_min_h > 0.365, f"Chebyshev-U_n min h_a too small: {cheb_min_h}")

    # Finite-grid isolation sanity check over 6 radii |z| <= 0.95, 72 angles, 201 x-points
    # (upper bound on continuum inf; uniform isolation is proved analytically in Appendix B, Prop. 5.2 Step 3)
    # AND sampled Re(g_{a, e^{i phi}}(x)) > 0 on |z| = 1
    cheb_min_disc_gap = 1e9
    for rad in (0.0, 0.25, 0.5, 0.75, 0.90, 0.95):
        n_th = 1 if rad == 0.0 else 72
        for j in range(n_th):
            th = math.pi * j / max(1, n_th - 1) if n_th > 1 else 0.0
            z = rad * cmath.exp(1j * th)
            Lz = lam_ext_rev(a_cheb * z) / a_cheb
            for v_val, h_val in zip(vs_cheb, hs_cheb):
                gap = abs(h_val + z * v_val - Lz)
                if gap < cheb_min_disc_gap:
                    cheb_min_disc_gap = gap
    require(cheb_min_disc_gap > 3.0e-4, f"Chebyshev-U_n full-disc isolation gap too small: {cheb_min_disc_gap}")

    # On the unit circle z = e^{i phi} with y = cos(phi), 1 - 2*x*z + z^2 = 2*z*(y - x),
    # and lambda_a(e^{i phi}) = h_a(y) + e^{i phi} v_a(y), so Re(g_{a, e^{i phi}}(x)) simplifies directly to
    # [y*(h_a(x) - h_a(y)) + (v_a(x) - v_a(y))] / [2*(y - x)].
    cheb_min_re_g = 1e9
    for i_x in range(0, len(xs_cheb), 2):
        for j_y in range(0, len(xs_cheb), 2):
            if i_x == j_y:
                continue
            val = (xs_cheb[j_y] * (hs_cheb[i_x] - hs_cheb[j_y]) + (vs_cheb[i_x] - vs_cheb[j_y])) / (2.0 * (xs_cheb[j_y] - xs_cheb[i_x]))
            if val < cheb_min_re_g:
                cheb_min_re_g = val
    require(cheb_min_re_g > 0.08, f"Chebyshev-U_n Re(g) on |z|=1 not positive: {cheb_min_re_g}")

    # Separate Test B: direct eigenvector check (H_a + z V_a) psi(z) = lam_a(z) psi(z)
    # in Chebyshev-U_n basis at a = 0.90 (80 modes, rows 0..24)
    a_eig = 0.90
    N_eig = 80
    def cheb_coeff(m: int) -> float:
        if m <= 0 or m % 2 == 1:
            return 0.0
        n = m // 2
        return ((-1.0) ** n) * (8.0 * n / (math.pi * (4 * n * n - 1))) * (a_eig ** (2 * n - 1))
    z_eig = 0.4 + 0.3j
    lam_eig = lam_ext_rev(a_eig * z_eig) / a_eig
    psi_eig = [z_eig ** k for k in range(N_eig)]
    max_eig_res = 0.0
    for i in range(25):
        row_val = 0j
        for j in range(N_eig):
            vij = sum(cheb_coeff(i + j + 1 - 2 * l) for l in range(min(i, j) + 1))
            hij = -sum(cheb_coeff(i + j - 2 * l) for l in range(min(i, j))) if (i >= 1 and j >= 1) else 0.0
            row_val += (hij + z_eig * vij) * psi_eig[j]
        err = abs(row_val - lam_eig * psi_eig[i])
        if err > max_eig_res:
            max_eig_res = err
    require(max_eig_res < 1e-13, f"Chebyshev-U_n eigenvector residual too large: {max_eig_res}")
    cheb_D_a = a_cheb * 8.0 / (3.0 * math.pi)
    require(abs(cheb_D_a - 0.8318498359) < 1e-7, f"Chebyshev-U_n D_a mismatch: {cheb_D_a}")

    # Verify Appendix C Item 2: piecewise near-origin + outer-disc selection for
    # f_{r,eps}(k) = (1-eps)*omega_*(r*k)/r - (i*eps/2)*k^2 (including small |k| down to 1e-5 along y = +-x^3)
    r_ap, eps_ap = 0.99, 0.01
    def f_approx(k: complex) -> complex:
        if abs(k) < 1e-14:
            return 0j
        return (1.0 - eps_ap) * (omega_star_disc(r_ap * k) / r_ap) - 0.5j * eps_ap * (k * k)

    b2_ap = -((1.0 - eps_ap) * r_ap * 16.0 / (3.0 * math.pi) + 0.5 * eps_ap)
    delta_ap = min(0.05, 0.5 * eps_ap / (2.0 * abs(b2_ap) + 1.0))
    def v_piecewise_ap(k: complex) -> float:
        if abs(k) <= delta_ap:
            return -2.0 * b2_ap * k.imag  # c_1' = 0, a = 0 for omega_*
        return 1.0 if k.imag > 0 else (-1.0 if k.imag < 0 else 0.0)

    test_ks_ap: list[complex] = []
    for rad in (1e-5, 1e-4, 1e-3, 0.5 * delta_ap, delta_ap, 1.01 * delta_ap, 0.05, 0.3, 0.7, 0.95, 1.0):
        for j in range(1, 180):
            th = 2.0 * math.pi * j / 180.0
            test_ks_ap.append(rad * cmath.exp(1j * th))
    for exp_x in (-1, -2, -3, -4, -5):
        xv_ap = 10.0 ** exp_x
        test_ks_ap.append(complex(xv_ap, xv_ap ** 3))
        test_ks_ap.append(complex(xv_ap, -(xv_ap ** 3)))
        test_ks_ap.append(complex(xv_ap, 0.0))

    max_rho_needed = 0.0
    for k in test_ks_ap:
        fk = f_approx(k)
        slack = abs(k.imag) - fk.imag
        lower_slack = 0.5 * eps_ap * (abs(k.imag) + k.real * k.real)
        require(slack + 1e-13 >= lower_slack, f"f_{{r,eps}} slack bound failed at k={k}")
        v_choice = v_piecewise_ap(k)
        require(abs(v_choice) <= 1.0 + 1e-15, f"f_{{r,eps}} |v| > 1 at k={k}: {v_choice}")
        h_val = k.imag * v_choice - fk.imag
        require(h_val > 0.0, f"f_{{r,eps}} nonpositive h at k={k}")
        rho_pt = abs(fk.real - k.real * v_choice) / h_val
        if rho_pt > max_rho_needed:
            max_rho_needed = rho_pt
    d_fapprox = (1.0 - eps_ap) * r_ap * (16.0 / (3.0 * math.pi)) + 0.5 * eps_ap
    require(d_fapprox > 1.66 and max_rho_needed < 1000.0,
            f"f_{{r,eps}} density check failed: D={d_fapprox}, rho={max_rho_needed}")

    # Verify Appendix C Item 2 smooth outer-annulus multipliers at D = 0.9 on {1/(4D) <= |k| <= 1}:
    D_ann = 0.9
    ann_min_h = min(D_ann, 1.0 - D_ann) / (16.0 * D_ann * D_ann)
    ann_max_rho = abs(2.0 * D_ann - 1.0) / (2.0 * min(D_ann, 1.0 - D_ann))
    for rad in (1.0 / (4.0 * D_ann), 0.5, 0.8, 1.0):
        for j in range(36):
            th = 2.0 * math.pi * j / 36.0
            k_a = rad * cmath.exp(1j * th)
            va = k_a.imag
            ha = D_ann * (k_a.real ** 2) + (1.0 - D_ann) * (k_a.imag ** 2)
            ba = (2.0 * D_ann - 1.0) * k_a.real * k_a.imag
            require(abs(va) <= 1.0 + 1e-15 and ha >= ann_min_h - 1e-15 and abs(ba) / ha <= ann_max_rho + 1e-14,
                    f"Appendix C outer-annulus bounds failed at k={k_a}")
            require(abs((k_a * va - 1j * (ha + 1j * ba)) - (-1j * D_ann * k_a * k_a)) < 1e-14,
                    f"Appendix C outer-annulus dispersion identity failed at k={k_a}")

    # Verify Theorem 6.3 zero-momentum spectrum of H_perp and three-scale hierarchy:
    # (gamma = 1/625 = 0.0016, tau_star^{-1} = sigma_min(H_perp) ~ 0.23566, min Re sigma(H_perp) ~ 0.22864,
    #  with k=0 spectrum {1, 0.52031, 0.22864 +- 0.52948i}) via pure-stdlib cubic solvers.
    HO_int = [[66, -183, -99], [-183, 531, -517], [151, 383, 14]]
    tr_HO = 66 + 531 + 14  # 611
    m2_HO = (66 * 531 - (-183) * (-183)) + (66 * 14 - (-99) * 151) + (531 * 14 - (-517) * 383)
    det_HO = 42253515
    lo_r, hi_r = 0.0, 1000.0
    for _ in range(100):
        mid_r = 0.5 * (lo_r + hi_r)
        if ((mid_r - tr_HO) * mid_r + m2_HO) * mid_r - det_HO < 0.0:
            lo_r = mid_r
        else:
            hi_r = mid_r
    r1_HO = 0.5 * (lo_r + hi_r)
    re_pair_HO = 0.5 * (tr_HO - r1_HO)
    im_pair_HO = math.sqrt(max(0.0, det_HO / r1_HO - re_pair_HO * re_pair_HO))
    real_eig_HO = r1_HO / 625.0
    osc_re_HO = re_pair_HO / 625.0
    osc_im_HO = im_pair_HO / 625.0
    min_re_spec_Hperp = min(1.0, real_eig_HO, osc_re_HO)
    require(abs(min_re_spec_Hperp - 0.2286436) < 1e-5 and abs(osc_im_HO - 0.5294806) < 1e-5 and abs(real_eig_HO - 0.5203128) < 1e-5,
            f"N=5 spectrum mismatch: real={real_eig_HO}, osc={osc_re_HO}+-{osc_im_HO}i")

    # Compute sigma_min(H_perp) = tau_star^{-1} from smallest eigenvalue of (H_{O,int}^T H_{O,int}) / 625^2
    G_HO = [[sum(HO_int[k][i] * HO_int[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    tr_G = G_HO[0][0] + G_HO[1][1] + G_HO[2][2]
    m2_G = (
        (G_HO[0][0] * G_HO[1][1] - G_HO[0][1] * G_HO[1][0])
        + (G_HO[0][0] * G_HO[2][2] - G_HO[0][2] * G_HO[2][0])
        + (G_HO[1][1] * G_HO[2][2] - G_HO[1][2] * G_HO[2][1])
    )
    det_G = det_HO * det_HO
    lo_g, hi_g = 0.0, 50000.0
    for _ in range(100):
        mid_g = 0.5 * (lo_g + hi_g)
        # Characteristic polynomial p(x) = x^3 - tr_G x^2 + m2_G x - det_G; at x=0, p(0) = -det_G < 0; crosses 0 upward at smallest root
        if ((mid_g - tr_G) * mid_g + m2_G) * mid_g - det_G < 0.0:
            lo_g = mid_g
        else:
            hi_g = mid_g
    sigma_min_Hperp = min(1.0, math.sqrt(0.5 * (lo_g + hi_g)) / 625.0)
    tau_star_N5 = 1.0 / sigma_min_Hperp
    require(abs(sigma_min_Hperp - 0.2356603) < 1e-5 and abs(tau_star_N5 - 4.243396) < 1e-4,
            f"N=5 sigma_min / tau_star mismatch: sigma_min={sigma_min_Hperp}, tau_star={tau_star_N5}")

    # Floating-point Newton continuation sanity check along t * w_0 (t in [0, 1])
    # (Rigorous interval-certified sheet separation proving R_phys(V_*, H_*) = |w_0|^{1/2} exact
    #  via 3,072 Arb Rouche inequalities is performed in Suite 6 `--with-arb`.)
    w0_n5 = -0.068609672036677914 + 0.043350001825085513j
    def p_int_eval(lam: complex, w: complex) -> tuple[complex, complex]:
        p_val = (
            -48828125.0 * (lam ** 5)
            + 96562500.0 * (lam ** 4)
            + (97656250.0 * w - 75593750.0) * (lam ** 3)
            + (-97656250.0 * w + 36310078.0) * (lam ** 2)
            + (-48828125.0 * w * w + 70242875.0 * w - 8450703.0) * lam
            + 1093750.0 * w * w - 25680625.0 * w
        )
        dp_val = (
            -244140625.0 * (lam ** 4)
            + 386250000.0 * (lam ** 3)
            + 3.0 * (97656250.0 * w - 75593750.0) * (lam ** 2)
            + 2.0 * (-97656250.0 * w + 36310078.0) * lam
            + (-48828125.0 * w * w + 70242875.0 * w - 8450703.0)
        )
        return p_val, dp_val

    lam_tr = 0j
    for step in range(1, 401):
        t_frac = step / 400.0
        w_cur = t_frac * w0_n5
        for _ in range(25):
            pv, dpv = p_int_eval(lam_tr, w_cur)
            if abs(dpv) < 1e-12:
                break
            lam_tr -= pv / dpv
    pv_end, dpv_end = p_int_eval(lam_tr, w0_n5)
    # Normalized check (monic scale 48828125) that the tracked hydro branch hits a double root (P=0, dP/dlam=0) at w0_n5
    require(abs(pv_end) / 48828125.0 < 1e-12 and abs(dpv_end) / 48828125.0 < 1e-5,
            f"N=5 hydro branch collision at w_0 failed: |P|/lc={abs(pv_end)/48828125.0}, |dP|/lc={abs(dpv_end)/48828125.0}")

    # Verify Appendix C Item 3 rescaled 6D RTA pencil imaginary-axis scan (s = i t)
    max_z_unscaled = max(
        (t / 3.0) * (1.0 / (t * t + 1.0) + 1.0 / (t * t + 0.25) + 1.0 / (t * t + 1.0 / 9.0))
        for t in (k / 2000.0 for k in range(1, 10000))
    )
    r_6d_imag_scan = 2.0 * max_z_unscaled
    require(0.934 < max_z_unscaled < 0.936 and r_6d_imag_scan > 1.869, f"6D RTA imag-axis scan mismatch: {r_6d_imag_scan}")

    # Verify elementary open-disc sound branch omega_a(k) in H_disc(1) (Appendix C Item 1; Prop. 5.1(4))
    # and regression-check against published HSSW sound bound 32/(3pi) - pi*c_s^2
    ratios: dict[str, float] = {}
    for a in [4.0, 8.0, 12.0, 16.0]:
        eps = 1.0 / (1.0 + math.exp(a / 2.0) + math.exp(-a / 2.0))
        delta = 2.0 * eps * math.exp(-a / 2.0)
        one_m_cs = delta + (2.0 * a / math.pi) * eps
        cs_val = 1.0 - one_m_cs
        gamma_s = (4.0 * a * a / (math.pi * math.pi)) * eps
        require(gamma_s <= 32.0 / (3.0 * math.pi) - math.pi * (cs_val ** 2) + 1e-12,
                f"omega_a violated published HSSW sound bound at a={a}")

        for j in range(-200, 201):
            x = 0.999 * j / 200.0
            hx = (1.0 / math.pi) * math.log((1.0 + x) / (1.0 - x))
            om = (1.0 - delta) * x - 1j * eps * (1.0 - x * x) * (1.0 - cmath.exp(1j * a * hx))
            require(om.imag <= 1e-14, f"omega_a real-axis violation at a={a}, x={x}: {om.imag}")

        for sign in (+1.0, -1.0):
            for j in range(1, 200):
                th = sign * math.pi * j / 200.0
                k = cmath.exp(1j * th)
                hk = (1.0 / math.pi) * cmath.log((1.0 + k) / (1.0 - k))
                om = (1.0 - delta) * k - 1j * eps * (1.0 - k * k) * (1.0 - cmath.exp(1j * a * hk))
                require(om.imag - abs(k.imag) <= 1e-13, f"omega_a circle violation at a={a}, th={th}")

        k0 = 0.35 + 0.25j
        h0 = (1.0 / math.pi) * cmath.log((1.0 + k0) / (1.0 - k0))
        om0 = (1.0 - delta) * k0 - 1j * eps * (1.0 - k0 * k0) * (1.0 - cmath.exp(1j * a * h0))
        k1 = -k0.conjugate()
        h1 = (1.0 / math.pi) * cmath.log((1.0 + k1) / (1.0 - k1))
        om1 = (1.0 - delta) * k1 - 1j * eps * (1.0 - k1 * k1) * (1.0 - cmath.exp(1j * a * h1))
        require(abs(om0 + om1.conjugate()) < 1e-14, f"omega_a reality symmetry violated at a={a}")

        ratio = gamma_s / (4.0 * one_m_cs)
        require(ratio > math.log(1.0 / one_m_cs) / math.pi, f"omega_a ratio below (1/pi) ln(1/(1-c_s)) at a={a}")
        ratios[f"a={int(a)}"] = round(ratio, 4)

    return {
        "sound_rev_cs05": round(gs_rev_05, 6),
        "sound_rev_conf": round(gs_rev_conf, 6),
        "sound_hssw_cs05": round(gs_hssw_05, 6),
        "bdnk_4_4_R_Gamma_s": round(rg_bdnk_44, 6),
        "bdnk_4_4_scales": {
            "gamma_nh": bdnk_gamma,
            "tau_star_nh_inv": round(bdnk_tau_inv, 6),
            "min_Re_sigma_nh": bdnk_min_re,
        },
        "bdnk_causal_window_check": {
            "exact_identity_grid_points": 625,
            "causal_grid_points": bdnk_grid_pts,
            "grid_max_R_Gamma_s": round(bdnk_grid_max_rg, 6),
            "analytical_max_sqrt3_over_6": round(math.sqrt(3.0) / 6.0, 6),
        },
        "omega_star_disc_RD_exact_pi_coeff": str(-c2_coeff),
        "omega_ext_rev_D_exact_pi_coeff": "8/3",
        "omega_ext_max_I_viol": round(max_ext_I, 16),
        "chebyshev_isolation_a098": {
            "norm_V": round(cheb_max_v, 6),
            "min_h": round(cheb_min_h, 6),
            "min_disc_gap_b095": round(cheb_min_disc_gap, 6),
            "min_Re_g_unit_circle": round(cheb_min_re_g, 6),
            "D_a": round(cheb_D_a, 8),
        },
        "chebyshev_eigenvector_a090": {
            "modes": N_eig,
            "rows_checked": 25,
            "max_residual": float(f"{max_eig_res:.3e}"),
        },
        "f_approx_D_r099_eps001": round(d_fapprox, 6),
        "f_approx_near_origin_max_rho": round(max_rho_needed, 4),
        "N5_three_scales": {
            "gamma": 1.0 / 625.0,
            "tau_star_inv": round(sigma_min_Hperp, 6),
            "tau_star": round(tau_star_N5, 6),
            "min_Re_sigma_Hperp": round(min_re_spec_Hperp, 6),
            "real_eig": round(real_eig_HO, 6),
            "osc_pair": f"{osc_re_HO:.6f} +- {osc_im_HO:.6f}i",
        },
        "rta_6d_imag_axis_crit_est": round(r_6d_imag_scan, 6),
        "omega_a_ratios_vs_4_1mcs": ratios,
    }


# ---------------------------------------------------------------------------
# Suite 5: Lean 4 Source, AxiomAudit, THEOREM_MAP.json & Bibliography Hygiene
# (Text/metadata synchronization check — NOT a substitute for `lake build`!)
# ---------------------------------------------------------------------------

def suite_5_lean_and_metadata_hygiene(root: pathlib.Path = ROOT) -> dict[str, Any]:
    lean_file = root / "lean" / "DeterminantalHydrohedron.lean"
    audit_file = root / "lean" / "DeterminantalHydrohedron" / "AxiomAudit.lean"
    toolchain_file = root / "lean" / "lean-toolchain"
    tmap_file = root / "THEOREM_MAP.json"
    tex_file = root / "paper" / "main.tex"

    for p in (lean_file, audit_file, toolchain_file, tmap_file, tex_file):
        require(p.exists(), f"Missing required bundle file: {p.relative_to(root)}")

    tc = toolchain_file.read_text(encoding="utf-8").strip()
    require(tc == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {tc}")

    lean_src = lean_file.read_text(encoding="utf-8")
    audit_src = audit_file.read_text(encoding="utf-8")

    # Strip comments before checking for forbidden Lean tokens
    def strip_lean_comments(src: str) -> str:
        s = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        s = re.sub(r"--[^\n]*", "", s)
        return s

    lean_code = strip_lean_comments(lean_src)
    require(re.search(r"\bsorry\b", lean_code) is None, "Found `sorry` in DeterminantalHydrohedron.lean")
    require(re.search(r"\bnative_decide\b", lean_code) is None, "Found `native_decide` in DeterminantalHydrohedron.lean")
    require(re.search(r"^\s*axiom\b", lean_code, flags=re.MULTILINE) is None, "Found custom `axiom` in DeterminantalHydrohedron.lean")

    expected_theorems = 36
    lean_thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", lean_src, flags=re.MULTILINE)
    require(len(lean_thms) == expected_theorems, f"Expected {expected_theorems} Lean theorems, found {len(lean_thms)}")

    audit_prints = re.findall(r"^#print\s+axioms\s+DeterminantalHydrohedron\.([A-Za-z0-9_']+)", audit_src, flags=re.MULTILINE)
    require(set(audit_prints) == set(lean_thms) and len(audit_prints) == expected_theorems,
            "AxiomAudit.lean #print axioms list out of sync with DeterminantalHydrohedron.lean")

    m_targets = re.search(r"let\s+targets\s*:\s*List\s+Name\s*:=\s*\[(.*?)\]", audit_src, flags=re.DOTALL)
    require(m_targets is not None, "Could not locate `targets` list in AxiomAudit.lean")
    audit_targets = re.findall(r"`DeterminantalHydrohedron\.([A-Za-z0-9_']+)", m_targets.group(1))
    require(set(audit_targets) == set(lean_thms) and len(audit_targets) == expected_theorems,
            "AxiomAudit.lean `targets` list out of sync with DeterminantalHydrohedron.lean")

    tmap = json.loads(tmap_file.read_text(encoding="utf-8"))
    require(tmap["lean_package"]["audited_theorems"] == expected_theorems,
            f"THEOREM_MAP audited_theorems != {expected_theorems}")
    mapped_thms = [
        decl.split("DeterminantalHydrohedron.", 1)[1]
        for res in tmap["results"]
        for decl in res["lean_declarations"]
        if decl.startswith("DeterminantalHydrohedron.")
    ]
    require(set(mapped_thms) == set(lean_thms) and len(mapped_thms) == expected_theorems,
            f"THEOREM_MAP.json lean_declarations out of sync: mapped={len(mapped_thms)}, lean={len(lean_thms)}")

    # Check zero explicitly prefixed arXiv IDs (`arXiv:` or `arxiv.org/abs/`) across Lean, Python, and README
    # missing from paper/main.tex. (Scope: detects prefixed arXiv IDs only so ordinary 4-digit constants such as
    # 2292.6969 never trigger false positives; bare numerical arXiv references in comments are outside this regex.)
    arxiv_re = re.compile(r"(?:arXiv:|arxiv\.org/abs/)(\d{4}\.\d{4,5})")
    tex_ids = set(arxiv_re.findall(tex_file.read_text(encoding="utf-8")))
    scan_paths = [lean_file, audit_file, root / "verify.py"]
    for extra in (root / "test_verify_negative.py", root / "README.md", root / "paper" / "generate_figs.py"):
        if extra.exists():
            scan_paths.append(extra)
    code_ids: set[str] = set()
    for sp in scan_paths:
        code_ids |= set(arxiv_re.findall(sp.read_text(encoding="utf-8")))
    missing_ids = code_ids - tex_ids
    require(not missing_ids, f"arXiv IDs in code/Lean/README missing from main.tex: {sorted(missing_ids)}")

    return {
        "note": "Source/metadata hygiene only; run `(cd lean && lake build)` for Lean kernel verification.",
        "lean_theorems": len(lean_thms),
        "audit_targets": len(audit_targets),
        "mapped_theorems": len(mapped_thms),
        "tex_arxiv_ids": len(tex_ids),
    }


# ---------------------------------------------------------------------------
# Optional Suite 6 (`--with-arb`): Method 2 Native python-flint Arb Ball Enclosures
# + Exact Square-Free Discriminant + 3,072 Interval Rouche Sheet-Separation Checks
# (80-digit working precision, refinement hint tol=1e-55, maxprec=512,
#  strictly native Arb comparisons, ZERO float() casts!)
# ---------------------------------------------------------------------------

def verify_suite6_p_int_sync(
    p_int_coeffs: dict[tuple[int, int], int],
    root: pathlib.Path = ROOT,
) -> dict[tuple[int, int], int]:
    """Cross-check Suite 6's P_int coefficient dictionary live against lean/DeterminantalHydrohedron.lean."""
    lean_file = root / "lean" / "DeterminantalHydrohedron.lean"
    require(lean_file.exists(), f"Missing Lean source file: {lean_file}")
    lean_p_int = parse_lean_bivariate_poly(lean_file.read_text(encoding="utf-8"), "N5_P_int")
    require(
        p_int_coeffs == lean_p_int,
        "Suite 6 P_int mismatch vs Lean N5_P_int (live source sync failed)",
    )
    return lean_p_int


def suite_6_N5_witness_path2_arb(
    prim_coeffs: list[int],
    D_f: Fraction,
    beta4_f: Fraction,
    R_rat: Fraction,
    p_int_coeffs: dict[tuple[int, int], int] | None = None,
    root: pathlib.Path = ROOT,
) -> dict[str, Any]:
    require(p_int_coeffs is not None, "Suite 6 requires Suite 1's live-parsed N5_P_int coefficient dictionary")
    assert_free_p_int = verify_suite6_p_int_sync(p_int_coeffs, root=root)

    try:
        import flint
        from flint import arb, acb, acb_poly, fmpz_poly
    except ModuleNotFoundError as exc:
        raise VerificationError(
            "Optional --with-arb suite requires python-flint (e.g. `pip install python-flint==0.9.0`)."
        ) from exc

    flint.ctx.dps = 80

    # 1. Exact integer square-freeness of the primitive degree-8 discriminant polynomial:
    pz = fmpz_poly(prim_coeffs)
    g_sqfree = pz.gcd(pz.derivative())
    require(g_sqfree.degree() == 0, f"Discriminant not square-free: gcd degree = {g_sqfree.degree()}")

    # 2. Certified 80-digit Arb root enclosures of all 8 discriminant roots:
    p_acb = acb_poly([acb(c) for c in prim_coeffs])
    w_roots = p_acb.roots(tol=1e-55, maxprec=512)
    require(len(w_roots) == 8, f"Expected 8 roots of degree-8 resultant, got {len(w_roots)}")

    tol_rad = arb("1e-70")
    max_re_rad = arb(0)
    max_im_rad = arb(0)
    max_r_rad = arb(0)
    r_balls = []
    root_records = []
    for idx, wr in enumerate(w_roots):
        re_rad = wr.real.rad()
        im_rad = wr.imag.rad()
        require(bool(re_rad < tol_rad), f"Arb complex root real-part half-width >= 1e-70: {re_rad}")
        require(bool(im_rad < tol_rad), f"Arb complex root imag-part half-width >= 1e-70: {im_rad}")
        if bool(re_rad > max_re_rad):
            max_re_rad = re_rad
        if bool(im_rad > max_im_rad):
            max_im_rad = im_rad
        rb = abs(wr).sqrt()
        r_rad = rb.rad()
        require(bool(r_rad < tol_rad), f"Arb radial root-ball half-width >= 1e-70: {r_rad}")
        if bool(r_rad > max_r_rad):
            max_r_rad = r_rad
        r_balls.append(rb)
        root_records.append({
            "index": idx,
            "w_re": wr.real.str(75),
            "w_im": wr.imag.str(75),
            "r_abs_sqrt": rb.str(75),
            "r_lower": rb.lower().str(75),
        })

    R_all_lo = r_balls[0].lower()
    for rb in r_balls[1:]:
        cand = rb.lower()
        if bool(cand < R_all_lo):
            R_all_lo = cand
    D_arb = arb(D_f.numerator) / arb(D_f.denominator)
    beta4_arb = arb(beta4_f.numerator) / arb(beta4_f.denominator)
    RD_cert_lo = (R_all_lo * D_arb).lower()
    wall_hi = (arb(8) / (arb(3) * arb.pi())).upper()
    R_rat_arb = arb(R_rat.numerator) / arb(R_rat.denominator)

    require(bool(R_rat_arb.upper() < R_all_lo), "Native Arb R_rat.upper() < R_all_lo failed")
    require(bool(RD_cert_lo > wall_hi), "Native Arb RD_cert_lo > wall_hi failed")

    # 3. Identify the unique nearest conjugate pair and explicitly certify all 6 outer balls
    #    lie strictly above near_thresh and strictly farther from 0 than r0_ball:
    near_thresh = arb("0.285")
    nearest_upper_roots = [
        (wr, rb)
        for wr, rb in zip(w_roots, r_balls)
        if bool(rb.upper() < near_thresh) and bool(wr.imag > arb(0))
    ]
    nearest_all_roots = [rb for rb in r_balls if bool(rb.upper() < near_thresh)]
    outer_all_roots = [rb for rb in r_balls if bool(rb.lower() > near_thresh)]
    require(len(nearest_all_roots) == 2 and len(nearest_upper_roots) == 1 and len(outer_all_roots) == 6,
            f"Expected 2 nearest roots (< 0.285, 1 upper) and 6 outer roots (> 0.285), got {len(nearest_all_roots)}/{len(nearest_upper_roots)}/{len(outer_all_roots)}")
    w0_ball, r0_ball = nearest_upper_roots[0]
    for rb in outer_all_roots:
        require(bool(r0_ball.upper() < rb.lower()), "Nearest root not strictly separated from outer roots")

    # 4. Certified Interval Rouche Sheet-Separation Proof (Remark 6.4):
    #    Track the 3 non-colliding sheets along w(t) = t * w_0 (t in [0, 1]) inside three
    #    moving closed discs of radius 1/20 centered at exact decimal-rational paths c_1(t), c_2(t), c_3(t).
    #    Build P_int directly from Suite 1's live-parsed Lean N5_P_int dictionary (zero hardcoded copies!).
    #    Subdivide [0, 1] into 1,024 subintervals in native Arb and certify:
    #      (a) pairwise disjointness of the 3 closed discs on every interval,
    #      (b) 0 lies strictly outside all 3 discs at t = 0,
    #      (c) all 3,072 Rouche inequalities sum_{h != 1} |a_h| (1/20)^h < 0.9 |a_1| (1/20).
    max_dl = max(dl for dl, _ in assert_free_p_int)
    max_dw = max(dw for _, dw in assert_free_p_int)
    require(max_dl == 5 and max_dw == 2, f"Unexpected N5_P_int degrees: max_dl={max_dl}, max_dw={max_dw}")

    def p_int_shifted(c_ball: acb, w_ball: acb) -> acb_poly:
        w_pows = [acb(1), w_ball, w_ball * w_ball]
        coeffs_lam = []
        for dl in range(6):
            acc = acb(0)
            for dw in range(3):
                val_int = assert_free_p_int.get((dl, dw), 0)
                if val_int != 0:
                    acc = acc + acb(val_int) * w_pows[dw]
            coeffs_lam.append(acc)
        return acb_poly(coeffs_lam)(acb_poly([c_ball, acb(1)]))

    rad_disc = arb(1) / arb(20)
    rad_pows = [rad_disc ** h for h in range(6)]
    c_start = [
        acb(1),
        acb(arb(520) / arb(1000)),
        acb(arb(229) / arb(1000), arb(529) / arb(1000)),
    ]
    c_vel = [
        acb(arb(-141) / arb(1000), arb(166) / arb(1000)),
        acb(arb(-32) / arb(1000), arb(11) / arb(1000)),
        acb(arb(-45) / arb(1000), arb(7) / arb(1000)),
    ]
    for j in range(3):
        require(bool(abs(c_start[j]).lower() > rad_disc.upper()),
                f"Hydrodynamic root 0 not strictly outside Rouche disc {j+1} at t=0")

    n_sub = 1024
    rouche_cap = arb(9) / arb(10)
    max_rouche_ratio_hi = arb(0)
    min_disc_gap_lo = arb(10)
    rouche_checks = 0
    for k_sub in range(n_sub):
        t_left = arb(k_sub) / arb(n_sub)
        t_right = arb(k_sub + 1) / arb(n_sub)
        t_mid = arb(2 * k_sub + 1) / arb(2 * n_sub)
        t_half = arb(1) / arb(2 * n_sub)
        t_ball = arb(t_mid.mid(), t_mid.rad() + t_half.upper())
        require(bool(t_ball.lower() <= t_left.lower()) and bool(t_ball.upper() >= t_right.upper()),
                f"Interval ball failed to cover subinterval {k_sub}/{n_sub}")
        w_ball = acb(t_ball) * w0_ball
        cs = [c_start[j] + c_vel[j] * acb(t_ball) for j in range(3)]
        for i in range(3):
            for j in range(i + 1, 3):
                gap_lo = (abs(cs[i] - cs[j]) - arb(2) * rad_disc).lower()
                require(bool(gap_lo > arb(0)),
                        f"Rouche discs {i+1} and {j+1} not disjoint on subinterval {k_sub}/{n_sub}")
                if bool(gap_lo < min_disc_gap_lo):
                    min_disc_gap_lo = gap_lo
        for j in range(3):
            poly_s = p_int_shifted(cs[j], w_ball)
            a_coeffs = [poly_s[h] for h in range(6)]
            lhs = sum(abs(a_coeffs[h]) * rad_pows[h] for h in (0, 2, 3, 4, 5))
            rhs = abs(a_coeffs[1]) * rad_pows[1]
            require(bool(rhs.lower() > arb(0)), f"Non-positive linear term on disc {j+1}, subinterval {k_sub}")
            ratio_hi = (lhs / rhs).upper()
            require(bool(ratio_hi < rouche_cap),
                    f"Rouche inequality >= 0.9 on disc {j+1}, subinterval {k_sub}: {ratio_hi}")
            if bool(ratio_hi > max_rouche_ratio_hi):
                max_rouche_ratio_hi = ratio_hi
            rouche_checks += 1

    require(rouche_checks == 3 * n_sub, "Unexpected number of Rouche checks")
    r0_cubed_beta4 = (r0_ball ** 3) * beta4_arb

    return {
        "python_flint_version": getattr(flint, "__version__", "unknown"),
        "working_dps": 80,
        "root_tol": "1e-55",
        "discriminant_squarefree": True,
        "max_complex_re_rad": max_re_rad.str(4),
        "max_complex_im_rad": max_im_rad.str(4),
        "max_root_ball_rad": max_r_rad.str(4),
        "R_all_lo": R_all_lo.str(75),
        "RD_cert_lo": RD_cert_lo.str(75),
        "R_phys_exact_ball": r0_ball.str(75),
        "R_phys_cubed_beta4_ball": r0_cubed_beta4.str(25),
        "wall_hi": wall_hi.str(75),
        "margin": (RD_cert_lo - wall_hi).str(25),
        "rouche_sheet_separation": {
            "subintervals": n_sub,
            "discs_tracked": 3,
            "total_rouche_checks": rouche_checks,
            "disc_radius": "1/20",
            "max_ratio_hi": max_rouche_ratio_hi.str(12),
            "ratio_cap": "0.9",
            "min_disc_boundary_gap_lo": min_disc_gap_lo.str(12),
        },
        "roots": root_records,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Verify determinantal-hydrohedron-v9 bundle.")
    ap.add_argument("--with-arb", action="store_true", help="Also run Suite 6 (high-precision python-flint Arb + interval Rouche).")
    ap.add_argument("--json", action="store_true", help="Print structured JSON summary.")
    args = ap.parse_args(argv)

    r1 = suite_1_N5_witness_path1_exact()
    r2 = suite_2_voiculescu_free_R_and_hankel()
    r3 = suite_3_theorem_A1_coercive_witnesses()
    r4 = suite_4_theorem_A4_A5_and_sound_witness()
    r5 = suite_5_lean_and_metadata_hygiene()

    out: dict[str, Any] = {
        "status": "PASS",
        "suite_1_N5_path1_exact": {k: v for k, v in r1.items() if k not in ("prim_coeffs", "lean_p_int")},
        "suite_2_voiculescu_free_R": r2,
        "suite_3_theorem_A1_witnesses": r3,
        "suite_4_theorem_A4_A5_sound": r4,
        "suite_5_lean_hygiene": r5,
    }
    if args.with_arb:
        d = default_N5_data()
        out["suite_6_N5_path2_arb"] = suite_6_N5_witness_path2_arb(
            r1["prim_coeffs"], d["D_expected"], d["beta4_expected"], d["R_rat"], r1["lean_p_int"]
        )

    if args.json:
        print(json.dumps(out, indent=2))
    else:
        print("=============================================================================")
        print("VERIFICATION PASSED: determinantal-hydrohedron-v9")
        print("=============================================================================")
        print(f"  [Suite 1] N=5 Witness Method 1 (Pure-Z Schur-Cohn + Machin pi + Lean Parse): PASS")
        print(f"            D_* = {r1['D_star']}, rho_*^2 = {r1['rho_star_sq']}, R_rat = {r1['R_rat']}")
        print(f"            R_rat*D_* = {r1['RD_rat_float']:.8f} > 8/(3*pi_lo) = {r1['wall_hi_float']:.8f} (margin +{r1['margin_float']:.8f})")
        print(f"            8-step Schur-Cohn |a0/ad|: {r1['schur_cohn_ratios']}")
        print(f"  [Suite 2] Voiculescu Free R-Transform (Order 8 exact Q) & Hankel Certs: PASS")
        print(f"            {r2['atomic_witnesses']} atomic + {r2['continuum_witnesses']} continuum witnesses + {r2['non_rta_hankel_checks']} non-RTA Hankel checks")
        print(f"            Order-6 det H_2 = {r2['order6_det_H2']}, Order-8 slice = {r2['order8_slice']}, det H_3 = {r2['order8_det_H3']}")
        eg = r3["egervary_dilation_K8"]
        print(f"  [Suite 3] Thm. 4.1 (3D/4D), Cor. 4.3 (Drifting 3D), & Thm. 4.4 (Egervary Dilation): PASS")
        print(f"            3D lower: d={r3['witness_3D']['d']}, e={r3['witness_3D']['e']} < rev_min {r3['witness_3D']['rev_min']}")
        print(f"            4D upper: d={r3['witness_4D']['d']}, e={r3['witness_4D']['e']} > rev_max {r3['witness_4D']['rev_max']}")
        print(f"            Drifting Order-3: c_s={r3['drifting_order3_3D']['c_s']}, d={r3['drifting_order3_3D']['d']}, lam_3={r3['drifting_order3_3D']['lambda_3']} > rev_max {r3['drifting_order3_3D']['rev_max']}")
        print(f"            Egervary dilation (K={eg['K']}, M={eg['M_blocks']}): max jet diff complex={eg['max_jet_diff_complex_K8']:.2e}, real={eg['max_jet_diff_real_K8']:.2e} (order K+1 diff={eg['order_K9_diff_this_instance']:.2e})")
        c98 = r4["chebyshev_isolation_a098"]
        c90 = r4["chebyshev_eigenvector_a090"]
        sc5 = r4["N5_three_scales"]
        bw = r4["bdnk_causal_window_check"]
        print(f"  [Suite 4] Benchmarks & Sanity — Props. 5.1/5.2/6.7, Thms. 6.1/6.3, App. C: PASS")
        print(f"            Chebyshev a=0.98: ||V||={c98['norm_V']}, min h={c98['min_h']}, min disc gap(b=0.95)={c98['min_disc_gap_b095']}, min Re(g)={c98['min_Re_g_unit_circle']}, D_a={c98['D_a']}")
        print(f"            Chebyshev a=0.90 eigenvector check ({c90['modes']} modes, {c90['rows_checked']} rows): max residual={c90['max_residual']:.3e}")
        print(f"            B_rev(0.5) = {r4['sound_rev_cs05']} < 0.5*HSSW(0.5) ({r4['sound_hssw_cs05']}); BDNK(4,4) R*Gamma_s = {r4['bdnk_4_4_R_Gamma_s']} (window grid max {bw['grid_max_R_Gamma_s']} over {bw['causal_grid_points']} pts) vs B_rev(1/sqrt(3)) = {r4['sound_rev_conf']}")
        print(f"            App. C near-origin max_rho (down to |k|=1e-5, y=+-x^3): {r4['f_approx_near_origin_max_rho']}")
        print(f"            N=5 three scales: gamma={sc5['gamma']}, tau_*^-1={sc5['tau_star_inv']}, min Re sigma={sc5['min_Re_sigma_Hperp']} (osc {sc5['osc_pair']})")
        print(f"  [Suite 5] Lean v4.36.0 & THEOREM_MAP.json Source/Metadata Hygiene: PASS")
        print(f"            {r5['lean_theorems']} Lean declarations synced (#print + targets + map), 0 sorry, 0 native_decide, {r5['tex_arxiv_ids']} explicit TeX arXiv IDs (code prefixed IDs subset-checked)")
        if args.with_arb:
            r6 = out["suite_6_N5_path2_arb"]
            rs = r6["rouche_sheet_separation"]
            print(f"  [Suite 6] N=5 Witness Method 2 (python-flint {r6['python_flint_version']} Arb, zero float() casts): PASS")
            print(f"            discriminant square-free: {r6['discriminant_squarefree']}; max rad (Re/Im/r) = ({r6['max_complex_re_rad']}, {r6['max_complex_im_rad']}, {r6['max_root_ball_rad']}) < 1e-70")
            print(f"            R_all_lo = {r6['R_all_lo']}")
            print(f"            RD_cert_lo = {r6['RD_cert_lo']} > wall_hi = {r6['wall_hi']} (margin +{r6['margin']})")
            print(f"            Interval Rouche ({rs['total_rouche_checks']} checks): max ratio {rs['max_ratio_hi']} < {rs['ratio_cap']}, min disc gap {rs['min_disc_boundary_gap_lo']} > 0 => R_phys = |w_0|^{{1/2}} exact")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
