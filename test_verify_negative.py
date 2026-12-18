#!/usr/bin/env python3
"""Adversarial Fault-Injection Negative Test Suite for determinantal-hydrohedron-v9.

Runs 26 targeted mathematical, structural, Lean-sync, Suite 6 P_int sync, and
hygiene fault-injection tests confirming that these targeted fault models fail
closed with `VerificationError` (note: this is a targeted adversarial suite,
not exhaustive coverage of every parser or exception path). Contains ZERO bare
`assert` statements so every test remains active under `python3 -B -O`.

Usage:
    python3 -B -O test_verify_negative.py
"""

from __future__ import annotations

import copy
import json
import pathlib
import shutil
import sys
import tempfile
from fractions import Fraction

import verify
from verify import VerificationError

ROOT = pathlib.Path(__file__).resolve().parent


def expect_fail(name: str, fn, substr: str) -> None:
    try:
        fn()
    except VerificationError as exc:
        msg = str(exc)
        if substr.lower() not in msg.lower():
            raise RuntimeError(
                f"NEGATIVE TEST [{name}] raised VerificationError with unexpected message:\n"
                f"  expected substring: {substr!r}\n"
                f"  actual message:     {msg!r}"
            )
        print(f"  [PASS] {name}: caught -> {msg}")
        return
    raise RuntimeError(f"NEGATIVE TEST [{name}] DID NOT FAIL (expected VerificationError containing {substr!r})!")


def copy_bundle_for_hygiene_test(tmp: pathlib.Path) -> pathlib.Path:
    dst = tmp / "bundle"
    (dst / "lean" / "DeterminantalHydrohedron").mkdir(parents=True)
    (dst / "paper").mkdir(parents=True)
    shutil.copy2(ROOT / "lean" / "DeterminantalHydrohedron.lean", dst / "lean" / "DeterminantalHydrohedron.lean")
    shutil.copy2(ROOT / "lean" / "DeterminantalHydrohedron" / "AxiomAudit.lean", dst / "lean" / "DeterminantalHydrohedron" / "AxiomAudit.lean")
    shutil.copy2(ROOT / "lean" / "lean-toolchain", dst / "lean" / "lean-toolchain")
    shutil.copy2(ROOT / "THEOREM_MAP.json", dst / "THEOREM_MAP.json")
    shutil.copy2(ROOT / "paper" / "main.tex", dst / "paper" / "main.tex")
    shutil.copy2(ROOT / "verify.py", dst / "verify.py")
    return dst


def main() -> int:
    print("=============================================================================")
    print("ADVERSARIAL FAULT-INJECTION NEGATIVE SUITE (26 TARGETED TESTS)")
    print("=============================================================================")

    lean_src_orig = (ROOT / "lean" / "DeterminantalHydrohedron.lean").read_text(encoding="utf-8")
    lean_disc = verify.parse_lean_int_list(lean_src_orig, "N5_disc_coeffs")

    # 1. Over-optimistic Schur-Cohn radius (0.284882 > true root 0.284881229...)
    d1 = verify.default_N5_data()
    d1["R_rat"] = Fraction(284882, 1000000)
    expect_fail("01_schur_cohn_over_radius", lambda: verify.suite_1_N5_witness_path1_exact(d1), "Schur-Cohn failed")

    # 2. Zero constant term in Schur-Cohn input polynomial
    p2 = list(lean_disc)
    p2[0] = 0
    expect_fail("02_schur_cohn_zero_const", lambda: verify.schur_cohn_check_exact(p2, 284881, 1000000), "Degenerate polynomial")

    # 3. Tampered Lean N5_disc_coeffs (proves live parsing from DeterminantalHydrohedron.lean)
    with tempfile.TemporaryDirectory(prefix="det_hydro_neg3_") as td3:
        b3 = copy_bundle_for_hygiene_test(pathlib.Path(td3) / "t03")
        p3 = b3 / "lean" / "DeterminantalHydrohedron.lean"
        txt3 = p3.read_text(encoding="utf-8")
        old_c4 = str(lean_disc[4])
        new_c4 = str(lean_disc[4] + 1)
        if old_c4 not in txt3:
            raise RuntimeError("Could not locate c_4 in Lean source for test 03")
        p3.write_text(txt3.replace(old_c4, new_c4, 2), encoding="utf-8")
        expect_fail("03_lean_disc_coeffs_tamper", lambda: verify.suite_1_N5_witness_path1_exact(root=b3), "resultant mismatch")

    # 4. Non-contractive V_* (||V_*||_2 > 1)
    d4 = verify.default_N5_data()
    d4["B_f"][0][0] = Fraction(101, 100)
    expect_fail("04_non_contractive_V", lambda: verify.suite_1_N5_witness_path1_exact(d4), "Contraction")

    # 5. Zero coercivity (eps = 0)
    d5 = verify.default_N5_data()
    d5["eps"] = Fraction(0)
    expect_fail("05_zero_coercivity", lambda: verify.suite_1_N5_witness_path1_exact(d5), "strictly positive")

    # 6. Negative coercivity (eps = -1/625)
    d6 = verify.default_N5_data()
    d6["eps"] = Fraction(-1, 625)
    expect_fail("06_negative_coercivity", lambda: verify.suite_1_N5_witness_path1_exact(d6), "strictly positive")

    # 7. Corrupted witness matrix entry (v1[0] perturbed)
    d7 = verify.default_N5_data()
    d7["v1"][0] = Fraction(-7, 25)
    expect_fail("07_corrupted_matrix_entry", lambda: verify.suite_1_N5_witness_path1_exact(d7), "HO_int mismatch")

    # 8. Normal (symmetric) witness (zero skew part K_O = 0)
    d8 = verify.default_N5_data()
    d8["k_skew"] = (Fraction(0), Fraction(0), Fraction(0))
    d8["HO_int_expected"] = [[66, -183, 26], [-183, 531, -67], [26, -67, 14]]
    expect_fail("08_normal_matrix_rejected", lambda: verify.suite_1_N5_witness_path1_exact(d8), "expected genuinely nonnormal")

    # 9. Tampered diffusivity expectation D_*
    d9 = verify.default_N5_data()
    d9["D_expected"] = d9["D_expected"] + Fraction(1, 1000)
    expect_fail("09_tampered_D_star", lambda: verify.suite_1_N5_witness_path1_exact(d9), "D_* mismatch")

    # 10. Tampered exact rational Kato sectoriality rho_*^2
    d10 = verify.default_N5_data()
    d10["rho2_expected"] = d10["rho2_expected"] + Fraction(1)
    expect_fail("10_tampered_rho_star_sq", lambda: verify.suite_1_N5_witness_path1_exact(d10), "rho_*^2 mismatch")

    # 11. Below-reversible-wall radius R_rat (passes Schur-Cohn, fails separation > 8/(3pi))
    d11 = verify.default_N5_data()
    d11["R_rat"] = Fraction(279000, 1000000)
    expect_fail("11_below_reversible_wall", lambda: verify.suite_1_N5_witness_path1_exact(d11), "Strict separation failed")

    # 12. Voiculescu atomic weights not summing to 1
    expect_fail(
        "12_voiculescu_bad_weights",
        lambda: verify.verify_voiculescu_atomic_witness("bad", [Fraction(1, 3), Fraction(1, 3)], [Fraction(-1), Fraction(1)]),
        "sum to 1",
    )

    # 13. Voiculescu atom outside [-1, 1]
    expect_fail(
        "13_voiculescu_out_of_support",
        lambda: verify.verify_voiculescu_atomic_witness("bad", [Fraction(1, 2), Fraction(1, 2)], [Fraction(-1), Fraction(11, 10)]),
        "Invalid atom",
    )

    # 14. Perturbed matrix pencil failing Voiculescu free R-transform identity
    V_bad = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    H_bad = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(2)]]  # gamma=2 != 1
    expect_fail(
        "14_voiculescu_matrix_mismatch",
        lambda: verify.verify_voiculescu_atomic_witness(
            "bad_mat", [Fraction(1, 2), Fraction(1, 2)], [Fraction(-1), Fraction(1)], explicit_matrix=(V_bad, H_bad)
        ),
        "matrix pencil Feshbach jet mismatch",
    )

    # 15-18. Lean & Metadata Hygiene Fault Injections (in isolated temp dirs)
    with tempfile.TemporaryDirectory(prefix="det_hydro_neg_") as td:
        tmp = pathlib.Path(td)

        # 15. Injected `sorry` in Lean file
        b15 = copy_bundle_for_hygiene_test(tmp / "t15")
        p15 = b15 / "lean" / "DeterminantalHydrohedron.lean"
        p15.write_text(p15.read_text(encoding="utf-8") + "\ntheorem fake : True := by sorry\n", encoding="utf-8")
        expect_fail("15_lean_injected_sorry", lambda: verify.suite_5_lean_and_metadata_hygiene(b15), "sorry")

        # 16. Injected `native_decide` in Lean file
        b16 = copy_bundle_for_hygiene_test(tmp / "t16")
        p16 = b16 / "lean" / "DeterminantalHydrohedron.lean"
        p16.write_text(p16.read_text(encoding="utf-8") + "\ntheorem fake : 1 = 1 := by native_decide\n", encoding="utf-8")
        expect_fail("16_lean_injected_native_decide", lambda: verify.suite_5_lean_and_metadata_hygiene(b16), "native_decide")

        # 17. Tampered THEOREM_MAP.json (dropped one audited theorem)
        b17 = copy_bundle_for_hygiene_test(tmp / "t17")
        p17 = b17 / "THEOREM_MAP.json"
        tm17 = json.loads(p17.read_text(encoding="utf-8"))
        tm17["results"][2]["lean_declarations"].pop()
        p17.write_text(json.dumps(tm17, indent=2), encoding="utf-8")
        expect_fail("17_theorem_map_desync", lambda: verify.suite_5_lean_and_metadata_hygiene(b17), "out of sync")

        # 18. Uncited arXiv ID injected into Lean file missing from paper/main.tex
        b18 = copy_bundle_for_hygiene_test(tmp / "t18")
        p18 = b18 / "lean" / "DeterminantalHydrohedron.lean"
        fake_id = "2501" + "." + "99999"
        p18.write_text(f"-- Ref: arXiv:{fake_id}\n" + p18.read_text(encoding="utf-8"), encoding="utf-8")
        expect_fail("18_uncited_arxiv_id", lambda: verify.suite_5_lean_and_metadata_hygiene(b18), "missing from main.tex")

    # 19. Non-integer scaled H_O (verifying strict denominator==1 guard, no silent int() truncation)
    d19 = verify.default_N5_data()
    d19["k_skew"] = (Fraction(1, 1250), Fraction(-5, 25), Fraction(-18, 25))
    expect_fail("19_non_integral_scaled_HO", lambda: verify.suite_1_N5_witness_path1_exact(d19), "not exactly integral")

    # 20-21. Tampered Lean N5_P_int and N5_dP_int (proves live parsing from DeterminantalHydrohedron.lean)
    with tempfile.TemporaryDirectory(prefix="det_hydro_neg_poly_") as tdp:
        tmp_p = pathlib.Path(tdp)

        b20 = copy_bundle_for_hygiene_test(tmp_p / "t20")
        p20 = b20 / "lean" / "DeterminantalHydrohedron.lean"
        txt20 = p20.read_text(encoding="utf-8")
        p20.write_text(txt20.replace("(96562500 : K)", "(96562501 : K)", 1), encoding="utf-8")
        expect_fail("20_lean_P_int_desync", lambda: verify.suite_1_N5_witness_path1_exact(root=b20), "Lean N5_P_int")

        b21 = copy_bundle_for_hygiene_test(tmp_p / "t21")
        p21 = b21 / "lean" / "DeterminantalHydrohedron.lean"
        txt21 = p21.read_text(encoding="utf-8")
        p21.write_text(txt21.replace("(386250000 : K)", "(386250001 : K)", 1), encoding="utf-8")
        expect_fail("21_lean_dP_int_desync", lambda: verify.suite_1_N5_witness_path1_exact(root=b21), "Lean N5_dP_int")

    # 22. Mismatched weights/atoms length in Voiculescu atomic verifier
    expect_fail(
        "22_voiculescu_len_mismatch",
        lambda: verify.verify_voiculescu_atomic_witness("bad_len", [Fraction(1, 2), Fraction(1, 2)], [Fraction(-1)]),
        "equal length",
    )

    # 23. Empty weights/atoms list in RTA dispersion jet helper
    expect_fail(
        "23_voiculescu_empty_measure",
        lambda: verify.rta_dispersion_jet_from_atomic_measure([], []),
        "nonempty",
    )

    # 24-25. AxiomAudit.lean `targets` list tampering & arXiv prefix regression check
    with tempfile.TemporaryDirectory(prefix="det_hydro_neg_audit_") as tda:
        tmp_a = pathlib.Path(tda)

        b24 = copy_bundle_for_hygiene_test(tmp_a / "t24")
        p24 = b24 / "lean" / "DeterminantalHydrohedron" / "AxiomAudit.lean"
        txt24 = p24.read_text(encoding="utf-8")
        target_line = "    `DeterminantalHydrohedron.cert_N5_nonnormal_and_schur_invariants\n"
        if target_line not in txt24:
            raise RuntimeError("Could not locate target entry in AxiomAudit.lean for test 24")
        p24.write_text(txt24.replace(target_line, "", 1), encoding="utf-8")
        expect_fail("24_audit_targets_desync", lambda: verify.suite_5_lean_and_metadata_hygiene(b24), "targets` list out of sync")

        # 25. Ordinary 4-digit decimals (e.g. 9999.8888, absent from main.tex) are ignored, while uncited arxiv.org/abs/ URLs fail closed
        b25 = copy_bundle_for_hygiene_test(tmp_a / "t25")
        (b25 / "README.md").write_text("Numeric ratio 9999.8888 only.\n", encoding="utf-8")
        res25_ok = verify.suite_5_lean_and_metadata_hygiene(b25)
        if res25_ok["tex_arxiv_ids"] < 15:
            raise RuntimeError(f"Expected >= 15 prefixed arXiv IDs in main.tex, got {res25_ok['tex_arxiv_ids']}")
        fake_url_id = "2501" + "." + "88888"
        (b25 / "README.md").write_text(f"Numeric ratio 9999.8888 and https://arxiv.org/abs/{fake_url_id}\n", encoding="utf-8")
        expect_fail("25_uncited_arxiv_url_in_readme", lambda: verify.suite_5_lean_and_metadata_hygiene(b25), "missing from main.tex")

    # 26. Mutated P_int coefficient passed to Suite 6 (exact c2 constant term 36310078 -> 36310079 mutation)
    #     must fail closed against live-parsed Lean N5_P_int even before invoking Arb!
    d26 = verify.default_N5_data()
    p_int_bad = dict(verify.parse_lean_bivariate_poly(lean_src_orig, "N5_P_int"))
    if p_int_bad.get((2, 0)) != 36310078:
        raise RuntimeError(f"Unexpected N5_P_int (2,0) coeff: {p_int_bad.get((2, 0))}")
    p_int_bad[(2, 0)] = 36310079
    expect_fail(
        "26_suite6_p_int_desync",
        lambda: verify.suite_6_N5_witness_path2_arb(
            lean_disc, d26["D_expected"], d26["beta4_expected"], d26["R_rat"], p_int_bad
        ),
        "Suite 6 P_int mismatch vs Lean N5_P_int",
    )

    print("=============================================================================")
    print("ALL 26/26 TARGETED ADVERSARIAL NEGATIVE TESTS PASSED (EVERY FAULT FAILED CLOSED)")
    print("=============================================================================")
    return 0


if __name__ == "__main__":
    sys.exit(main())
