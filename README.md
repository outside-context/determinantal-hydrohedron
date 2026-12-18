# Realizable Hydrodynamic Dispersion Relations

**Paper:** [paper/main.pdf](paper/main.pdf) · **Verifiers:** Pure-stdlib Python 3 + 80-digit Arb + Zero-Dep Lean `v4.36.0` (finite arithmetic certificates, `0 sorry`) · **License:** [MIT](LICENSE)

What constraints does realization by a covariantly stable causal relaxation operator $`\omega(k) \in \sigma(kV - iH)`$ impose on hydrodynamic dispersion relations?

Under self-adjoint relaxation ($`H = H^\dagger \succeq P_\perp`$), every reversible dispersion germ collapses onto an effective RTA velocity law via Voiculescu's free $`R`$-transform—specializing Dinh–Le–Vuong (`arXiv:2610.31851`, Lemma 3.2) in finite dimensions and extending it to unbounded self-adjoint operators on Hilbert space (Theorem 3.1).

Dropping reversibility enlarges fixed-coercivity envelopes while remaining normal-attained at every finite order via Egerváry dilation (Theorems 4.1, 4.4), and a certified $`5\times 5`$ oscillatory-mode pencil breaches the sharp reversible fixed-radius wall $`\frac{8}{3\pi}`$ by $`+2.0\%`$ (Theorem 6.3, Remark 6.4).

![Necessary outer envelopes in the diffusion plane and certified 5x5 nonreversible separation witness](assets/overview.png)

## Main Results

| Result | Regime | Core Statement |
| --- | --- | --- |
| **Prop. 2.3 & Rem. 2.5** | Fixed coercivity ($`\gamma > 0`$) | Order-$`K`$ Gram LMI feasibility equals finite-dimensional realizability ($`\dim \le K + 1`$); real jets need only real matrices. |
| **Thm. 3.1 & Cor. 3.3** | Reversible ($`H = P_\perp + \Delta`$) | Specializes Dinh–Le–Vuong (`arXiv:2610.31851`, Lemma 3.2; lineage `arXiv:2310.03227`, `arXiv:2611.23122`, `arXiv:2612.04952`) to $`S=I-H, T=V`$ and extends to unbounded $`H`$: $`\lambda(z) = z R_\mu(-z)`$ (all-order lift of Gavassino `arXiv:2607.10148` Thm. 3). |
| **Thms. 4.1, 4.4 & Cor. 4.3** | Nonreversible ($`\gamma = 1`$) | Cayley contraction gives sharp Order-4 diffusion and Order-3 drifting envelopes; Egerváry finite unitary dilation proves all-order normal attainment $`\mathcal{R}_K^{\mathrm{normal}}(\gamma=1) = \mathcal{R}_K(\gamma=1)`$ for all $`K \ge 1`$. |
| **Props. 5.1, 5.2 & Cor. 5.3** | Reversible fixed-$`R_{\mathrm{phys}}`$ | Dissipative transfer of Pajer–Salehian (`arXiv:2611.38176`) ceilings ($`RD \le \frac{8}{3\pi}`$) via Kato's numerical range, plus the $`H \succeq 0`$ Rogosinski wedge and $`R^2 D \le M`$ for bounded $`0 \le H \le M I`$. |
| **Thms. 6.1, 6.3, Rem. 6.4 & Cor. 6.6** | Nonreversible fixed-$`R_{\mathrm{phys}}`$ | Finite Kato sectoriality bounds $`R\operatorname{Re}D < \frac{16}{3\pi}`$; an explicit $`5\times 5`$ pencil ($`\gamma = \frac{1}{625}`$) certifies $`R_{\mathrm{phys}} D_* \ge 0.86571757\ldots > \frac{8}{3\pi}`$, exact $`R_{\mathrm{phys}} = \lvert w_0\rvert^{1/2}`$, and open supremum in $`[0.865718, 16/(3\pi)]`$. |
| **Prop. 6.7** | Conformal BDNK sound | Analytical proof from Serantes (`arXiv:2612.02945`) Eq. (7.51) across the full causal window: $`R_{\mathrm{phys}}\Gamma_s \le \frac{\sqrt{3}}{6} \approx 0.25\,B_{\mathrm{rev}}(1/\sqrt{3})`$, uniquely attained at $`(4, 4)`$. |

## Quick Start

```bash
# 1. Verify archive integrity
sha256sum -c SHA256SUMS.txt

# 2. Run pure-stdlib Python 3 (>= 3.9) verifier and 26 adversarial negative tests
python3 -B -O verify.py
python3 -B -O test_verify_negative.py

# 3. Optional: Method 2 native Arb root-exclusion + 3,072 interval Rouche checks
#    (requires: pip install python-flint==0.9.0)
python3 -B -O verify.py --with-arb

# 4. Optional: Clean isolated Lean v4.36.0 build and compile-time axiom gate
(cd lean && lake build)

# 5. Optional: Regenerate vector PDF figures (requires numpy, scipy, matplotlib)
python3 -B paper/generate_figs.py
```

<details>
<summary><strong>Repository Layout</strong> (click to expand)</summary>

```text
.
├── paper/
│   ├── main.tex                       # Manuscript source
│   ├── main.pdf                       # Deterministic compiled manuscript PDF
│   ├── generate_figs.py               # Optional vector figure generator (numpy, scipy, matplotlib)
│   └── figures/                       # fig1_transport_hierarchy.pdf, fig2_sound_separation.pdf, fig3_sectorial_and_N4.pdf
├── assets/
│   └── overview.png                   # 150 DPI preview of Figure 1
├── lean/
│   ├── lean-toolchain                 # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                  # Standalone Lean 4 package (zero external imports)
│   ├── DeterminantalHydrohedron.lean  # Finite polynomial/matrix & Schur-Cohn certificates
│   └── DeterminantalHydrohedron/
│       └── AxiomAudit.lean            # Compile-time Lean.collectAxioms gate
├── verify.py                          # Pure-stdlib Python 3 verifier + optional --with-arb
├── test_verify_negative.py            # 26 targeted fault-injection negative tests
├── THEOREM_MAP.json                   # Per-theorem map (Lean / Python / classical proofs)
├── BUILD_RECEIPT.log                  # Clean isolated Lean v4.36.0 build log
├── verify_arb_receipt.json            # Archived 80-digit native Arb + interval Rouche receipt
├── LICENSE                            # MIT License
├── MANIFEST.json                      # Relative-path manifest with byte sizes and SHA-256 digests
└── SHA256SUMS.txt                     # Archive-wide SHA-256 checksums
```

</details>

## Verification Boundary & Chain of Trust

Lean `v4.36.0` checks only the finite-arithmetic certificate layer: polynomial identities, matrix coercivity/sectoriality, and the 8-step integer Schur–Cohn exclusion (`0 sorry`, `0 native_decide`, standard axioms only).

`verify.py` live-parses `N5_P_int`, `N5_dP_int`, and `N5_disc_coeffs` directly from `lean/DeterminantalHydrohedron.lean` in Suite 1 (plus exact $`e_0`$-resolvent cofactor resultant noncancellation) and passes that live-parsed `N5_P_int` dictionary directly into Suite 6 (`--with-arb`: 80-digit Arb root enclosures $`< 10^{-70}`$, exact square-freeness, and 3,072 interval Rouché checks certifying $`R_{\mathrm{phys}} = \lvert w_0\rvert^{1/2}`$ exact).

All operator-theoretic and complex-analytic proofs—block reduction, Gram factorization, Dinh–Le–Vuong reduction and unbounded Krylov collapse, Cayley contraction, Egerváry finite unitary dilation, Kato spectral theory, Chebyshev-$`U_n`$ realization, the conformal BDNK maximum, and the Schur–Cohn/Monodromy bridge—are proved conventionally in `paper/main.pdf`. See [THEOREM_MAP.json](THEOREM_MAP.json) and Appendix D of `paper/main.pdf` for the complete trust boundary.

## Citation

```bibtex
@misc{WhetstoneMath2026RealizableHydro,
  author       = {{Whetstone Math}},
  title        = {Realizable Hydrodynamic Dispersion Relations: Reversible-to-RTA Collapse, Nonreversible Coercive Envelopes, and a Certified Nonreversible Separation Witness},
  year         = {2026},
  month        = dec,
  note         = {Companion archive determinantal-hydrohedron-v9}
}
```

## Authorship, AI Assistance & License

Analytical derivations, manuscript drafting, the zero-dependency Lean 4 package (`DeterminantalHydrohedron`), and the Python 3 verification suite (`verify.py`) were produced primarily via AI-assisted mathematical research workflows under human direction and oversight (`whetstone@outside-context.dev`).

Independent line-by-line human verification of every analytic step has not been performed; all mathematical claims rest solely on the explicit proofs in `paper/main.pdf` and the independently reproducible Lean 4 and exact-rational certificates in this archive. Released under the [MIT License](LICENSE).
