import Lean
import DeterminantalHydrohedron

/-!
# DeterminantalHydrohedron.AxiomAudit — Build-Time Transitive Axiom Gate

Verifies at compile time via `#print axioms` and `Lean.collectAxioms` that every one
of the 36 audited theorems in `DeterminantalHydrohedron` and every non-internal declaration
in the `DeterminantalHydrohedron` namespace depends strictly on standard Lean 4
foundational axioms `[propext, Classical.choice, Quot.sound]` — with **0 `sorryAx`**,
**0 `Lean.ofReduceBool`** (no `native_decide`), and **0 custom `axiom`s**.
-/

#print axioms DeterminantalHydrohedron.finSum_ext
#print axioms DeterminantalHydrohedron.sq_nonneg
#print axioms DeterminantalHydrohedron.rpsd_of_cpsd
#print axioms DeterminantalHydrohedron.theorem_A0_real_complex_reduction
#print axioms DeterminantalHydrohedron.theorem_A0_reversibility_preserved
#print axioms DeterminantalHydrohedron.theorem_A1_cayley_scalar_bound
#print axioms DeterminantalHydrohedron.theorem_A1_upper
#print axioms DeterminantalHydrohedron.theorem_A1_lower
#print axioms DeterminantalHydrohedron.theorem_A1_witness_3D_lower
#print axioms DeterminantalHydrohedron.theorem_A1_witness_4D_upper
#print axioms DeterminantalHydrohedron.theorem_A1_strict_separation_rational
#print axioms DeterminantalHydrohedron.phiDiff_inv_left
#print axioms DeterminantalHydrohedron.phiDiff_inv_right
#print axioms DeterminantalHydrohedron.theorem_A3_order4_iff
#print axioms DeterminantalHydrohedron.theorem_A3_order6_upper_iff
#print axioms DeterminantalHydrohedron.theorem_A3_order6_lower_iff
#print axioms DeterminantalHydrohedron.theorem_A3_order6_width_factorization
#print axioms DeterminantalHydrohedron.theorem_A3_sound_order3_bounds
#print axioms DeterminantalHydrohedron.cert_order6_rev_infeasible
#print axioms DeterminantalHydrohedron.theorem_A3_order8_iff
#print axioms DeterminantalHydrohedron.cert_order8_rev_infeasible
#print axioms DeterminantalHydrohedron.theorem_A4_numrange_bounds
#print axioms DeterminantalHydrohedron.theorem_A4_trig_wedge
#print axioms DeterminantalHydrohedron.theorem_A5_kato_sectorial_bounds
#print axioms DeterminantalHydrohedron.theorem_A5_companion_bound
#print axioms DeterminantalHydrohedron.cert_N5_strict_separation_coercivity
#print axioms DeterminantalHydrohedron.cert_N5_strict_separation_arithmetic
#print axioms DeterminantalHydrohedron.cert_N5_charpoly_det5
#print axioms DeterminantalHydrohedron.cert_N5_bezout_discriminant
#print axioms DeterminantalHydrohedron.cert_N5_double_root_implies_disc_zero
#print axioms DeterminantalHydrohedron.cert_N5_disc_coeffs_match
#print axioms DeterminantalHydrohedron.cert_N5_schur_cohn_284881
#print axioms DeterminantalHydrohedron.cert_N5_parity_involution
#print axioms DeterminantalHydrohedron.cert_N5_kato_sectorial_rho_sq
#print axioms DeterminantalHydrohedron.cert_N5_beta4_exact
#print axioms DeterminantalHydrohedron.cert_N5_nonnormal_and_schur_invariants

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Name := [
    `DeterminantalHydrohedron.finSum_ext,
    `DeterminantalHydrohedron.sq_nonneg,
    `DeterminantalHydrohedron.rpsd_of_cpsd,
    `DeterminantalHydrohedron.theorem_A0_real_complex_reduction,
    `DeterminantalHydrohedron.theorem_A0_reversibility_preserved,
    `DeterminantalHydrohedron.theorem_A1_cayley_scalar_bound,
    `DeterminantalHydrohedron.theorem_A1_upper,
    `DeterminantalHydrohedron.theorem_A1_lower,
    `DeterminantalHydrohedron.theorem_A1_witness_3D_lower,
    `DeterminantalHydrohedron.theorem_A1_witness_4D_upper,
    `DeterminantalHydrohedron.theorem_A1_strict_separation_rational,
    `DeterminantalHydrohedron.phiDiff_inv_left,
    `DeterminantalHydrohedron.phiDiff_inv_right,
    `DeterminantalHydrohedron.theorem_A3_order4_iff,
    `DeterminantalHydrohedron.theorem_A3_order6_upper_iff,
    `DeterminantalHydrohedron.theorem_A3_order6_lower_iff,
    `DeterminantalHydrohedron.theorem_A3_order6_width_factorization,
    `DeterminantalHydrohedron.theorem_A3_sound_order3_bounds,
    `DeterminantalHydrohedron.cert_order6_rev_infeasible,
    `DeterminantalHydrohedron.theorem_A3_order8_iff,
    `DeterminantalHydrohedron.cert_order8_rev_infeasible,
    `DeterminantalHydrohedron.theorem_A4_numrange_bounds,
    `DeterminantalHydrohedron.theorem_A4_trig_wedge,
    `DeterminantalHydrohedron.theorem_A5_kato_sectorial_bounds,
    `DeterminantalHydrohedron.theorem_A5_companion_bound,
    `DeterminantalHydrohedron.cert_N5_strict_separation_coercivity,
    `DeterminantalHydrohedron.cert_N5_strict_separation_arithmetic,
    `DeterminantalHydrohedron.cert_N5_charpoly_det5,
    `DeterminantalHydrohedron.cert_N5_bezout_discriminant,
    `DeterminantalHydrohedron.cert_N5_double_root_implies_disc_zero,
    `DeterminantalHydrohedron.cert_N5_disc_coeffs_match,
    `DeterminantalHydrohedron.cert_N5_schur_cohn_284881,
    `DeterminantalHydrohedron.cert_N5_parity_involution,
    `DeterminantalHydrohedron.cert_N5_kato_sectorial_rho_sq,
    `DeterminantalHydrohedron.cert_N5_beta4_exact,
    `DeterminantalHydrohedron.cert_N5_nonnormal_and_schur_invariants
  ]
  let quotOnlyTargets : List Name := [
    `DeterminantalHydrohedron.finSum_ext
  ]
  for n in targets do
    let axs := (← Lean.collectAxioms n).toList
    for ax in axs do
      if !(allowed.contains ax) then
        throwError s!"FORBIDDEN AXIOM {ax} in audited theorem {n}!"
  for n in quotOnlyTargets do
    let axs := (← Lean.collectAxioms n).toList
    if !(axs.all (· == `Quot.sound)) then
      throwError s!"EXPECTED ONLY [Quot.sound] in {n}, found {axs}!"
  let mut count := 0
  for (n, _) in env.constants.map₁.toList do
    if n.getRoot == `DeterminantalHydrohedron && !n.isInternal then
      count := count + 1
      let axs := (← Lean.collectAxioms n).toList
      for ax in axs do
        if !(allowed.contains ax) then
          throwError s!"FORBIDDEN AXIOM {ax} in DeterminantalHydrohedron declaration {n}!"
  if targets.eraseDups.length != 36 then
    throwError s!"EXPECTED 36 distinct audited targets, found {targets.eraseDups.length}!"
  if count != 203 then
    throwError s!"EXPECTED 203 DeterminantalHydrohedron declarations, found {count}!"
  IO.println s!"[AXIOM GATE PASSED] All {targets.length} designated theorems + ALL {count} DeterminantalHydrohedron.* declarations verified: 0 sorry, 0 native_decide, strictly [propext, Classical.choice, Quot.sound]."
