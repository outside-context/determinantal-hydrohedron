/-
  DeterminantalHydrohedron.lean
  Zero-dependency, zero-`sorry`, zero-`native_decide`, standard-axiom Lean 4 (v4.36.0)
  formalization of the finite algebraic and exact-arithmetic core of
  "Realizable Hydrodynamic Dispersion Relations: Reversible-to-RTA Collapse,
  Nonreversible Coercive Envelopes, and a Certified Nonreversible Separation Witness".

  Toolchain: leanprover/lean4:v4.36.0 (pure Init, zero external imports)

  Contents (10 principal polynomial/matrix certificates + 26 supporting identities/helpers):
    Section 0. Elementary Finite Sums & Ordered-Ring Helpers (2 declarations)
    Section 1. Theorem 2.5 — Real–Complex Gram LMI Reduction (3 declarations)
    Section 2. Theorem 4.1 — Scalar Core of Order-4 Piecewise-Cubic Optimization
               + Explicit 3D & 4D Parametric & Rational Normal Witness Identities (6 declarations)
    Section 3. Theorem 3.1 & Corollary 3.3 (Algebraic Core) — Low-Order Moment-Polynomial
               Inversion (through Order 6), Exact Order-4/6/8 Diffusion & Order-3 Drifting-Diffusive
               Determinant Rewrites, & Exact Rational Hankel Infeasibility Certificates (10 declarations)
    Section 4. Theorem 5.1 (Algebraic Core) — Reversible Numerical Range Bounds
               & Linear Cusp Wedge Trigonometric Inequality (2 declarations)
    Section 5. Theorem 6.1 & Theorem 6.3 (Algebraic Certificates for the 5×5 Nonreversible Witness) —
               Kato-Sectorial Bounds (Main + Companion Bound Removing the φ = 0 Jump),
               Explicit 5×5 Matrix Parity/Contraction/SOS Coercivity (linked directly to
               `N5_V_matK` and `N5_H625_matK`), Exact Kato Sectoriality ρ_*² = 938875/92,
               Exact Diffusivity D_* & Quartic β_{4*}, Generic Laplace 5×5 Determinant &
               Formal Taylor-Derivative Lock for ∂_λ P_int, Bézout Eliminant Identity,
               8-Step Pure-Kernel Integer Schur–Cohn Disk Exclusion, & Exact Separation
               Arithmetic (13 declarations)
-/

namespace DeterminantalHydrohedron

open Lean.Grind

/-! ## Section 0: Finite Sums & Elementary Ordered-Ring Lemmas -/

section Helpers
variable {K : Type} [CommRing K]

def finSum {n : Nat} (f : Fin n → K) : K :=
  match n with
  | 0 => 0
  | m + 1 => finSum (fun i : Fin m => f i.castSucc) + f (Fin.last m)

theorem finSum_ext {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) : finSum f = finSum g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem sq_nonneg [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (a : K) : 0 ≤ a * a := by
  cases Std.IsLinearOrder.le_total 0 a with
  | inl h => exact OrderedRing.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by grind
    have hsq : 0 ≤ (-a) * (-a) := OrderedRing.mul_nonneg hn hn
    have heq : (-a) * (-a) = a * a := by grind
    rw [heq] at hsq
    exact hsq

end Helpers

/-! ## Section 1: Theorem 2.5 — Real–Complex Gram LMI Reduction -/

section TheoremA0
variable {K : Type} [CommRing K]

abbrev RMat (n : Nat) (K : Type) := Fin n → Fin n → K

structure CMat (n : Nat) (K : Type) where
  re : RMat n K
  im : RMat n K

def rMatAdd {n : Nat} (A B : RMat n K) : RMat n K := fun i j => A i j + B i j
def rMatSub {n : Nat} (A B : RMat n K) : RMat n K := fun i j => A i j - B i j
def rMatScale {n : Nat} (c : K) (A : RMat n K) : RMat n K := fun i j => c * A i j
def rMatTrans {n : Nat} (A : RMat n K) : RMat n K := fun i j => A j i
def rMatMul {n : Nat} (A B : RMat n K) : RMat n K :=
  fun i j => finSum (fun k => A i k * B k j)

def cMatAdd {n : Nat} (A B : CMat n K) : CMat n K :=
  ⟨rMatAdd A.re B.re, rMatAdd A.im B.im⟩
def cMatSub {n : Nat} (A B : CMat n K) : CMat n K :=
  ⟨rMatSub A.re B.re, rMatSub A.im B.im⟩
def cMatScaleR {n : Nat} (c : K) (A : CMat n K) : CMat n K :=
  ⟨rMatScale c A.re, rMatScale c A.im⟩
def cMatDag {n : Nat} (A : CMat n K) : CMat n K :=
  ⟨rMatTrans A.re, fun i j => -A.im j i⟩
def cMatMulR {n : Nat} (A : CMat n K) (R : RMat n K) : CMat n K :=
  ⟨rMatMul A.re R, rMatMul A.im R⟩
def rEmbed {n : Nat} (R : RMat n K) : CMat n K :=
  ⟨R, fun _ _ => 0⟩

def IsSym {n : Nat} (A : RMat n K) : Prop := ∀ i j, A i j = A j i
def IsHerm {n : Nat} (A : CMat n K) : Prop :=
  (∀ i j, A.re i j = A.re j i) ∧ (∀ i j, A.im i j = -A.im j i)

def rQuad {n : Nat} (A : RMat n K) (x : Fin n → K) : K :=
  finSum (fun i => finSum (fun j => x i * (A i j * x j)))

def cQuadRe {n : Nat} (A : CMat n K) (x y : Fin n → K) : K :=
  finSum (fun i => finSum (fun j =>
    (x i * (A.re i j * x j) + y i * (A.re i j * y j))
    + (y i * (A.im i j * x j) - x i * (A.im i j * y j))))

def IsRPSD [LE K] {n : Nat} (A : RMat n K) : Prop := ∀ x : Fin n → K, 0 ≤ rQuad A x
def IsCPSD [LE K] {n : Nat} (A : CMat n K) : Prop := ∀ x y : Fin n → K, 0 ≤ cQuadRe A x y

/-- Restricting any Hermitian PSD quadratic form to real vectors (`y = 0`)
    yields real PSD of its real part `A.re`. -/
theorem rpsd_of_cpsd [LE K] {n : Nat} (A : CMat n K) (h : IsCPSD A) : IsRPSD A.re := by
  intro x
  have hx := h x (fun _ => 0)
  have heq : cQuadRe A x (fun _ => 0) = rQuad A.re x := by
    unfold cQuadRe rQuad
    apply finSum_ext; intro i
    apply finSum_ext; intro j
    grind
  rw [← heq]
  exact hx

/-- Complex Hermitian feasible solution `(G, X)` to the coercive Gram LMI
    for real dispersion jet matrix `Λ`, shift `L`, rank-1 projector `E0 = e₀ e₀ᵀ`,
    and doubled coercivity constant `γ2 = 2γ`. -/
structure ComplexGramFeas [LE K] (n : Nat) (Λ L E0 : RMat n K) (γ2 : K) where
  G : CMat n K
  X : CMat n K
  hG_herm : IsHerm G
  hX_herm : IsHerm X
  hG_psd : IsCPSD G
  hGpX_psd : IsCPSD (cMatAdd G X)
  hGmX_psd : IsCPSD (cMatSub G X)
  hG0_re : ∀ (j : Fin n) (h0 : 0 < n), G.re ⟨0, h0⟩ j = E0 ⟨0, h0⟩ j
  hG0_im : ∀ (j : Fin n) (h0 : 0 < n), G.im ⟨0, h0⟩ j = 0
  hCoerc : IsCPSD (cMatSub
    (cMatAdd (cMatSub (cMatMulR G Λ) (cMatMulR X L))
             (cMatDag (cMatSub (cMatMulR G Λ) (cMatMulR X L))))
    (cMatScaleR γ2 (cMatSub G (rEmbed E0))))

/-- Real symmetric feasible solution `(G, X)` to the coercive Gram LMI. -/
structure RealGramFeas [LE K] (n : Nat) (Λ L E0 : RMat n K) (γ2 : K) where
  G : RMat n K
  X : RMat n K
  hG_sym : IsSym G
  hX_sym : IsSym X
  hG_psd : IsRPSD G
  hGpX_psd : IsRPSD (rMatAdd G X)
  hGmX_psd : IsRPSD (rMatSub G X)
  hG0 : ∀ (j : Fin n) (h0 : 0 < n), G ⟨0, h0⟩ j = E0 ⟨0, h0⟩ j
  hCoerc : IsRPSD (rMatSub
    (rMatAdd (rMatSub (rMatMul G Λ) (rMatMul X L))
             (rMatTrans (rMatSub (rMatMul G Λ) (rMatMul X L))))
    (rMatScale γ2 (rMatSub G E0)))

/-- Constructive projection of a complex Gram LMI solution `(G, X)` to `(G.re, X.re)`. -/
def projectComplexToReal [LE K] {n : Nat} {Λ L E0 : RMat n K} {γ2 : K}
    (sol : ComplexGramFeas n Λ L E0 γ2) :
    RealGramFeas n Λ L E0 γ2 :=
  { G := sol.G.re
    X := sol.X.re
    hG_sym := sol.hG_herm.1
    hX_sym := sol.hX_herm.1
    hG_psd := rpsd_of_cpsd sol.G sol.hG_psd
    hGpX_psd := rpsd_of_cpsd (cMatAdd sol.G sol.X) sol.hGpX_psd
    hGmX_psd := rpsd_of_cpsd (cMatSub sol.G sol.X) sol.hGmX_psd
    hG0 := sol.hG0_re
    hCoerc := rpsd_of_cpsd _ sol.hCoerc }

/-- **Theorem 2.5 (Real–Complex Gram LMI Reduction):**
    Existence of a complex Hermitian Gram LMI solution for a real jet `Λ` implies
    existence of a real symmetric solution for the exact same jet `Λ`. -/
theorem theorem_A0_real_complex_reduction [LE K] {n : Nat} {Λ L E0 : RMat n K} {γ2 : K} :
    Nonempty (ComplexGramFeas n Λ L E0 γ2) → Nonempty (RealGramFeas n Λ L E0 γ2) :=
  fun ⟨sol⟩ => ⟨projectComplexToReal sol⟩

/-- Reversibility (`M = M†`) is likewise preserved by projecting to the real part. -/
theorem theorem_A0_reversibility_preserved {n : Nat} {Λ L : RMat n K}
    (G X : CMat n K)
    (hRev : let M := cMatSub (cMatMulR G Λ) (cMatMulR X L); M.re = (cMatDag M).re) :
    let Mr := rMatSub (rMatMul G.re Λ) (rMatMul X.re L)
    Mr = rMatTrans Mr := hRev

end TheoremA0

/-! ## Section 2: Theorem 4.1 — General Coercive (Nonreversible) Order-4 Piecewise-Cubic Theorem & Witnesses -/

section TheoremA1
variable {K : Type} [CommRing K]

/-- **Cayley-Disk Scalar Sandwich Lemma (Step 3 of Theorem 4.1):**
    Given the scalar consequence of the Hilbert-space Cayley contraction `‖2 H_⊥⁻¹ - I‖ ≤ 1`,
    namely `2*q = (s2 - r2) - c_term` and `|c_term| ≤ r2 + s2`, yields `-2*r2 ≤ 2*q ≤ 2*s2`. -/
theorem theorem_A1_cayley_scalar_bound
    [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {r2 s2 q c_term : K}
    (h_q : 2 * q = (s2 - r2) - c_term)
    (h_c_hi : c_term ≤ r2 + s2)
    (h_c_lo : -(r2 + s2) ≤ c_term) :
    2 * (-r2) ≤ 2 * q ∧ 2 * q ≤ 2 * s2 := by
  constructor <;> grind

/-- **Theorem 4.1 (Scalar Optimization Core — Upper Piecewise-Cubic Bound):**
    Given the scalar inequalities supplied by Steps 1–3 of Theorem 4.1 (`d ∈ [0, 1]`,
    `A ≥ d²`, `B ≥ 0`, `A + B ≤ d`, and `e ≤ d*(A - B) + B`):
    - if `d ≥ 1/2` (`1 ≤ 2*d`), then `e ≤ d²`;
    - if `d ≤ 1/2` (`2*d ≤ 1`), then `e ≤ d*(1 - 2*d + 2*d²)`. -/
theorem theorem_A1_upper
    [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {d A B e : K}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hA : d * d ≤ A) (hB : 0 ≤ B) (hAB : A + B ≤ d)
    (he : e ≤ d * (A - B) + B) :
    (1 ≤ 2 * d → e ≤ d * d) ∧
    (2 * d ≤ 1 → e ≤ d * (1 - 2 * d + 2 * (d * d))) := by
  constructor
  · intro hge
    have h1 : (1 - d) * B ≤ d * B := OrderedRing.mul_le_mul_of_nonneg_right (by grind) hB
    have h2 : d * (A + B) ≤ d * d := OrderedRing.mul_le_mul_of_nonneg_left hAB hd0
    grind
  · intro hle
    have h1 : (1 - d) * B ≤ (1 - d) * (d - A) :=
      OrderedRing.mul_le_mul_of_nonneg_left (by grind) (by grind)
    have h2 : (1 - 2 * d) * (d * d) ≤ (1 - 2 * d) * A :=
      OrderedRing.mul_le_mul_of_nonneg_left hA (by grind)
    grind

/-- **Theorem 4.1 (Scalar Optimization Core — Lower Piecewise-Cubic Bound):**
    Given the scalar inequalities supplied by Steps 1–3 of Theorem 4.1 (`d ∈ [0, 1]`,
    `A ≥ d²`, `B ≥ 0`, `A + B ≤ d`, and `d*(A - B) - (A - d²) ≤ e`):
    - if `d ≤ 1/2` (`2*d ≤ 1`), then `2*d² - d ≤ e`;
    - if `d ≥ 1/2` (`1 ≤ 2*d`), then `d²*(2*d - 1) ≤ e`. -/
theorem theorem_A1_lower
    [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {d A B e : K}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hA : d * d ≤ A) (hB : 0 ≤ B) (hAB : A + B ≤ d)
    (he : d * (A - B) - (A - d * d) ≤ e) :
    (2 * d ≤ 1 → 2 * (d * d) - d ≤ e) ∧
    (1 ≤ 2 * d → (d * d) * (2 * d - 1) ≤ e) := by
  constructor
  · intro hle
    have h1 : d * B ≤ (1 - d) * B := OrderedRing.mul_le_mul_of_nonneg_right (by grind) hB
    have h2 : (1 - d) * (A + B) ≤ (1 - d) * d :=
      OrderedRing.mul_le_mul_of_nonneg_left hAB (by grind)
    grind
  · intro hge
    have h1 : d * B ≤ d * (d - A) := OrderedRing.mul_le_mul_of_nonneg_left (by grind) hd0
    have h2 : (2 * d - 1) * (d * d) ≤ (2 * d - 1) * A :=
      OrderedRing.mul_le_mul_of_nonneg_left hA (by grind)
    grind

/-- **Theorem 4.1 Explicit 3D Parametric Normal Non-Hermitian Lower-Branch Witness (Scalar Core):**
    For `V = [[0,1,0],[1,0,0],[0,0,0]]`, `H_perp = [[1, η], [-η, 1]]` (`H H† = H† H`), `d * (1 + η²) = 1`:
    verifies `H_perp * H_perp⁻¹ = I₂` and `e = d * (yᵀ w) = d² * (2*d - 1)`. -/
theorem theorem_A1_witness_3D_lower {d k : K} (hd : d * (1 + k * k) = 1) :
    (1 * d + k * (d * k) = 1) ∧
    (1 * (-(d * k)) + k * d = 0) ∧
    ((-k) * d + 1 * (d * k) = 0) ∧
    ((-k) * (-(d * k)) + 1 * d = 1) ∧
    (d * (d * d + (-(d * k)) * (d * k)) = (d * d) * (2 * d - 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- **Theorem 4.1 Explicit 4D Parametric Normal Non-Hermitian Upper-Branch Witness (Scalar Core):**
    For `V = [[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]]` (`V² = I₄`, `‖V‖ = 1`),
    `H_perp = [[1, η, 0], [-η, 1, 0], [0, 0, 1]]` (`H H† = H† H`, `H_s = I₃`), `d * (1 + η²) = 1`:
    verifies `λ₃ = 0` and `e = d*(yᵀ w) - (V_⊥ y)ᵀ H_⊥⁻¹ (V_⊥ w) = d*(1 - 2*d + 2*d²)`. -/
theorem theorem_A1_witness_4D_upper {d k : K} (hd : d * (1 + k * k) = 1) :
    let yw : K := d * d + (-(d * k)) * (d * k) + 0 * 0
    let l3 : K := d * 0 + (-(d * k)) * 0 + 0 * (d * k)
    let vp_term : K := 0 * 0 + 0 * 0 + (-(d * k)) * (d * k)
    l3 = 0 ∧ (d * yw - vp_term = d * (1 - 2 * d + 2 * (d * d))) := by
  constructor <;> grind

/-- Concrete rational strict separation `π_{d,e}(R₄^rev) ⊊ π_{d,e}(R₄^normal) = π_{d,e}(R₄)`:
    1. Lower branch at `η = 1/2` (`d = 4/5`): `e = 48/125 < 60/125 = 2d² - d`.
    2. Upper branch at `η = 3` (`d = 1/10`): `e = 41/500 > 5/500 = d²`. -/
theorem theorem_A1_strict_separation_rational :
    ((4 : Int) * 4 * (2 * 4 - 5) < 5 * (2 * 4 * 4 - 4 * 5)) ∧
    ((10 : Int) * (1 * 1) < 1 * (100 - 20 * 1 + 2 * 1 * 1)) := by
  omega

end TheoremA1

/-! ## Section 3: Theorem 3.1 & Corollary 3.3 Algebraic Core — Low-Order Moment-Polynomial Inversion & Determinant Rewrites -/

section TheoremA3
variable {K : Type} [CommRing K]

/-- Explicit triangular polynomial bijection `Φ_diff : (d, e, f) ↦ (μ₁, μ₂, μ₃)`
    (Speicher's free-cumulant-to-moment inversion for `λ(z) = z R_μ(-z)`)
    mapping reversible diffusion jets `λ(z) = -d z² + e z⁴ + f z⁶` to
    Hausdorff moments `μ_r = ∫ v^{2r} dμ(v)` on `[0, 1]`. -/
def phiDiff (d e f : K) : K × K × K :=
  (d, 2 * d * d - e, 5 * d * d * d - 6 * d * e - f)

def phiDiffInv (m1 m2 m3 : K) : K × K × K :=
  (m1, 2 * m1 * m1 - m2, 5 * m1 * m1 * m1 - 6 * m1 * (2 * m1 * m1 - m2) - m3)

theorem phiDiff_inv_left (d e f : K) :
    let (m1, m2, m3) := phiDiff d e f
    phiDiffInv m1 m2 m3 = (d, e, f) := by
  unfold phiDiff phiDiffInv
  simp only
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

theorem phiDiff_inv_right (m1 m2 m3 : K) :
    let (d, e, f) := phiDiffInv m1 m2 m3
    phiDiff d e f = (m1, m2, m3) := by
  unfold phiDiff phiDiffInv
  simp only
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-- **Order-4 Reversible Equivalence (recovers the reversible order-4 semialgebraic region `2d² - d ≤ e ≤ d²`):**
    Hausdorff moment conditions `μ₁² ≤ μ₂ ≤ μ₁` on `[0, 1]` hold iff `2d² - d ≤ e ≤ d²`. -/
theorem theorem_A3_order4_iff
    [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (d e : K) :
    let m1 := d
    let m2 := 2 * d * d - e
    (m1 * m1 ≤ m2 ∧ m2 ≤ m1) ↔ (2 * d * d - d ≤ e ∧ e ≤ d * d) := by
  constructor <;> intro h <;> constructor <;> grind

/-- **Corollary 3.3 (Exact Closed-Form Order-6 Reversible Realizability Moment Body):**
    1. Upper face: `μ₁ μ₃ ≥ μ₂²`  ⟺  `d * λ₆ ≤ d⁴ - 2 d² e - e²`.
    2. Lower face: `(1 - μ₁)(μ₂ - μ₃) ≥ (μ₁ - μ₂)²`
       ⟺  `e² + (1 - 5d + 2d²)e - d²(1 - 3d + d²) ≤ (1 - d) λ₆`. -/
theorem theorem_A3_order6_upper_iff
    [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (d e f : K) :
    let m1 := d
    let m2 := 2 * d * d - e
    let m3 := 5 * d * d * d - 6 * d * e - f
    (m2 * m2 ≤ m1 * m3) ↔ (d * f ≤ d * d * d * d - 2 * d * d * e - e * e) := by
  constructor <;> intro h <;> grind

theorem theorem_A3_order6_lower_iff
    [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (d e f : K) :
    let m1 := d
    let m2 := 2 * d * d - e
    let m3 := 5 * d * d * d - 6 * d * e - f
    ((m1 - m2) * (m1 - m2) ≤ (1 - m1) * (m2 - m3)) ↔
    (e * e + (1 - 5 * d + 2 * d * d) * e - d * d * (1 - 3 * d + d * d) ≤ (1 - d) * f) := by
  constructor <;> intro h <;> grind

/-- **Exact Order-6 Boundary Rigidity Identity:**
    The numerator of `λ₆^max - λ₆^min` factors identically as `(d² - e)*(e - (2d² - d))`,
    proving uniqueness of the Order-6 extension along the entire boundary `∂R₄^rev`. -/
theorem theorem_A3_order6_width_factorization (d e : K) :
    (1 - d) * (d * d * d * d - 2 * d * d * e - e * e)
      - d * (e * e + (1 - 5 * d + 2 * d * d) * e - d * d * (1 - 3 * d + d * d))
    = (d * d - e) * (e - (2 * d * d - d)) := by
  grind

/-- **Order-3 Sound Reversible Exact Hausdorff Bounds:**
    With `m₁ = c_s`, `m₂ = c_s² + D`, `m₃ = a₃ + 3 c_s D + c_s³` (`a₃ = E[(v - c_s)³]`):
    - Upper (`(1 - v) dμ ≥ 0`): `(1 - c_s) a₃ ≤ D (1 - c_s)² - D²`,
    - Lower (`(1 + v) dμ ≥ 0`): `D² - D (1 + c_s)² ≤ (1 + c_s) a₃`. -/
theorem theorem_A3_sound_order3_bounds
    [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (cs D a3 : K) :
    let m1 := cs
    let m2 := cs * cs + D
    let m3 := a3 + 3 * cs * D + cs * cs * cs
    (((m1 - m2) * (m1 - m2) ≤ (1 - m1) * (m2 - m3)) ↔
      ((1 - cs) * a3 ≤ D * (1 - cs) * (1 - cs) - D * D)) ∧
    (((m1 + m2) * (m1 + m2) ≤ (1 + m1) * (m2 + m3)) ↔
      (D * D - D * (1 + cs) * (1 + cs) ≤ (1 + cs) * a3)) := by
  constructor <;> (constructor <;> intro h <;> grind)

/-- **Exact Rational Hankel Certificate 1 (Order-6 Reversible Infeasibility):**
    At `(d, e, λ₆) = (1/2, 1/10, 1/100)` (strictly above exact max `1/200`),
    scaled moments (`×200`) are `(100, 80, 63)` with explicit denominator-cleared
    exact-divisibility checks:
    `det H₂ = -1/400 < 0` and witness `v = (2/5, -1/2)` gives `vᵀ H₂ v = -1/800 < 0`. -/
theorem cert_order6_rev_infeasible :
    let d_num : Int := 100
    let e_num : Int := 20
    let f_num : Int := 2
    let m1 : Int := d_num
    let m2 : Int := 80
    let m3 : Int := 63
    (200 * m2 = 2 * d_num * d_num - 200 * e_num) ∧
    (40000 * m3 = 5 * d_num * d_num * d_num - 1200 * d_num * e_num - 40000 * f_num) ∧
    m1 = 100 ∧ m2 = 80 ∧ m3 = 63 ∧
    (m1 * m3 - m2 * m2 = -100) ∧ (m1 * m3 - m2 * m2 < 0) ∧
    (16 * m1 - 40 * m2 + 25 * m3 = -25) ∧ (16 * m1 - 40 * m2 + 25 * m3 < 0) := by
  omega

/-- **Corollary 3.3 (Order-8 Reversible Determinant Rewrites):**
    With `m = d`, `q = 2 d² - e`, `t = 5 d³ - 6 d e - f`, `A = 14 d⁴ - 28 d² e + 4 e² - 8 d f`,
    and `μ₄ = A - g` (`g = λ₈`):
    1. Upper face (`det H₃(μ₀..μ₄) ≥ 0` on nondegenerate interior `q - m² > 0`):
       `0 ≤ (q - m²)(A - g) - (q³ - 2 m q t + t²)` ⟺ `q³ - 2 m q t + t² ≤ (q - m²)(A - g)`.
    2. Lower face (`det H₂((μ₁-μ₂, μ₂-μ₃, μ₃-μ₄)) ≥ 0` on `m - q > 0`):
       `0 ≤ (m - q)(t - (A - g)) - (q - t)²` ⟺ `(q - t)² ≤ (m - q)(t - A + g)`. -/
theorem theorem_A3_order8_iff
    [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (d e f g : K) :
    let m := d
    let q := 2 * d * d - e
    let t := 5 * d * d * d - 6 * d * e - f
    let A := 14 * d * d * d * d - 28 * d * d * e + 4 * e * e - 8 * d * f
    let m4 := A - g
    let det3 := 1 * (q * m4 - t * t) - m * (m * m4 - t * q) + q * (m * t - q * q)
    let det2_shift := (m - q) * (t - m4) - (q - t) * (q - t)
    (0 ≤ det3 ↔ q * q * q - 2 * m * q * t + t * t ≤ (q - m * m) * (A - g)) ∧
    (0 ≤ det2_shift ↔ (q - t) * (q - t) ≤ (m - q) * (t - A + g)) := by
  constructor <;> (constructor <;> intro h <;> grind)

/-- **Exact Rational Hankel Certificate 2 (Order-8 Reversible Infeasibility with Jet Bridge):**
    At `(d, e, f, λ₈) = (1/2, 1/10, -1/50, 0)` (strictly above exact max `-31/6000`),
    explicitly maps `(d, e, f, λ₈)` via denominator-cleared moment identities to scaled
    moments (`×200`) `(200, 100, 80, 69, 59)` and proves `det H₃ = -6200 / 8000000 = -31 / 40000 < 0`. -/
theorem cert_order8_rev_infeasible :
    let d_num : Int := 100
    let e_num : Int := 20
    let f_num : Int := -4
    let g_num : Int := 0
    let m0 : Int := 200
    let m1 : Int := d_num
    let m2 : Int := 80
    let m3 : Int := 69
    let m4 : Int := 59
    let det3_scaled : Int :=
      m0 * (m2 * m4 - m3 * m3) - m1 * (m1 * m4 - m3 * m2) + m2 * (m1 * m3 - m2 * m2)
    (200 * m2 = 2 * d_num * d_num - 200 * e_num) ∧
    (40000 * m3 = 5 * d_num * d_num * d_num - 1200 * d_num * e_num - 40000 * f_num) ∧
    (8000000 * m4 =
      14 * d_num * d_num * d_num * d_num
      - 5600 * d_num * d_num * e_num
      + 160000 * e_num * e_num
      - 320000 * d_num * f_num
      - 8000000 * g_num) ∧
    m1 = 100 ∧ m2 = 80 ∧ m3 = 69 ∧ m4 = 59 ∧
    det3_scaled = -6200 ∧ det3_scaled * 40000 = -31 * 8000000 ∧ det3_scaled < 0 := by
  omega

end TheoremA3

/-! ## Section 4: Theorem 5.1 Algebraic Core — Reversible Numerical Range & Linear Cusp Wedge -/

section TheoremA4
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- **Theorem 5.1 Step 1 (Reversible Numerical Range Global Bounds):**
    For any spectral point `ω = k * v - i * h` of `k V - i H` (`-1 ≤ v ≤ 1`, `0 ≤ h`):
    - `(I)`  `-|k_R| ≤ Re(ω) ≤ |k_R|`,
    - `(MC)` `Im(ω) ≤ |k_I|`,
    - `(II)` `k_R * (k_R * Im(ω) - k_I * Re(ω)) = -k_R² * h ≤ 0`. -/
theorem theorem_A4_numrange_bounds {kR kI v h : K}
    (hv_lo : -1 ≤ v) (hv_hi : v ≤ 1) (hh : 0 ≤ h) :
    let omR : K := kR * v
    let omI : K := kI * v - h
    (0 ≤ kR → -kR ≤ omR ∧ omR ≤ kR) ∧
    (kR ≤ 0 → kR ≤ omR ∧ omR ≤ -kR) ∧
    (0 ≤ kI → omI ≤ kI) ∧
    (kI ≤ 0 → omI ≤ -kI) ∧
    (kR * (kR * omI - kI * omR) ≤ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hk
    have h1 : kR * (-1) ≤ kR * v := OrderedRing.mul_le_mul_of_nonneg_left hv_lo hk
    have h2 : kR * v ≤ kR * 1 := OrderedRing.mul_le_mul_of_nonneg_left hv_hi hk
    constructor <;> grind
  · intro hk
    have hnk : 0 ≤ -kR := by grind
    have h1 : (-kR) * (-1) ≤ (-kR) * v := OrderedRing.mul_le_mul_of_nonneg_left hv_lo hnk
    have h2 : (-kR) * v ≤ (-kR) * 1 := OrderedRing.mul_le_mul_of_nonneg_left hv_hi hnk
    constructor <;> grind
  · intro hk
    have h2 : kI * v ≤ kI * 1 := OrderedRing.mul_le_mul_of_nonneg_left hv_hi hk
    grind
  · intro hk
    have hnk : 0 ≤ -kI := by grind
    have h1 : (-kI) * (-1) ≤ (-kI) * v := OrderedRing.mul_le_mul_of_nonneg_left hv_lo hnk
    grind
  · have hsq : 0 ≤ kR * kR := sq_nonneg kR
    have hprod : 0 ≤ (kR * kR) * h := OrderedRing.mul_nonneg hsq hh
    grind

/-- **Theorem 5.1 Step 3 (Exact Trigonometric Core of Linear Cusp Wedge `-R D ≤ R³ β₄ ≤ 3 R D`):**
    For all `c = cos θ ∈ [0, 1]`, `cos(3θ) = 4c³ - 3c` satisfies `-3c ≤ 4c³ - 3c ≤ c`. -/
theorem theorem_A4_trig_wedge {c : K} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    -3 * c ≤ 4 * (c * c * c) - 3 * c ∧ 4 * (c * c * c) - 3 * c ≤ c := by
  have hc2 : 0 ≤ c * c := sq_nonneg c
  have hc3 : 0 ≤ c * (c * c) := OrderedRing.mul_nonneg hc0 hc2
  have h1mc2 : 0 ≤ 1 - c * c := by
    have h1 : c * c ≤ c * 1 := OrderedRing.mul_le_mul_of_nonneg_left hc1 hc0
    grind
  have hdiff : 0 ≤ c * (1 - c * c) := OrderedRing.mul_nonneg hc0 h1mc2
  constructor <;> grind

end TheoremA4

/-! ## Section 5: Theorem 6.1 (Kato-Sectorial Generalization) & Theorem 6.3 (Exact Rational 5×5 Witness) -/

section SectorialAndN5Witness

/-- **Theorem 6.1 (Algebraic Core — Kato-Sectorial Global Inequalities):**
    For any ρ-sectorial operator `H = H_s + K` (`|κ| ≤ ρ h_s`, `h_s ≥ 0`, `ρ = sinφ / cosφ`
    with `cosφ > 0`, `sinφ ≥ 0`) and any contraction `V` (`-1 ≤ v ≤ 1`), writing
    `ω_R = k_R v + κ`, `ω_I = k_I v - h_s`, BOTH global sectorial inequalities hold:
    - `(A)` `cosφ * ω_R + sinφ * ω_I ≤ |k_R * cosφ + k_I * sinφ|`,
    - `(B)` `-cosφ * ω_R + sinφ * ω_I ≤ |-k_R * cosφ + k_I * sinφ|`.
    Integrating `(A)` against `1 + sin(2θ - φ) ≥ 0` on `[0, 2π]` yields
    `R Re(D) ≤ (4/π)(1 + sinφ/3) < 16/(3π)` strictly for every finite `ρ < ∞`. -/
theorem theorem_A5_kato_sectorial_bounds {K : Type} [CommRing K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {kR kI v hs kap cphi sphi : K}
    (hv_lo : -1 ≤ v) (hv_hi : v ≤ 1)
    (h_sect_hi : cphi * kap ≤ sphi * hs)
    (h_sect_lo : -(sphi * hs) ≤ cphi * kap) :
    (0 ≤ kR * cphi + kI * sphi → cphi * (kR * v + kap) + sphi * (kI * v - hs) ≤ kR * cphi + kI * sphi) ∧
    (kR * cphi + kI * sphi ≤ 0 → cphi * (kR * v + kap) + sphi * (kI * v - hs) ≤ -(kR * cphi + kI * sphi)) ∧
    (0 ≤ -kR * cphi + kI * sphi → -cphi * (kR * v + kap) + sphi * (kI * v - hs) ≤ -kR * cphi + kI * sphi) ∧
    (-kR * cphi + kI * sphi ≤ 0 → -cphi * (kR * v + kap) + sphi * (kI * v - hs) ≤ -(-kR * cphi + kI * sphi)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ha
    have h1 : (kR * cphi + kI * sphi) * v ≤ (kR * cphi + kI * sphi) * 1 :=
      OrderedRing.mul_le_mul_of_nonneg_left hv_hi ha
    grind
  · intro ha
    have hna : 0 ≤ -(kR * cphi + kI * sphi) := by grind
    have h1 : (-(kR * cphi + kI * sphi)) * (-1) ≤ (-(kR * cphi + kI * sphi)) * v :=
      OrderedRing.mul_le_mul_of_nonneg_left hv_lo hna
    grind
  · intro hb
    have h1 : (-kR * cphi + kI * sphi) * v ≤ (-kR * cphi + kI * sphi) * 1 :=
      OrderedRing.mul_le_mul_of_nonneg_left hv_hi hb
    grind
  · intro hb
    have hnb : 0 ≤ -(-kR * cphi + kI * sphi) := by grind
    have h1 : (-(-kR * cphi + kI * sphi)) * (-1) ≤ (-(-kR * cphi + kI * sphi)) * v :=
      OrderedRing.mul_le_mul_of_nonneg_left hv_lo hnb
    grind

/-- **Theorem 6.1 Companion Bound (Removing the `φ = 0` Jump):**
    For any `ρ ≥ 0`, `h_s ≥ 0`, `-1 ≤ v ≤ 1`, `|κ| ≤ ρ h_s`, writing `ω_R = k_R v + κ`,
    `ω_I = k_I v - h_s`:
    `|ω_R| ≤ |k_R| + ρ (|k_I| - ω_I)`.
    Integrating against `|sin 2θ| ≤ 1` on `[0, 2π]` yields `R Re(D) ≤ 8/(3π) + 4ρ/π`,
    which pairs with `(4/π)(1 + ρ/(3√(1+ρ²)))` to give a continuous envelope at `ρ = 0`. -/
theorem theorem_A5_companion_bound {K : Type} [CommRing K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {kR kI v hs kap rho absKR absKI : K}
    (hv_lo : -1 ≤ v) (hv_hi : v ≤ 1)
    (hrho : 0 ≤ rho)
    (hkR_lo : -absKR ≤ kR) (hkR_hi : kR ≤ absKR)
    (hkI_lo : -absKI ≤ kI) (hkI_hi : kI ≤ absKI)
    (hkap_lo : -(rho * hs) ≤ kap) (hkap_hi : kap ≤ rho * hs) :
    -(absKR + rho * (absKI - (kI * v - hs))) ≤ kR * v + kap ∧
    kR * v + kap ≤ absKR + rho * (absKI - (kI * v - hs)) := by
  have hkRv_hi : kR * v ≤ absKR := by
    cases Std.IsLinearOrder.le_total 0 kR with
    | inl h =>
      have h1 : kR * v ≤ kR * 1 := OrderedRing.mul_le_mul_of_nonneg_left hv_hi h
      grind
    | inr h =>
      have hn : 0 ≤ -kR := by grind
      have h1 : (-kR) * (-1) ≤ (-kR) * v := OrderedRing.mul_le_mul_of_nonneg_left hv_lo hn
      grind
  have hkRv_lo : -absKR ≤ kR * v := by
    cases Std.IsLinearOrder.le_total 0 kR with
    | inl h =>
      have h1 : kR * (-1) ≤ kR * v := OrderedRing.mul_le_mul_of_nonneg_left hv_lo h
      grind
    | inr h =>
      have hn : 0 ≤ -kR := by grind
      have h1 : (-kR) * v ≤ (-kR) * 1 := OrderedRing.mul_le_mul_of_nonneg_left hv_hi hn
      grind
  have hkIv_hi : kI * v ≤ absKI := by
    cases Std.IsLinearOrder.le_total 0 kI with
    | inl h =>
      have h1 : kI * v ≤ kI * 1 := OrderedRing.mul_le_mul_of_nonneg_left hv_hi h
      grind
    | inr h =>
      have hn : 0 ≤ -kI := by grind
      have h1 : (-kI) * (-1) ≤ (-kI) * v := OrderedRing.mul_le_mul_of_nonneg_left hv_lo hn
      grind
  have hhs_le : rho * hs ≤ rho * (absKI - (kI * v - hs)) := by
    have hdiff : 0 ≤ absKI - kI * v := by grind
    have hprod : 0 ≤ rho * (absKI - kI * v) := OrderedRing.mul_nonneg hrho hdiff
    grind
  constructor <;> grind

/-- Explicit 5×5 velocity matrix `V_*`, scaled relaxation matrix `625 H_*`, identity `I₅`,
    and non-hydrodynamic projector `P_⊥` defined polymorphically over any `CommRing K`,
    together with their `Int` specializations and parity involution `J = diag(1, 1, -1, -1, -1)`. -/
def N5_V_matK {K : Type} [CommRing K] : RMat 5 K := fun i j =>
  match i.val, j.val with
  | 0, 2 => 1
  | 1, 3 => 1
  | 2, 0 => 1
  | 3, 1 => 1
  | _, _ => 0

def N5_H625_matK {K : Type} [CommRing K] : RMat 5 K := fun i j =>
  match i.val, j.val with
  | 1, 1 => 625
  | 2, 2 => 66
  | 2, 3 => -183
  | 2, 4 => -99
  | 3, 2 => -183
  | 3, 3 => 531
  | 3, 4 => -517
  | 4, 2 => 151
  | 4, 3 => 383
  | 4, 4 => 14
  | _, _ => 0

def N5_I5_matK {K : Type} [CommRing K] : RMat 5 K := fun i j => if i.val = j.val then 1 else 0
def N5_Pperp_matK {K : Type} [CommRing K] : RMat 5 K := fun i j => if i.val = j.val ∧ 0 < i.val then 1 else 0

def N5_V_mat : RMat 5 Int := N5_V_matK
def N5_H625_mat : RMat 5 Int := N5_H625_matK
def N5_I5_mat : RMat 5 Int := N5_I5_matK
def N5_V2_expected : RMat 5 Int := fun i j => if i = j ∧ i.val < 4 then 1 else 0

def N5_J_mat : RMat 5 Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => -1
  | ⟨3, _⟩, ⟨3, _⟩ => -1
  | ⟨4, _⟩, ⟨4, _⟩ => -1
  | _, _ => 0

/-- Lower-right 3×3 block `H_{O,int} = 625 H_O` sliced directly from `N5_H625_mat`. -/
def N5_HO_int_mat : RMat 3 Int := fun i j =>
  N5_H625_mat ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩

/-- **Exact 5×5 Contraction & Strict SOS Coercivity Certificate (linked directly to `N5_V_matK` and `N5_H625_matK`):**
    Proves directly on the 5×5 matrix quadratic forms `rQuad` over any linearly ordered `CommRing K` that:
    1. Contraction: `xᵀ (I₅ - V_*²) x = x₄² ≥ 0` for all `x : Fin 5 → K`;
    2. Strict coercivity (`γ = 1/625 > 0`):
       `xᵀ (625 (H_* + H_*ᵀ) - 2 P_⊥) x = 1248 x₁² + 2(-8x₂ + 23x₃ - 3x₄)² + 2(x₂ + x₃ + 2x₄)² ≥ 0`
       for all `x : Fin 5 → K`. -/
theorem cert_N5_strict_separation_coercivity {K : Type} [CommRing K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (x : Fin 5 → K) :
    0 ≤ rQuad (rMatSub N5_I5_matK (rMatMul N5_V_matK N5_V_matK)) x ∧
    0 ≤ rQuad (rMatSub (rMatAdd N5_H625_matK (rMatTrans N5_H625_matK)) (rMatScale (2 : K) N5_Pperp_matK)) x := by
  let x1 : K := x ⟨1, by omega⟩
  let x2 : K := x ⟨2, by omega⟩
  let x3 : K := x ⟨3, by omega⟩
  let x4 : K := x ⟨4, by omega⟩
  have h4 : 0 ≤ x4 * x4 := sq_nonneg x4
  have h1 : 0 ≤ x1 * x1 := sq_nonneg x1
  have hs1 : 0 ≤ (-8 * x2 + 23 * x3 - 3 * x4) * (-8 * x2 + 23 * x3 - 3 * x4) := sq_nonneg _
  have hs2 : 0 ≤ (x2 + x3 + 2 * x4) * (x2 + x3 + 2 * x4) := sq_nonneg _
  have h1248 : 0 ≤ (1248 : K) * (x1 * x1) := OrderedRing.mul_nonneg (by grind) h1
  have h2s1 : 0 ≤ (2 : K) * ((-8 * x2 + 23 * x3 - 3 * x4) * (-8 * x2 + 23 * x3 - 3 * x4)) :=
    OrderedRing.mul_nonneg (by grind) hs1
  have h2s2 : 0 ≤ (2 : K) * ((x2 + x3 + 2 * x4) * (x2 + x3 + 2 * x4)) :=
    OrderedRing.mul_nonneg (by grind) hs2
  have hcontr : rQuad (rMatSub N5_I5_matK (rMatMul N5_V_matK N5_V_matK)) x = x4 * x4 := by
    simp only [rQuad, rMatSub, rMatMul, N5_I5_matK, N5_V_matK, finSum, Fin.castSucc, Fin.last]
    grind
  have hcoerc :
      rQuad (rMatSub (rMatAdd N5_H625_matK (rMatTrans N5_H625_matK)) (rMatScale (2 : K) N5_Pperp_matK)) x
      = (1248 : K) * (x1 * x1)
        + (2 : K) * ((-8 * x2 + 23 * x3 - 3 * x4) * (-8 * x2 + 23 * x3 - 3 * x4))
        + (2 : K) * ((x2 + x3 + 2 * x4) * (x2 + x3 + 2 * x4)) := by
    simp only [rQuad, rMatSub, rMatAdd, rMatTrans, rMatScale, N5_H625_matK, N5_Pperp_matK, finSum, Fin.castSucc, Fin.last]
    grind
  rw [hcontr, hcoerc]
  constructor
  · exact h4
  · grind

/-- **Exact 3×3 Adjugate, Diffusivity `D_* = 25680625 / 8450703`, and Separation Arithmetic Certificate
    (reading all 9 block entries directly from `N5_HO_int_mat`):**
    Verifies `det(H_{O,int}) = 42253515 = 5 * 8450703`, `cof₀₀ = 205445`, exact column-0 adjugate
    equation `H_{O,int} * col₀(adj) = (det, 0, 0)`, exact `D_* = 625 * cof₀₀ / det = 25680625 / 8450703`,
    and the strict integer separation inequality `R_rat * D_* > 8 / (3 * pi_lo)` for
    `R_rat = 284881 / 10⁶` and `pi_lo = 3141592 / 10⁶`. -/
theorem cert_N5_strict_separation_arithmetic :
    let h00 : Int := N5_HO_int_mat ⟨0, by omega⟩ ⟨0, by omega⟩
    let h01 : Int := N5_HO_int_mat ⟨0, by omega⟩ ⟨1, by omega⟩
    let h02 : Int := N5_HO_int_mat ⟨0, by omega⟩ ⟨2, by omega⟩
    let h10 : Int := N5_HO_int_mat ⟨1, by omega⟩ ⟨0, by omega⟩
    let h11 : Int := N5_HO_int_mat ⟨1, by omega⟩ ⟨1, by omega⟩
    let h12 : Int := N5_HO_int_mat ⟨1, by omega⟩ ⟨2, by omega⟩
    let h20 : Int := N5_HO_int_mat ⟨2, by omega⟩ ⟨0, by omega⟩
    let h21 : Int := N5_HO_int_mat ⟨2, by omega⟩ ⟨1, by omega⟩
    let h22 : Int := N5_HO_int_mat ⟨2, by omega⟩ ⟨2, by omega⟩
    let det_HO : Int := h00 * (h11 * h22 - h12 * h21)
                      - h01 * (h10 * h22 - h12 * h20)
                      + h02 * (h10 * h21 - h11 * h20)
    let cof00 : Int := h11 * h22 - h12 * h21
    let c00 : Int := h11 * h22 - h12 * h21
    let c10 : Int := -(h10 * h22 - h12 * h20)
    let c20 : Int := h10 * h21 - h11 * h20
    det_HO = 42253515 ∧ cof00 = 205445 ∧
    (h00 * c00 + h01 * c10 + h02 * c20 = det_HO) ∧
    (h10 * c00 + h11 * c10 + h12 * c20 = 0) ∧
    (h20 * c00 + h21 * c10 + h22 * c20 = 0) ∧
    (625 * cof00 = 5 * 25680625) ∧ (det_HO = 5 * 8450703) ∧
    (284881 * 25680625 * 3 * 3141592 > 8 * 8450703 * 1000000 * 1000000) := by
  decide

/-- Exact 5×5 characteristic polynomial `P_int(λ, w) = 5¹¹ det(H_* + z V_* - λ I₅)` (`w = z²`),
    its λ-derivative `∂_λ P_int`, Bézout cofactors `U_int, V_int`, and primitive
    degree-8 integer discriminant `D̃(w)`. -/
def N5_P_int {K : Type} [CommRing K] (lam w : K) : K :=
  (-48828125 : K) * (lam^5) + (96562500 : K) * (lam^4) + (97656250 : K) * (lam^3 * w)
  + (-75593750 : K) * (lam^3) + (-97656250 : K) * (lam^2 * w) + (36310078 : K) * (lam^2)
  + (-48828125 : K) * (lam * w^2) + (70242875 : K) * (lam * w) + (-8450703 : K) * lam
  + (1093750 : K) * (w^2) + (-25680625 : K) * w

def N5_dP_int {K : Type} [CommRing K] (lam w : K) : K :=
  (-244140625 : K) * (lam^4) + (386250000 : K) * (lam^3) + (292968750 : K) * (lam^2 * w)
  + (-226781250 : K) * (lam^2) + (-195312500 : K) * (lam * w) + (72620156 : K) * lam
  + (-48828125 : K) * (w^2) + (70242875 : K) * w + (-8450703 : K)

def N5_U_int {K : Type} [CommRing K] (lam w : K) : K :=
  (-375750914827222004532814025878906250000000 : K) * (lam^3 * w^5)
  + (-1107497370824421523138880729675292968750000 : K) * (lam^3 * w^4)
  + (1101909400787601480726152658462524414062500 : K) * (lam^3 * w^3)
  + (274450792459163478313304185867309570312500 : K) * (lam^3 * w^2)
  + (24406002252579313979517358703613281250000 : K) * (lam^3 * w)
  + (825163940597263849141042162503906250000 : K) * (lam^3)
  + (618688707982073538005352020263671875000000 : K) * (lam^2 * w^5)
  + (2231754541499457904137670993804931640625000 : K) * (lam^2 * w^4)
  + (-848115447254045755157098174095153808593750 : K) * (lam^2 * w^3)
  + (-259533961992441826257974587059020996093750 : K) * (lam^2 * w^2)
  + (-25204912468265436454386757167138671875000 : K) * (lam^2 * w)
  + (-901004749125013438661388666385820625000 : K) * (lam^2)
  + (75150182965444400906562805175781250000000 : K) * (lam * w^6)
  + (1868477907959459116682410240173339843750000 : K) * (lam * w^5)
  + (-2402509959578578510973602533340454101562500 : K) * (lam * w^4)
  + (-119068510907053375494050264358520507812500 : K) * (lam * w^3)
  + (61557641203219489736810423037719726562500 : K) * (lam * w^2)
  + (8834969006242751022798557902797187500000 : K) * (lam * w)
  + (366305314669562068016384965586169750000 : K) * lam
  + (-78310958997462876141071319580078125000000 : K) * (w^6)
  + (-1731158296346460352651774883270263671875000 : K) * (w^5)
  + (-98652351762496136980131268501281738281250 : K) * (w^4)
  + (-145109131626660319189725107097625732421875 : K) * (w^3)
  + (-37049149343597929615913783371035156250000 : K) * (w^2)
  + (-3500694077793947853792074693004677812500 : K) * w
  + (-121241008659374440073519686224307748096 : K)

def N5_V_int {K : Type} [CommRing K] (lam w : K) : K :=
  (75150182965444400906562805175781250000000 : K) * (lam^4 * w^5)
  + (221499474164884304627776145935058593750000 : K) * (lam^4 * w^4)
  + (-220381880157520296145230531692504882812500 : K) * (lam^4 * w^3)
  + (-54890158491832695662660837173461914062500 : K) * (lam^4 * w^2)
  + (-4881200450515862795903471740722656250000 : K) * (lam^4 * w)
  + (-165032788119452769828208432500781250000 : K) * (lam^4)
  + (-153461141962907277047634124755859375000000 : K) * (lam^3 * w^5)
  + (-533958380321586620993912220001220703125000 : K) * (lam^3 * w^4)
  + (256788530690711578562781214714050292968750 : K) * (lam^3 * w^3)
  + (73616947885178033040090531730651855468750 : K) * (lam^3 * w^2)
  + (6971594895841121343913092576318359375000 : K) * (lam^3 * w)
  + (245474718182008647254730732499873125000 : K) * (lam^3)
  + (-75150182965444400906562805175781250000000 : K) * (lam^2 * w^6)
  + (-502441403715492924675345420837402343750000 : K) * (lam^2 * w^5)
  + (831912828325664682034403085708618164062500 : K) * (lam^2 * w^4)
  + (2064641278250980089728116989135742187500 : K) * (lam^2 * w^3)
  + (-28581038725585618766968988119506835937500 : K) * (lam^2 * w^2)
  + (-3597145413177267417800537050210625000000 : K) * (lam^2 * w)
  + (-143464683668450288268760707916918250000 : K) * (lam^2)
  + (79994323095888830721378326416015625000000 : K) * (lam * w^6)
  + (725553917286052717827260494232177734375000 : K) * (lam * w^5)
  + (-203774883434291308677420020103454589843750 : K) * (lam * w^4)
  + (26256281277659531049177089595794677734375 : K) * (lam * w^3)
  + (15434452239315694891764438892753906250000 : K) * (lam * w^2)
  + (1745948621661073127123607527423936562500 : K) * (lam * w)
  + (66750130404419285785172001416706874048 : K) * lam
  + (252588875262299552559852600097656250000000 : K) * (w^6)
  + (-451339241892884864285588264465332031250000 : K) * (w^5)
  + (111869272522637804297387838363647460937500 : K) * (w^4)
  + (33339435189885948421289060956420898437500 : K) * (w^3)
  + (2159268530107841277575651820944570312500 : K) * (w^2)
  + (-39008023806046007885586938231468882000 : K) * w
  + (-6341025050149772292006679867868187024 : K)

def N5_D_tilde {K : Type} [CommRing K] (w : K) : K :=
  (-12419093786320445360615849494934082031250000000000 : K) * (w^8)
  + (39898237696766597509849816560745239257812500000000 : K) * (w^7)
  + (5049039675155248678916832432150840759277343750000 : K) * (w^6)
  + (12418992041013452567172057151734828948974609375000 : K) * (w^5)
  + (4977021434287558565116311553633398952484130859375 : K) * (w^4)
  + (819452679851076118405333328716172163320312500000 : K) * (w^3)
  + (69089652076709817075065633497621135950413625000 : K) * (w^2)
  + (2997778271835432960703895974593920361368432000 : K) * w
  + (53586119414375831157377725579433291688277872 : K)

def det3 {K : Type} [CommRing K] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : K) : K :=
  a00 * (a11 * a22 - a12 * a21)
  - a01 * (a10 * a22 - a12 * a20)
  + a02 * (a10 * a21 - a11 * a20)

/-- Generic minor extractor dropping row `0` and column `c` from an `(n+1)×(n+1)` matrix. -/
def subMatRow0 {n : Nat} {K : Type} (A : RMat (n + 1) K) (c : Fin (n + 1)) : RMat n K :=
  fun i j =>
    let col : Fin (n + 1) := if j.val < c.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    A ⟨i.val + 1, by omega⟩ col

def det3MatK {K : Type} [CommRing K] (A : RMat 3 K) : K :=
  det3 (A ⟨0, by omega⟩ ⟨0, by omega⟩) (A ⟨0, by omega⟩ ⟨1, by omega⟩) (A ⟨0, by omega⟩ ⟨2, by omega⟩)
       (A ⟨1, by omega⟩ ⟨0, by omega⟩) (A ⟨1, by omega⟩ ⟨1, by omega⟩) (A ⟨1, by omega⟩ ⟨2, by omega⟩)
       (A ⟨2, by omega⟩ ⟨0, by omega⟩) (A ⟨2, by omega⟩ ⟨1, by omega⟩) (A ⟨2, by omega⟩ ⟨2, by omega⟩)

/-- Generic 4×4 Laplace cofactor determinant along row 0 over any `CommRing K`. -/
def det4MatK {K : Type} [CommRing K] (A : RMat 4 K) : K :=
  A ⟨0, by omega⟩ ⟨0, by omega⟩ * det3MatK (subMatRow0 A ⟨0, by omega⟩)
  - A ⟨0, by omega⟩ ⟨1, by omega⟩ * det3MatK (subMatRow0 A ⟨1, by omega⟩)
  + A ⟨0, by omega⟩ ⟨2, by omega⟩ * det3MatK (subMatRow0 A ⟨2, by omega⟩)
  - A ⟨0, by omega⟩ ⟨3, by omega⟩ * det3MatK (subMatRow0 A ⟨3, by omega⟩)

/-- Generic 5×5 Laplace cofactor determinant along row 0 over any `CommRing K`. -/
def det5MatK {K : Type} [CommRing K] (A : RMat 5 K) : K :=
  A ⟨0, by omega⟩ ⟨0, by omega⟩ * det4MatK (subMatRow0 A ⟨0, by omega⟩)
  - A ⟨0, by omega⟩ ⟨1, by omega⟩ * det4MatK (subMatRow0 A ⟨1, by omega⟩)
  + A ⟨0, by omega⟩ ⟨2, by omega⟩ * det4MatK (subMatRow0 A ⟨2, by omega⟩)
  - A ⟨0, by omega⟩ ⟨3, by omega⟩ * det4MatK (subMatRow0 A ⟨3, by omega⟩)
  + A ⟨0, by omega⟩ ⟨4, by omega⟩ * det4MatK (subMatRow0 A ⟨4, by omega⟩)

/-- Row-scaled 5×5 pencil matrix `M(λ, z)` built directly from `N5_H625_matK`, `N5_V_matK`,
    and `N5_I5_matK` (rows 0, 1 unscaled; rows 2, 3, 4 scaled by `625`). -/
def N5_M_matK {K : Type} [CommRing K] (lam z : K) : RMat 5 K := fun i j =>
  if i.val = 0 then
    z * N5_V_matK i j - lam * N5_I5_matK i j
  else if i.val = 1 then
    (if j.val = 1 then (1 : K) else 0) + z * N5_V_matK i j - lam * N5_I5_matK i j
  else
    N5_H625_matK i j + (625 : K) * z * N5_V_matK i j - (625 : K) * lam * N5_I5_matK i j

/-- Explicit quadratic Taylor remainder locking `N5_dP_int` to the formal algebraic
    `λ`-derivative of `N5_P_int` over any `CommRing K`. -/
def N5_P_taylor_rem {K : Type} [CommRing K] (lam w h : K) : K :=
  (-48828125 : K) * (10 * lam^3 + 10 * lam^2 * h + 5 * lam * h^2 + h^3)
  + (96562500 : K) * (6 * lam^2 + 4 * lam * h + h^2)
  + ((97656250 : K) * w + (-75593750 : K)) * (3 * lam + h)
  + ((-97656250 : K) * w + (36310078 : K))

/-- **Exact 5×5 Characteristic Polynomial & Formal Derivative Lock (over any `CommRing K`):**
    1. Row-scaling lock: scaling rows 0, 1 of `N5_M_matK(λ, z)` by `625` recovers
       `N5_H625_matK + 625 z N5_V_matK - 625 λ I₅` entry-by-entry;
    2. Generic Laplace 5×5 determinant: `det5MatK (N5_M_matK λ z) = 5 * P_int(λ, z²)`;
    3. Formal algebraic derivative lock for arbitrary `w : K`:
       `P_int(λ + h, w) = P_int(λ, w) + h ∂_λ P_int(λ, w) + h² R(λ, w, h)`. -/
theorem cert_N5_charpoly_det5 {K : Type} [CommRing K] (lam z w h : K) :
    (∀ i j : Fin 5,
      (if i.val < 2 then (625 : K) else 1) * N5_M_matK lam z i j =
      N5_H625_matK i j + (625 : K) * z * N5_V_matK i j - (625 : K) * lam * N5_I5_matK i j) ∧
    (det5MatK (N5_M_matK lam z) = (5 : K) * N5_P_int lam (z * z)) ∧
    (N5_P_int (lam + h) w =
      N5_P_int lam w + h * N5_dP_int lam w + h * h * N5_P_taylor_rem lam w h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩
    rcases i with _ | _ | _ | _ | _ | i <;> try omega
    all_goals (rcases j with _ | _ | _ | _ | _ | j <;> try omega)
    all_goals (simp [N5_M_matK, N5_H625_matK, N5_V_matK, N5_I5_matK]; grind)
  · simp [det5MatK, det4MatK, det3MatK, subMatRow0, det3, N5_M_matK, N5_H625_matK, N5_V_matK, N5_I5_matK, N5_P_int]
    grind
  · unfold N5_P_int N5_dP_int N5_P_taylor_rem
    grind

/-- **Exact Bézout Eliminant Identity (over any `CommRing K`):**
    `U_int(λ, w) * P_int(λ, w) + V_int(λ, w) * ∂_λ P_int(λ, w) = D̃(w)`. -/
theorem cert_N5_bezout_discriminant {K : Type} [CommRing K] (lam w : K) :
    N5_U_int lam w * N5_P_int lam w + N5_V_int lam w * N5_dP_int lam w = N5_D_tilde w := by
  unfold N5_U_int N5_V_int N5_P_int N5_dP_int N5_D_tilde
  grind

/-- **Multiple-Eigenvalue Implies Discriminant Zero (over any `CommRing K`, incl. `ℂ`):**
    Any multiple root `λ` of `P_int(λ, w) = 0` must satisfy `D̃(w) = 0`. -/
theorem cert_N5_double_root_implies_disc_zero {K : Type} [CommRing K] {lam w : K}
    (hP : N5_P_int lam w = 0) (hdP : N5_dP_int lam w = 0) :
    N5_D_tilde w = 0 := by
  have h := cert_N5_bezout_discriminant lam w
  rw [hP, hdP] at h
  grind

/-- Exact list representation of `D̃(w)` (ascending in `w`) for integer Schur–Cohn reduction. -/
def N5_disc_coeffs : List Int :=
  [ 53586119414375831157377725579433291688277872
  , 2997778271835432960703895974593920361368432000
  , 69089652076709817075065633497621135950413625000
  , 819452679851076118405333328716172163320312500000
  , 4977021434287558565116311553633398952484130859375
  , 12418992041013452567172057151734828948974609375000
  , 5049039675155248678916832432150840759277343750000
  , 39898237696766597509849816560745239257812500000000
  , -12419093786320445360615849494934082031250000000000 ]

def evalIntPoly (cs : List Int) (x : Int) : Int :=
  match cs with
  | [] => 0
  | c :: rest => c + x * evalIntPoly rest x

/-- Exact consistency check: `N5_disc_coeffs` evaluates identically to `N5_D_tilde w`
    for all `w : Int` (locking the Bézout discriminant to the Schur–Cohn input list). -/
theorem cert_N5_disc_coeffs_match (w : Int) :
    evalIntPoly N5_disc_coeffs w = N5_D_tilde w := by
  simp only [N5_disc_coeffs, evalIntPoly, N5_D_tilde]
  grind

def intListGcd : List Int → Nat
  | [] => 0
  | x :: xs => Nat.gcd x.natAbs (intListGcd xs)

def normalizePoly (p : List Int) : List Int :=
  let g : Int := Int.ofNat (intListGcd p)
  if g ≤ 1 then p else p.map (fun c => c / g)

def scalePoly (p : List Int) (qn qd : Int) : List Int :=
  let d := p.length - 1
  normalizePoly (p.zipIdx.map (fun (c, i) => c * (qn ^ i) * (qd ^ (d - i))))

def schurCohnStep (p : List Int) : List Int :=
  match p with
  | [] => []
  | a0 :: _ =>
    let ad := p.getLast!
    let rev := p.reverse
    let raw := (p.zip rev).dropLast.map (fun (pj, pr) => a0 * pj - ad * pr)
    normalizePoly raw

def schurCohnAllStrict : Nat → List Int → Bool
  | 0, [a0] => a0 != 0
  | 0, _ => false
  | k + 1, p =>
    match p with
    | [] => false
    | a0 :: _ =>
      let ad := p.getLast!
      if p.length == k + 2 && a0 * a0 > ad * ad then
        schurCohnAllStrict k (schurCohnStep p)
      else false

/-- **8-Step Pure-Kernel Exact Integer Schur–Cohn Reduction Check:**
    Verifies strictly inside Lean's kernel (`by decide`, ZERO `native_decide`) that
    all 8 integer Schur–Cohn reduction steps on `prim(10⁹⁶ D̃((284881/10⁶)² X))` satisfy
    `a₀² > a_d²` strictly (`d = 8..1`) with nonzero final constant `a₀ ≠ 0`.
    (Combined with the external classical Schur–Cohn / Rouché theorem on `|X| ≤ 1`,
    this excludes all complex roots of `D̃(w) = 0` from `|w| ≤ (284881/10⁶)²`.) -/
theorem cert_N5_schur_cohn_284881 :
    schurCohnAllStrict 8 (scalePoly N5_disc_coeffs (284881 * 284881) (1000000 * 1000000)) = true := by
  decide

/-- **Exact 5×5 Matrix Symmetry, Contraction, Block-Zero, and Parity Involution Certificate:**
    Verifies directly on the 5×5 matrices `V_*`, `625 H_*`, and `J = diag(1, 1, -1, -1, -1)` that:
    1. `J² = I₅`, `J V_* J = -V_*`, and `J (625 H_*) J = 625 H_*`;
    2. `V_*ᵀ = V_*` and `V_*² = diag(1, 1, 1, 1, 0)`;
    3. Row 0 and column 0 of `625 H_*` vanish (`H_* e₀ = H_*ᵀ e₀ = 0`). -/
theorem cert_N5_parity_involution :
    (∀ i j : Fin 5, rMatMul N5_J_mat N5_J_mat i j = N5_I5_mat i j) ∧
    (∀ i j : Fin 5, rMatMul N5_J_mat (rMatMul N5_V_mat N5_J_mat) i j = -N5_V_mat i j) ∧
    (∀ i j : Fin 5, rMatMul N5_J_mat (rMatMul N5_H625_mat N5_J_mat) i j = N5_H625_mat i j) ∧
    (∀ i j : Fin 5, rMatTrans N5_V_mat i j = N5_V_mat i j) ∧
    (∀ i j : Fin 5, rMatMul N5_V_mat N5_V_mat i j = N5_V2_expected i j) ∧
    (∀ i : Fin 5, N5_H625_mat i ⟨0, by omega⟩ = 0 ∧ N5_H625_mat ⟨0, by omega⟩ i = 0) := by
  decide

/-- Exact symmetric part `S = (A + Aᵀ)/2`, skew part `K = (A - Aᵀ)/2`, and adjugate `adj(S)`
    of the lower-right 3×3 block `A = N5_HO_int_mat`. -/

def N5_HOs_int_mat : RMat 3 Int
  | ⟨0, _⟩, ⟨0, _⟩ => 66
  | ⟨0, _⟩, ⟨1, _⟩ => -183
  | ⟨0, _⟩, ⟨2, _⟩ => 26
  | ⟨1, _⟩, ⟨0, _⟩ => -183
  | ⟨1, _⟩, ⟨1, _⟩ => 531
  | ⟨1, _⟩, ⟨2, _⟩ => -67
  | ⟨2, _⟩, ⟨0, _⟩ => 26
  | ⟨2, _⟩, ⟨1, _⟩ => -67
  | ⟨2, _⟩, ⟨2, _⟩ => 14

def N5_HOk_int_mat : RMat 3 Int
  | ⟨0, _⟩, ⟨2, _⟩ => -125
  | ⟨1, _⟩, ⟨2, _⟩ => -450
  | ⟨2, _⟩, ⟨0, _⟩ => 125
  | ⟨2, _⟩, ⟨1, _⟩ => 450
  | _, _ => 0

def N5_adj_HOs_mat : RMat 3 Int
  | ⟨0, _⟩, ⟨0, _⟩ => 2945
  | ⟨0, _⟩, ⟨1, _⟩ => 820
  | ⟨0, _⟩, ⟨2, _⟩ => -1545
  | ⟨1, _⟩, ⟨0, _⟩ => 820
  | ⟨1, _⟩, ⟨1, _⟩ => 248
  | ⟨1, _⟩, ⟨2, _⟩ => -336
  | ⟨2, _⟩, ⟨0, _⟩ => -1545
  | ⟨2, _⟩, ⟨1, _⟩ => -336
  | ⟨2, _⟩, ⟨2, _⟩ => 1557

def det3Mat (A : RMat 3 Int) : Int :=
  det3 (A ⟨0, by omega⟩ ⟨0, by omega⟩) (A ⟨0, by omega⟩ ⟨1, by omega⟩) (A ⟨0, by omega⟩ ⟨2, by omega⟩)
       (A ⟨1, by omega⟩ ⟨0, by omega⟩) (A ⟨1, by omega⟩ ⟨1, by omega⟩) (A ⟨1, by omega⟩ ⟨2, by omega⟩)
       (A ⟨2, by omega⟩ ⟨0, by omega⟩) (A ⟨2, by omega⟩ ⟨1, by omega⟩) (A ⟨2, by omega⟩ ⟨2, by omega⟩)

def tr3Mat (A : RMat 3 Int) : Int :=
  finSum (fun i : Fin 3 => A i i)

/-- **Exact Rational Kato Sectoriality Certificate `ρ_*² = 938875 / 92`:**
    From the 3×3 block `A = H_{O,int}` extracted from `N5_H625_mat`, verifies:
    1. `2 S = A + Aᵀ`, `2 K = A - Aᵀ`, `S = Sᵀ`, `K = -Kᵀ`, and `S * adj(S) = det(S) * I₃`;
    2. `det(A) = 42253515`, `det(S) = 4140`, and `92 * (det(A) - det(S)) = 938875 * det(S)`
       (proving `det(S + K) / det(S) = 1 + ρ_*²` gives `ρ_*² = 938875/92`);
    3. `Tr((adj(S) * K)²) = -349824825000` and
       `92 * (-Tr((adj(S) * K)²)) = 2 * 938875 * (det(S))²`
       (independently proving `-(1/2) Tr((S⁻¹ K)²) = 938875/92`). -/
theorem cert_N5_kato_sectorial_rho_sq :
    (∀ i j : Fin 3, 2 * N5_HOs_int_mat i j = N5_HO_int_mat i j + N5_HO_int_mat j i) ∧
    (∀ i j : Fin 3, 2 * N5_HOk_int_mat i j = N5_HO_int_mat i j - N5_HO_int_mat j i) ∧
    (∀ i j : Fin 3, rMatMul N5_HOs_int_mat N5_adj_HOs_mat i j =
      if i = j then det3Mat N5_HOs_int_mat else 0) ∧
    (det3Mat N5_HO_int_mat = 42253515) ∧
    (det3Mat N5_HOs_int_mat = 4140) ∧
    (92 * (det3Mat N5_HO_int_mat - det3Mat N5_HOs_int_mat) = 938875 * det3Mat N5_HOs_int_mat) ∧
    (let M := rMatMul N5_adj_HOs_mat N5_HOk_int_mat
     let trM2 := tr3Mat (rMatMul M M)
     trM2 = -349824825000 ∧
     92 * (-trM2) = 2 * 938875 * (det3Mat N5_HOs_int_mat * det3Mat N5_HOs_int_mat)) := by
  decide

/-- **Exact Rational Quartic Transport Coefficient Certificate `β_{4*} = -8780344227207143359375 / 603501725401045578927`:**
    Proves directly from `N5_P_int(λ, w)` over any `CommRing K` that for any `D, e` satisfying
    `8450703 * D = 25680625` and `603501725401045578927 * e = 8780344227207143359375`, the
    Maclaurin substitution `λ = -D w + e w²` annihilates the `w⁰`, `w¹`, and `w²` coefficients
    of `N5_P_int(λ, w)` identically (factoring out `w³`), together with the exact integer
    identities `8450703³ = 603501725401045578927` and
    `36310078 * 25680625² - 70242875 * 25680625 * 8450703 + 1093750 * 8450703² = 8780344227207143359375`. -/
theorem cert_N5_beta4_exact {K : Type} [CommRing K] (D e w : K)
    (hD : (8450703 : K) * D = (25680625 : K))
    (he : (603501725401045578927 : K) * e = (8780344227207143359375 : K)) :
    (8450703 : Int) * 8450703 * 8450703 = 603501725401045578927 ∧
    ((36310078 : Int) * 25680625 * 25680625 - 70242875 * 25680625 * 8450703 + 1093750 * 8450703 * 8450703
      = 8780344227207143359375) ∧
    (8450703 : K) * (8450703 : K) * N5_P_int (-D * w + e * w * w) w =
      (w * w * w) * ((8450703 : K) * (8450703 : K) *
        ((-48828125 : K) * (-D + e * w)^5 * (w * w)
        + (96562500 : K) * (-D + e * w)^4 * w
        + (97656250 : K) * (-D + e * w)^3 * w
        + (-75593750 : K) * (-D + e * w)^3
        + (-97656250 : K) * (-D + e * w)^2
        + (36310078 : K) * (-2 * D * e + e * e * w)
        + (-48828125 : K) * (-D + e * w)
        + (70242875 : K) * e)) := by
  refine ⟨by omega, by omega, ?_⟩
  unfold N5_P_int
  grind

/-- **Genuine Nonnormality & Nonzero Discriminant Origin of `H_*`:**
    1. Genuine nonnormality computed directly from `N5_HO_int_mat`:
       `((625 H_O)(625 H_O)ᵀ)₀₀ = 47646 ≠ 60646 = ((625 H_O)ᵀ(625 H_O))₀₀`.
    2. Strict Schur–Cohn constant-term positivity (`ad² < a0² → 0 < a0² - ad²`).
    3. Simple eigenvalues at `z = 0`: `D̃(0) ≠ 0`. -/
theorem cert_N5_nonnormal_and_schur_invariants :
    (∀ a0 ad : Int, ad * ad < a0 * a0 → 0 < a0 * a0 - ad * ad) ∧
    (rMatMul N5_HO_int_mat (rMatTrans N5_HO_int_mat) ⟨0, by omega⟩ ⟨0, by omega⟩ = 47646) ∧
    (rMatMul (rMatTrans N5_HO_int_mat) N5_HO_int_mat ⟨0, by omega⟩ ⟨0, by omega⟩ = 60646) ∧
    (rMatMul N5_HO_int_mat (rMatTrans N5_HO_int_mat) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠
     rMatMul (rMatTrans N5_HO_int_mat) N5_HO_int_mat ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
    (N5_D_tilde (0 : Int) ≠ 0) := by
  refine ⟨fun a0 ad h => by omega, by decide, by decide, by decide, ?_⟩
  unfold N5_D_tilde
  decide

end SectorialAndN5Witness

end DeterminantalHydrohedron
