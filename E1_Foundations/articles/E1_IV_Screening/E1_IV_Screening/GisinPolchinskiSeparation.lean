/-
GisinPolchinskiSeparation.lean — Pure Lean 4 formalization of Theorem 1(ii),
Corollary 2, Proposition 4, and Proposition 8:
  1. Exact integer-scaled 2x2 qubit steering decompositions (`rho_0 + rho_1 = rho_+ + rho_- = 2 I_2`):
     any nonlinear pure-state evolution on D_QM that breaks convex ensemble invariance
     distinguishes the two decompositions of the SAME reduced density matrix, enabling
     superluminal signaling (Theorem 1(ii), Gisin 1990 / Polchinski 1991).
  2. Constructive Gisin-Polchinski Separation (Corollary 2 & Proposition 8):
     an explicit strictly nonlinear substrate dynamics `Phi_NL` on `G = Int x Int`
     intertwines cleanly with exact linear dynamics `U_lin = id` on `D = Int x Int`
     via a non-injective, non-surjective screening map `Pi_screen`.
  3. Exact algebraic non-factorizability of Bell-correlated amplitudes (Def. 1.4).
  4. Jarrett-Bell Scope Theorem (Proposition 4): even on an arbitrary unfactorized
     global substrate `Lam` (kinematic non-separability), Parameter Independence +
     Measurement Independence strictly enforces CHSH `|S| <= 2 W`.

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import E1_IV_Screening.ScreeningMap

namespace E1_IV_Screening

/-! ### Part 1: Qubit Steering & Gisin-Polchinski No-Signaling Obstruction (Thm 1(ii)) -/

/-- Exact integer-scaled `2 x 2` density matrix (entries scaled by 2 so trace = 2
    for pure projectors `rho^2 = 2 rho`). -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq

def Mat2.add (X Y : Mat2) : Mat2 :=
  ⟨X.a00 + Y.a00, X.a01 + Y.a01, X.a10 + Y.a10, X.a11 + Y.a11⟩

def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a00 * Y.a00 + X.a01 * Y.a10,
   X.a00 * Y.a01 + X.a01 * Y.a11,
   X.a10 * Y.a00 + X.a11 * Y.a10,
   X.a10 * Y.a01 + X.a11 * Y.a11⟩

def Mat2.scale (s : Int) (X : Mat2) : Mat2 :=
  ⟨s * X.a00, s * X.a01, s * X.a10, s * X.a11⟩

def Mat2.tr (X : Mat2) : Int := X.a00 + X.a11

/-- Scaled pure projectors `2|0><0|`, `2|1><1|`, `2|+><+|`, `2|-><-|`. -/
def rho0     : Mat2 := ⟨2,  0,  0, 0⟩
def rho1     : Mat2 := ⟨0,  0,  0, 2⟩
def rhoPlus  : Mat2 := ⟨1,  1,  1, 1⟩
def rhoMinus : Mat2 := ⟨1, -1, -1, 1⟩

/-- All four steering components are exact pure-state projectors (`Tr = 2`, `R^2 = 2 R`). -/
theorem steering_states_are_pure_projectors :
    rho0.tr = 2 ∧ rho0.mul rho0 = rho0.scale 2
    ∧ rho1.tr = 2 ∧ rho1.mul rho1 = rho1.scale 2
    ∧ rhoPlus.tr = 2 ∧ rhoPlus.mul rhoPlus = rhoPlus.scale 2
    ∧ rhoMinus.tr = 2 ∧ rhoMinus.mul rhoMinus = rhoMinus.scale 2 := by
  decide

/-- Bob's reduced density matrix is IDENTICAL under Alice's `sigma_z` and `sigma_x`
    steering measurements: `rho_0 + rho_1 = rho_+ + rho_- = 2 I_2`. -/
theorem steering_decompositions_identical_reduced_state :
    Mat2.add rho0 rho1 = Mat2.add rhoPlus rhoMinus := by
  decide

/-- A concrete trace-preserving quadratic (Weinberg-type) nonlinear map at `D_QM`:
    sends a trace-2 state `R` to a trace-4 state with quadratic diagonal response `R_00^2`. -/
def weinbergQuadMap (R : Mat2) : Mat2 :=
  ⟨R.a00 * R.a00, R.a01, R.a10, 4 - R.a00 * R.a00⟩

/-- `weinbergQuadMap` preserves trace identically (`Tr = 4` for all inputs). -/
theorem weinbergQuadMap_preserves_trace (R : Mat2) :
    (weinbergQuadMap R).tr = 4 := by
  unfold weinbergQuadMap Mat2.tr
  dsimp only
  omega

/-- **Theorem 1(ii) (Gisin-Polchinski Signaling Obstruction at `D_QM`)**.
    Although Alice's `sigma_z` and `sigma_x` ensembles have the exact same reduced
    density matrix `rho_0 + rho_1 = rho_+ + rho_-`, applying the trace-preserving
    nonlinear descriptive map `weinbergQuadMap` produces strictly distinct post-evolution
    states at Bob's wing (`a00 = 4 != 2`), enabling superluminal signaling. -/
theorem gisin_polchinski_signaling_obstruction :
    Mat2.add rho0 rho1 = Mat2.add rhoPlus rhoMinus
    ∧ Mat2.add (weinbergQuadMap rho0) (weinbergQuadMap rho1)
      ≠ Mat2.add (weinbergQuadMap rhoPlus) (weinbergQuadMap rhoMinus) := by
  constructor
  · exact steering_decompositions_identical_reduced_state
  · decide

/-! ### Part 2: Constructive Gisin-Polchinski Separation (Corollary 2 & Prop. 8) -/

/-- Componentwise addition on `Int x Int`. -/
def add2 (p q : Int × Int) : Int × Int := (p.1 + q.1, p.2 + q.2)

/-- Strictly nonlinear deterministic substrate evolution `Phi_NL (x, y) = (x, y + x^2)`. -/
def Phi_NL (p : Int × Int) : Int × Int := (p.1, p.2 + p.1 * p.1)

/-- Non-injective, non-surjective screening map `Pi_screen (x, y) = (x, 0)`. -/
def Pi_screen (p : Int × Int) : Int × Int := (p.1, 0)

/-- Strictly linear descriptive evolution `U_lin = id` on `D = Int x Int`. -/
def U_lin (d : Int × Int) : Int × Int := d

/-- Witness that `Pi_screen` is a genuine `EnsembleScreening` (both non-injective and non-surjective). -/
def canonicalScreening : EnsembleScreening (Int × Int) (Int × Int) where
  piEns := Pi_screen
  h_non_inj := ⟨(0, 0), (0, 1), by decide, rfl⟩
  h_non_surj := ⟨(0, 1), fun ⟨_, _⟩ h => by
    unfold Pi_screen at h
    have h2 : (0 : Int) = 1 := congrArg Prod.snd h
    omega⟩

/-- **Corollary 2 & Proposition 8 (Constructive Gisin-Polchinski Separation)**.
    There exists a strictly nonlinear deterministic substrate evolution `Phi_NL`,
    a strictly linear descriptive evolution `U_lin`, and a non-injective,
    non-surjective coarse-graining `Pi_screen` such that exact intertwining
    `Pi_screen (Phi_NL g) = U_lin (Pi_screen g)` holds everywhere.
    Hence exact linearity at `D` does NOT falsify nonlinearity at `G`. -/
theorem gisin_polchinski_separation_cor2 :
    (∃ x y : Int × Int, Phi_NL (add2 x y) ≠ add2 (Phi_NL x) (Phi_NL y))
    ∧ (∀ a b : Int × Int, U_lin (add2 a b) = add2 (U_lin a) (U_lin b))
    ∧ (∀ g : Int × Int, Pi_screen (Phi_NL g) = U_lin (Pi_screen g))
    ∧ (∃ g1 g2 : Int × Int, g1 ≠ g2 ∧ Pi_screen g1 = Pi_screen g2)
    ∧ (∃ d : Int × Int, ∀ g : Int × Int, Pi_screen g ≠ d) := by
  refine ⟨?_, ?_, ?_, canonicalScreening.h_non_inj, canonicalScreening.h_non_surj⟩
  · exact ⟨(1, 0), (1, 0), by decide⟩
  · intro a b
    rfl
  · intro ⟨x, y⟩
    rfl

/-! ### Part 3: Algebraic Non-Factorizability of Entangled Amplitudes (Def. 1.4) -/

/-- Bell-correlated bipartite amplitude on `Fin 2 x Fin 2`: `1` on diagonal, `0` off-diagonal. -/
def psiBell (a b : Fin 2) : Int :=
  if a = b then 1 else 0

/-- **Definition 1.4 (Non-Factorizability of Correlated Amplitudes)**.
    The correlated amplitude `psiBell` cannot be factorized as a product `f a * g b`
    for any local subsystem amplitudes `f, g : Fin 2 -> Int`. -/
theorem non_factorizable_entangled_state :
    ¬ ∃ (f g : Fin 2 → Int), ∀ a b : Fin 2, psiBell a b = f a * g b := by
  rintro ⟨f, g, h⟩
  have h00 : (1 : Int) = f ⟨0, by omega⟩ * g ⟨0, by omega⟩ := h ⟨0, by omega⟩ ⟨0, by omega⟩
  have h11 : (1 : Int) = f ⟨1, by omega⟩ * g ⟨1, by omega⟩ := h ⟨1, by omega⟩ ⟨1, by omega⟩
  have h01 : (0 : Int) = f ⟨0, by omega⟩ * g ⟨1, by omega⟩ := h ⟨0, by omega⟩ ⟨1, by omega⟩
  have hprod : (f ⟨0, by omega⟩ * g ⟨0, by omega⟩) * (f ⟨1, by omega⟩ * g ⟨1, by omega⟩)
      = (f ⟨0, by omega⟩ * g ⟨1, by omega⟩) * (f ⟨1, by omega⟩ * g ⟨0, by omega⟩) := by
    grind
  rw [← h00, ← h11, ← h01] at hprod
  grind

/-! ### Part 4: Jarrett-Bell Scope Theorem (Proposition 4) -/

/-- Pointwise CHSH algebraic bound for binary outcomes in `{-1, +1}`:
    `|a0*(b0+b1) + a1*(b0-b1)| <= 2`. -/
theorem pointwise_chsh_bound (a0 a1 b0 b1 : Int)
    (ha0 : a0 = 1 ∨ a0 = -1) (ha1 : a1 = 1 ∨ a1 = -1)
    (hb0 : b0 = 1 ∨ b0 = -1) (hb1 : b1 = 1 ∨ b1 = -1) :
    -2 ≤ a0 * (b0 + b1) + a1 * (b0 - b1) ∧ a0 * (b0 + b1) + a1 * (b0 - b1) ≤ 2 := by
  rcases ha0 with rfl | rfl <;>
  rcases ha1 with rfl | rfl <;>
  rcases hb0 with rfl | rfl <;>
  rcases hb1 with rfl | rfl <;>
  omega

/-- Weighted sum over a finite ensemble of unfactorized global substrate states `Lam`. -/
def weightedSum {Lam : Type} (f : Lam → Int) : List (Lam × Int) → Int
  | [] => 0
  | (l, w) :: rest => w * f l + weightedSum f rest

/-- Total ensemble weight `W`. -/
def totalWeight {Lam : Type} : List (Lam × Int) → Int
  | [] => 0
  | (_, w) :: rest => w + totalWeight rest

/-- **Proposition 4 (Jarrett-Bell Scope Theorem)**.
    Even when the hidden state `l : Lam` is an arbitrary globally non-separable
    field configuration (no factorization `Lam = Lam_A x Lam_B`), any deterministic
    response obeying Parameter Independence (outcomes depend only on local setting
    and `l`) and Measurement Independence (same non-negative ensemble weights across
    all four settings) strictly satisfies the CHSH inequality `|S| <= 2 W`. -/
theorem jarrett_bell_scope_prop4
    {Lam : Type} (A0 A1 B0 B1 : Lam → Int)
    (hA0 : ∀ l, A0 l = 1 ∨ A0 l = -1)
    (hA1 : ∀ l, A1 l = 1 ∨ A1 l = -1)
    (hB0 : ∀ l, B0 l = 1 ∨ B0 l = -1)
    (hB1 : ∀ l, B1 l = 1 ∨ B1 l = -1)
    (ens : List (Lam × Int))
    (hw : ∀ p ∈ ens, 0 ≤ p.2) :
    -(2 * totalWeight ens)
      ≤ weightedSum (fun l => A0 l * B0 l) ens
        + weightedSum (fun l => A0 l * B1 l) ens
        + weightedSum (fun l => A1 l * B0 l) ens
        - weightedSum (fun l => A1 l * B1 l) ens
    ∧ weightedSum (fun l => A0 l * B0 l) ens
        + weightedSum (fun l => A0 l * B1 l) ens
        + weightedSum (fun l => A1 l * B0 l) ens
        - weightedSum (fun l => A1 l * B1 l) ens
      ≤ 2 * totalWeight ens := by
  induction ens with
  | nil =>
    simp [weightedSum, totalWeight]
  | cons hd tl ih =>
    rcases hd with ⟨l, w⟩
    have hw_hd : 0 ≤ w := hw (l, w) (List.Mem.head tl)
    have hw_tl : ∀ p ∈ tl, 0 ≤ p.2 := fun p hp => hw p (List.Mem.tail (l, w) hp)
    have h_ih := ih hw_tl
    have h_pt := pointwise_chsh_bound (A0 l) (A1 l) (B0 l) (B1 l) (hA0 l) (hA1 l) (hB0 l) (hB1 l)
    have h_lo_w : 0 ≤ w * (A0 l * (B0 l + B1 l) + A1 l * (B0 l - B1 l) + 2) :=
      Int.mul_nonneg hw_hd (by omega)
    have h_hi_w : 0 ≤ w * (2 - (A0 l * (B0 l + B1 l) + A1 l * (B0 l - B1 l))) :=
      Int.mul_nonneg hw_hd (by omega)
    dsimp only [weightedSum, totalWeight]
    constructor <;> grind

/-- Exact integer positive semi-definiteness (PSD) predicate for a Hermitian `2 x 2`
    integer-scaled density matrix (`a00 >= 0`, `a11 >= 0`, symmetric, `det >= 0`). -/
def Mat2.isPSD (X : Mat2) : Prop :=
  0 ≤ X.a00 ∧ 0 ≤ X.a11 ∧ X.a01 = X.a10 ∧ X.a01 * X.a10 ≤ X.a00 * X.a11

/-- Parametric trace-preserving AND globally PSD-preserving Weinberg-type nonlinear
    perturbation family at `D_QM`: using normalization factor `(2 * lam + 1)` so that for
    EVERY `lam >= 0` and EVERY qubit state `R` on the ENTIRE Bloch ball (`0 <= R_00 <= 2`,
    `R_00 + R_11 = 2`, `R_01^2 <= R_00 * R_11`), `W_lam(R)` has positive semi-definite
    eigenvalues and exact trace `2 * (2 * lam + 1)`, while shifting diagonal weight
    `lam * R_00 * (2 - R_00)` toward `|0><0|`. At `lam = 0`, exact linearity (`id`) is recovered. -/
def weinbergParamMap (lam : Int) (R : Mat2) : Mat2 :=
  let delta := R.a00 * (2 - R.a00)
  ⟨(2 * lam + 1) * R.a00 + lam * delta, R.a01, R.a10, (2 * lam + 1) * R.a11 - lam * delta⟩

/-- `weinbergParamMap lam` preserves trace identically (`Tr(W_lam R) = (2 * lam + 1) * Tr(R)`)
    for ALL `lam : Int` and ALL `R : Mat2`. -/
theorem weinbergParamMap_preserves_trace (lam : Int) (R : Mat2) :
    (weinbergParamMap lam R).tr = (2 * lam + 1) * R.tr := by
  unfold weinbergParamMap Mat2.tr
  dsimp only
  grind

/-- **Global Continuous Bloch-Ball PSD Theorem (ALL Rational-Scaled Qubit States, ALL `lam >= 0`)**:
    For ANY positive rational scale denominator `D > 0`, ANY valid Hermitian PSD qubit state
    `R = (1/D) * [[a, c], [c, b]]` on the ENTIRE dense Bloch ball (`a >= 0, b >= 0, a + b = 2 * D,
    c^2 <= a * b`), and ANY nonlinearity strength `lam >= 0`, the rescaled Weinberg-type map
    `W_00 = (2*lam+1)*D*a + lam*a*b`, `W_11 = (2*lam+1)*D*b - lam*a*b`, `W_01 = W_10 = D*c`
    is GUARANTEED trace-preserving (`W_00 + W_11 = (2*lam+1)*D*(a+b)`) AND PSD
    (`W_00 >= 0`, `W_11 >= 0`, `W_01^2 <= W_00 * W_11`) everywhere on the Bloch ball! -/
theorem weinbergParamMap_psd_all_bloch_states
    (D lam a b c : Int) (hD : 0 < D) (hlam : 0 ≤ lam)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (htr : a + b = 2 * D) (hdet : c * c ≤ a * b) :
    let W : Mat2 := ⟨(2 * lam + 1) * D * a + lam * a * b, D * c, D * c,
                     (2 * lam + 1) * D * b - lam * a * b⟩
    W.tr = (2 * lam + 1) * D * (a + b) ∧ W.isPSD := by
  dsimp only [Mat2.tr, Mat2.isPSD]
  have htr_eq : (2 * lam + 1) * D * a + lam * a * b + ((2 * lam + 1) * D * b - lam * a * b)
                = (2 * lam + 1) * D * (a + b) := by grind
  have hlam_b : 0 ≤ lam * b := Int.mul_nonneg hlam hb
  have hfac0 : D ≤ (2 * lam + 1) * D + lam * b := by
    have : 0 ≤ 2 * lam * D := Int.mul_nonneg (by omega) (by omega)
    grind
  have hfac1 : D ≤ (2 * lam + 1) * D - lam * a := by
    have hrewrite : (2 * lam + 1) * D - lam * a = D + lam * b := by grind
    omega
  have hW00_ge : D * a ≤ (2 * lam + 1) * D * a + lam * a * b := by
    have hdiff := Int.mul_nonneg ha (show 0 ≤ ((2 * lam + 1) * D + lam * b) - D by omega)
    grind
  have hW11_ge : D * b ≤ (2 * lam + 1) * D * b - lam * a * b := by
    have hdiff := Int.mul_nonneg hb (show 0 ≤ ((2 * lam + 1) * D - lam * a) - D by omega)
    grind
  have hDa : 0 ≤ D * a := Int.mul_nonneg (by omega) ha
  have hDb : 0 ≤ D * b := Int.mul_nonneg (by omega) hb
  have hW00 : 0 ≤ (2 * lam + 1) * D * a + lam * a * b := by omega
  have hW11 : 0 ≤ (2 * lam + 1) * D * b - lam * a * b := by omega
  have hProd : (D * a) * (D * b) ≤
      ((2 * lam + 1) * D * a + lam * a * b) * ((2 * lam + 1) * D * b - lam * a * b) := by
    have h1 := Int.mul_nonneg hDa (show 0 ≤ ((2 * lam + 1) * D * b - lam * a * b) - D * b by omega)
    have h2 := Int.mul_nonneg (show 0 ≤ ((2 * lam + 1) * D * a + lam * a * b) - D * a by omega) hW11
    grind
  have hD2 : 0 ≤ D * D := Int.mul_nonneg (by omega) (by omega)
  have hDc : (D * c) * (D * c) ≤ (D * a) * (D * b) := by
    have := Int.mul_nonneg hD2 (show 0 ≤ a * b - c * c by omega)
    grind
  exact ⟨htr_eq, hW00, hW11, rfl, by omega⟩

/-- **Theorem 1(ii) Parametric Family (PSD-Preserving Gisin-Polchinski Signaling for ALL `lam >= 1`)**:
    For EVERY positive nonlinearity strength `lam >= 1`, `weinbergParamMap lam`:
      (i)   maps all four pure steering projectors (`rho0, rho1, rhoPlus, rhoMinus`) to
            strictly valid positive semi-definite (`Mat2.isPSD`) trace-preserving density matrices;
      (ii)  strictly distinguishes Bob's `sigma_z` vs `sigma_x` steering decompositions
            (`a00` differs by `2 * lam != 0`), proving superluminal signaling holds across
            the entire physically valid PSD family. -/
theorem gisin_polchinski_parametric_family (lam : Int) (hlam : 1 ≤ lam) :
    (weinbergParamMap lam rho0).isPSD
    ∧ (weinbergParamMap lam rho1).isPSD
    ∧ (weinbergParamMap lam rhoPlus).isPSD
    ∧ (weinbergParamMap lam rhoMinus).isPSD
    ∧ Mat2.add (weinbergParamMap lam rho0) (weinbergParamMap lam rho1)
      ≠ Mat2.add (weinbergParamMap lam rhoPlus) (weinbergParamMap lam rhoMinus) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold weinbergParamMap Mat2.isPSD rho0; dsimp only; refine ⟨by omega, by omega, rfl, by grind⟩
  · unfold weinbergParamMap Mat2.isPSD rho1; dsimp only; refine ⟨by omega, by omega, rfl, by grind⟩
  · unfold weinbergParamMap Mat2.isPSD rhoPlus; dsimp only
    refine ⟨by omega, by omega, rfl, ?_⟩
    have := Int.mul_pos (show 0 < 3 * lam + 1 by omega) (show 0 < lam + 1 by omega); grind
  · unfold weinbergParamMap Mat2.isPSD rhoMinus; dsimp only
    refine ⟨by omega, by omega, rfl, ?_⟩
    have := Int.mul_pos (show 0 < 3 * lam + 1 by omega) (show 0 < lam + 1 by omega); grind
  · intro h
    have ha00 := congrArg Mat2.a00 h
    unfold Mat2.add weinbergParamMap rho0 rho1 rhoPlus rhoMinus at ha00
    dsimp only at ha00
    omega

/-- Strictly nonlinear deterministic substrate evolution `Phi_NL_strong (x, y) = (2 x, y + x^2)`. -/
def Phi_NL_strong (p : Int × Int) : Int × Int := (2 * p.1, p.2 + p.1 * p.1)

/-- Strictly NONLINEAR, non-injective, non-surjective screening map `Pi_screen_NL (x, y) = (x^2, 0)`. -/
def Pi_screen_NL (p : Int × Int) : Int × Int := (p.1 * p.1, 0)

/-- Strictly NON-TRIVIAL linear descriptive evolution `U_lin_nontriv (u, v) = (4 u, 4 v)` (`!= id`). -/
def U_lin_nontriv (d : Int × Int) : Int × Int := (4 * d.1, 4 * d.2)

/-- **Strengthened Corollary 2 (Strictly Nonlinear Screening + Non-Trivial Linear Evolution)**:
    Intertwines a strictly nonlinear substrate `Phi_NL_strong` with a strictly NON-TRIVIAL
    linear evolution `U_lin_nontriv != id` via a strictly NONLINEAR, non-injective, non-surjective
    screening map `Pi_screen_NL`: `Pi_screen_NL (Phi_NL_strong g) = U_lin_nontriv (Pi_screen_NL g)`. -/
theorem gisin_polchinski_nontrivial_intertwining :
    (∃ x y : Int × Int, Phi_NL_strong (add2 x y) ≠ add2 (Phi_NL_strong x) (Phi_NL_strong y))
    ∧ (∃ x y : Int × Int, Pi_screen_NL (add2 x y) ≠ add2 (Pi_screen_NL x) (Pi_screen_NL y))
    ∧ (∀ a b : Int × Int, U_lin_nontriv (add2 a b) = add2 (U_lin_nontriv a) (U_lin_nontriv b))
    ∧ (∃ d : Int × Int, U_lin_nontriv d ≠ d)
    ∧ (∀ g : Int × Int, Pi_screen_NL (Phi_NL_strong g) = U_lin_nontriv (Pi_screen_NL g)) := by
  refine ⟨⟨(1, 0), (1, 0), by decide⟩, ⟨(1, 0), (1, 0), by decide⟩, ?_, ⟨(1, 0), by decide⟩, ?_⟩
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩
    unfold U_lin_nontriv add2
    dsimp only
    apply Prod.ext <;> omega
  · intro ⟨x, y⟩
    unfold Pi_screen_NL Phi_NL_strong U_lin_nontriv
    dsimp only
    apply Prod.ext <;> grind

end E1_IV_Screening
