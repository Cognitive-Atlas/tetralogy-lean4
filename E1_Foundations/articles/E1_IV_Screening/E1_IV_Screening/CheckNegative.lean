/-
CheckNegative.lean — Anti-triviality and sharpness witnesses (N1-N5) for E1-IV.

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import E1_IV_Screening.ScreeningMap
import E1_IV_Screening.GisinPolchinskiSeparation

namespace E1_IV_Screening

/-- **Negative Check N1 (ANY Additive/Linear Map at `D_QM` Preserves Steering No-Signaling)**.
    For EVERY additive (linear) descriptive map `L : Mat2 -> Mat2`, Bob's post-evolution
    reduced states under Alice's `sigma_z` and `sigma_x` steering ensembles coincide identically
    (`L(rho0) + L(rho1) = L(rho+) + L(rho-)`), proving nonlinearity at `D_QM` is specifically
    what enables Gisin-Polchinski signaling (and confirming `weinbergParamMap 0` is safe). -/
theorem N1_linear_descriptive_map_preserves_no_signaling
    (L : Mat2 → Mat2) (hL_add : ∀ X Y : Mat2, L (Mat2.add X Y) = Mat2.add (L X) (L Y)) :
    Mat2.add (L rho0) (L rho1) = Mat2.add (L rhoPlus) (L rhoMinus) := by
  rw [← hL_add rho0 rho1, ← hL_add rhoPlus rhoMinus, steering_decompositions_identical_reduced_state]

/-- **Negative Check N2 (General Injective Additive Intertwiner Forces Additive Substrate)**:
    For ANY two types `G, D` with binary operations `addG, addD`, if an intertwiner `pi : G -> D`
    is BOTH injective and additive and intertwines `T` with an additive `U` (`pi (T g) = U (pi g)`),
    then `T` itself MUST be additive. Proves that non-injectivity or non-additivity of `Pi` is
    strictly necessary for Gisin-Polchinski separation (no `pi = id` restriction!). -/
theorem N2_injective_additive_intertwiner_forces_linearity
    {G D : Type} (addG : G → G → G) (addD : D → D → D)
    (pi : G → D) (T : G → G) (U : D → D)
    (hpi_inj : ∀ g1 g2, pi g1 = pi g2 → g1 = g2)
    (hpi_add : ∀ a b, pi (addG a b) = addD (pi a) (pi b))
    (hU_add : ∀ u v, U (addD u v) = addD (U u) (U v))
    (h_inter : ∀ g, pi (T g) = U (pi g)) :
    ∀ x y : G, T (addG x y) = addG (T x) (T y) := by
  intro x y
  apply hpi_inj
  rw [h_inter (addG x y), hpi_add x y, hU_add (pi x) (pi y), ← h_inter x, ← h_inter y, ← hpi_add (T x) (T y)]

/-- **Negative Check N3 (Product Amplitude IS Factorizable)**.
    Unlike `psiBell`, the separable amplitude `|00>` factors cleanly as `f a * g b`,
    confirming `non_factorizable_entangled_state` is non-vacuous. -/
theorem N3_product_state_is_factorizable :
    ∃ (f g : Fin 2 → Int),
      ∀ a b : Fin 2, (if a = ⟨0, by omega⟩ ∧ b = ⟨0, by omega⟩ then (1 : Int) else 0) = f a * g b := by
  refine ⟨fun a => if a = ⟨0, by omega⟩ then 1 else 0,
          fun b => if b = ⟨0, by omega⟩ then 1 else 0, ?_⟩
  intro a b
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl

/-- Non-unital amplitude-damping channel on diagonal `2x2` states: `diag(p1, p2) |-> diag(p1 + p2, 0)`. -/
def ampDampDiag (p : Int × Int) : Int × Int := (p.1 + p.2, 0)

/-- **Negative Check N4 (Non-Unital Amplitude Damping Strictly Purifies)**:
    `ampDampDiag` is trace-preserving (`Tr = p1 + p2`), strictly non-unital
    (`ampDampDiag (1, 1) = (2, 0) != (1, 1)`), and STRICTLY INCREASES purity on the
    maximally mixed state (`1^2 + 1^2 = 2 < 4 = 2^2 + 0^2`), proving that unitality in
    `bistochastic_unital_purity_contraction` / Theorem 1(iii) is strictly necessary. -/
theorem N4_non_unital_amplitude_damping_purifies :
    (∀ p : Int × Int, (ampDampDiag p).1 + (ampDampDiag p).2 = p.1 + p.2)
    ∧ ampDampDiag (1, 1) ≠ (1, 1)
    ∧ (1 : Int) * 1 + 1 * 1 < (ampDampDiag (1, 1)).1 * (ampDampDiag (1, 1)).1
        + (ampDampDiag (1, 1)).2 * (ampDampDiag (1, 1)).2 := by
  refine ⟨fun p => by unfold ampDampDiag; dsimp only; omega, by decide, by decide⟩

/-- Scaled (x2) Popescu-Rohrlich (PR-box) bipartite joint probabilities `P(a, b | x, y)`:
    equals `1` when `(a XOR b) = (x AND y)` and `0` otherwise. -/
def prBoxProb (x y a b : Bool) : Int :=
  if (a != b) == (x && y) then 1 else 0

/-- Correlation `E(x, y) = sum_{a,b} (-1)^(a XOR b) * P(a, b | x, y)` (scaled by 2). -/
def prCorr (x y : Bool) : Int :=
  prBoxProb x y false false + prBoxProb x y true true
  - prBoxProb x y false true - prBoxProb x y true false

/-- **Negative Check N5 (`PI ∧ ¬OI` Violates CHSH Without Signaling)**:
    The PR-box correlation table satisfies:
      (i)   exact normalization (`sum_{a,b} P(a,b|x,y) = 2`) for all settings `(x, y)`;
      (ii)  exact Parameter Independence / No-Signaling (Alice's marginal `sum_b P = 1`
            is independent of `y`, and Bob's marginal `sum_a P = 1` is independent of `x`);
      (iii) violation of Outcome Independence (`2 * P(0,0|0,0) = 2 != 1 = P_A(0|0) * P_B(0|0)`);
      (iv)  maximal CHSH violation `S_PR = 8 > 4 = 2 * 2` (i.e. `S = 4 > 2`).
    Confirms that Jarrett's Parameter Independence alone cannot enforce Bell's bound
    without Outcome Independence / determinism (`jarrett_bell_scope_prop4`). -/
theorem N5_pi_without_oi_violates_chsh_without_signaling :
    (∀ x y : Bool,
      prBoxProb x y false false + prBoxProb x y false true
      + prBoxProb x y true false + prBoxProb x y true true = 2)
    ∧ (∀ x a : Bool,
        prBoxProb x false a false + prBoxProb x false a true
        = prBoxProb x true a false + prBoxProb x true a true)
    ∧ (∀ y b : Bool,
        prBoxProb false y false b + prBoxProb false y true b
        = prBoxProb true y false b + prBoxProb true y true b)
    ∧ (2 * prBoxProb false false false false
        ≠ (prBoxProb false false false false + prBoxProb false false false true)
          * (prBoxProb false false false false + prBoxProb false false true false))
    ∧ (prCorr false false + prCorr false true + prCorr true false - prCorr true true > 4) := by
  decide

end E1_IV_Screening
