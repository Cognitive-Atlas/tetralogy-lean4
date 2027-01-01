/-
CheckNegative.lean — Anti-triviality and sharpness witnesses (N1-N3 + EFT escape).
Upgraded to a genuine 2-region causal net (`Region := Bool`, `spacelike u v := u != v`,
`Alg := M2 x M2`) with NON-VACUOUS microcausality!

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import E1_V_QGCategoryError.AQFTDiffObstruction
import E1_V_QGCategoryError.RegimeBifurcation

namespace E1_V_QGCategoryError

/-- Concrete `2 x 2` integer matrix algebra for non-abelian local observables. -/
structure M2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq

def M2.id : M2 := ⟨1, 0, 0, 1⟩

def M2.mul (X Y : M2) : M2 :=
  ⟨X.a00 * Y.a00 + X.a01 * Y.a10,
   X.a00 * Y.a01 + X.a01 * Y.a11,
   X.a10 * Y.a00 + X.a11 * Y.a10,
   X.a10 * Y.a01 + X.a11 * Y.a11⟩

private theorem M2.mul_id_left (X : M2) : M2.mul M2.id X = X := by
  cases X; unfold M2.mul M2.id; simp

private theorem M2.mul_id_right (X : M2) : M2.mul X M2.id = X := by
  cases X; unfold M2.mul M2.id; simp

def sigmaX : M2 := ⟨0, 1, 1, 0⟩
def sigmaZ : M2 := ⟨1, 0, 0, -1⟩

/-- Product observable algebra `M2 x M2` supporting two genuinely spacelike-separated local
    regions (`false` acts on slot 1 with identity on slot 2; `true` acts on slot 2 with
    identity on slot 1), giving NON-VACUOUS microcausality on distinct regions! -/
def mulPair (A B : M2 × M2) : M2 × M2 := (M2.mul A.1 B.1, M2.mul A.2 B.2)

def locFalseX : M2 × M2 := (sigmaX, M2.id)
def locFalseZ : M2 × M2 := (sigmaZ, M2.id)
def locTrueX  : M2 × M2 := (M2.id, sigmaX)

/-- Fixed-background 2-region causal observable net (`Region := Bool`, `spacelike u v := u != v`,
    `Diff := Unit`, trivial `move () u = u`):
      - Microcausality holds NON-VACUOUSLY between spacelike regions `false` and `true`;
      - Observables inside the same region (`locFalseX`, `locFalseZ`) do NOT commute;
      - Dropping active diffeomorphisms prevents spacelike self-mobility (`¬ move () u != u`). -/
def fixedBackgroundNet : LocalObservableNet where
  Alg := M2 × M2
  mul := mulPair
  Region := Bool
  spacelike := fun u v => u ≠ v
  loc := fun u A => match u with | false => A.2 = M2.id | true => A.1 = M2.id
  Diff := Unit
  move := fun _ u => u
  alpha := fun _ A => A
  h_cov := fun _ _ _ h => h
  h_micro := by
    intro U V A B hsp hU hV
    cases U <;> cases V
    · exact False.elim (hsp rfl)
    · dsimp only at hU hV
      unfold mulPair
      rw [hU, hV, M2.mul_id_right, M2.mul_id_left, M2.mul_id_left, M2.mul_id_right]
    · dsimp only at hU hV
      unfold mulPair
      rw [hU, hV, M2.mul_id_left, M2.mul_id_right, M2.mul_id_right, M2.mul_id_left]
    · exact False.elim (hsp rfl)

/-- **Fixed-Background EFT Escape Theorem (§3.3 / §9.1 Donoghue `O(hbar G)`)**:
    Wired onto the genuine 2-region causal net `fixedBackgroundNet` (`spacelike false true`
    inhabited, non-vacuous microcausality `mul locFalseX locTrueX = mul locTrueX locFalseX`):
    when active diffeomorphism invariance is dropped in favor of a fixed background metric,
    (i) spacelike self-movability fails constructively on `U = false`,
    (ii) `locFalseX` and `locFalseZ` are localized in `false` and invariant under `alpha`,
    (iii) `locFalseX` genuinely commutes with spacelike-separated `locTrueX`, yet
    (iv) `locFalseX` and `locFalseZ` strictly fail to commute inside `A(false)`, proving
    how fixed-background EFT escapes Theorem 1's center obstruction. -/
theorem eft_fixed_background_escape :
    fixedBackgroundNet.spacelike false true
    ∧ (¬ ∃ g : fixedBackgroundNet.Diff,
        fixedBackgroundNet.spacelike (fixedBackgroundNet.move g false) false)
    ∧ fixedBackgroundNet.loc false locFalseX
    ∧ fixedBackgroundNet.loc false locFalseZ
    ∧ (∀ g : fixedBackgroundNet.Diff, fixedBackgroundNet.alpha g locFalseX = locFalseX)
    ∧ fixedBackgroundNet.mul locFalseX locTrueX = fixedBackgroundNet.mul locTrueX locFalseX
    ∧ fixedBackgroundNet.mul locFalseX locFalseZ ≠ fixedBackgroundNet.mul locFalseZ locFalseX := by
  refine ⟨Bool.false_ne_true, fun ⟨_, hsp⟩ => hsp rfl, rfl, rfl, fun _ => rfl, ?_, ?_⟩
  · dsimp only [fixedBackgroundNet, mulPair, locFalseX, locTrueX]; decide
  · dsimp only [fixedBackgroundNet, mulPair, locFalseX, locFalseZ]; decide

/-- **Negative Check N1 (Fixed Background Allows Non-Central Invariant Observables)**.
    In the non-vacuous 2-region net `fixedBackgroundNet`, `locFalseX` is invariant yet fails
    to commute with co-localized `locFalseZ`, proving spacelike mobility in
    `aqft_diff_center_obstruction` is sharp. -/
theorem N1_fixed_background_allows_noncentral_observables :
    (∀ g : fixedBackgroundNet.Diff, fixedBackgroundNet.alpha g locFalseX = locFalseX)
    ∧ fixedBackgroundNet.mul locFalseX locFalseZ ≠ fixedBackgroundNet.mul locFalseZ locFalseX := by
  constructor
  · intro _; rfl
  · dsimp only [fixedBackgroundNet, mulPair, locFalseX, locFalseZ]; decide

/-- **Negative Check N2 (Identical Geometries Yield Zero Semiclassical Gap)**. -/
theorem N2_identical_metrics_zero_semiclassical_gap (w1 w2 g : Int) :
    (w1 + w2) * (w1 * (g * g) + w2 * (g * g))
      - (w1 * g + w2 * g) * (w1 * g + w2 * g) = 0 := by
  grind

/-- **Negative Check N3 (Breaking Exact Lorentz Dispersion Permits `xi != 0`)**. -/
theorem N3_broken_lorentz_permits_nonzero_xi :
    let c : Int := 1
    let E : Int := 1
    let p : Int := 0
    let m : Int := 0
    let E_P : Int := 1
    let xi : Int := 1
    E_P * (E * E - c * c * p * p - m * m * c * c * c * c) = xi * (E * E * E)
    ∧ xi ≠ 0 := by
  omega

end E1_V_QGCategoryError
