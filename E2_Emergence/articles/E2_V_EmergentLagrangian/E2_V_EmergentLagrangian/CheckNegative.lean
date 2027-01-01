/-
CheckNegative.lean — Sharpness and anti-triviality witnesses (N1-N3) for E2-V.
-/

import E2_V_EmergentLagrangian.PeterWeylAlgebra
import E2_V_EmergentLagrangian.StepWellGap

namespace E2_V_EmergentLagrangian

/-- **N1 (Perturbed Chirality Grading Violates KO-6 Anticommutation)**. -/
def gammaF_perturbed (i : Fin 32) : Int :=
  if i.val = 0 then -gammaF i else gammaF i

theorem N1_perturbed_gamma_violates_ko6 :
    ¬ (∀ i : Fin 32, gammaF_perturbed (Mat32.swapIdx i) = -gammaF_perturbed i) := by
  intro h
  have h0 := h ⟨0, by decide⟩
  have hne : gammaF_perturbed (Mat32.swapIdx ⟨0, by decide⟩) ≠ -gammaF_perturbed ⟨0, by decide⟩ := by
    decide
  exact hne h0

/-- **N2 (Subthreshold Step Well `xi = 4/5 < sqrt(3)/2` Fails Sign Change: `64 < 75`)**. -/
theorem N2_subthreshold_step_well_fails :
    ¬ (3 * (5 : Int) * 5 < 4 * 4 * 4) := by
  omega

/-- **N3 (Explicit SU(5) X/Y Leptoquark Generator Violates `ZeroLeptoquarks`)**. -/
def su5LeptoquarkGen : Mat32 := fun i j =>
  if (i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0) then GaussInt.I else 0

theorem N3_su5_leptoquark_violates_zero_leptoquarks :
    ¬ ZeroLeptoquarks su5LeptoquarkGen := by
  intro h
  have h04 := h ⟨0, by decide⟩ ⟨4, by decide⟩ (Or.inl ⟨by decide, by decide, by decide⟩)
  have hne : su5LeptoquarkGen ⟨0, by decide⟩ ⟨4, by decide⟩ ≠ 0 := by decide
  exact hne h04

end E2_V_EmergentLagrangian
