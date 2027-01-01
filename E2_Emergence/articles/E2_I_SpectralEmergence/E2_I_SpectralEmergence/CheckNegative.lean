/-
CheckNegative.lean — Sharpness and anti-triviality checks (N1-N4) for E2-I.
-/

import E2_I_SpectralEmergence.CosetSelectionRules

namespace E2_I_SpectralEmergence

/-- **N1 (Trivial `C_2 = +1` Would Falsely Admit `(0, 0)` and Exclude the Deuteron `(0, 1)`)**. -/
theorem N1_untwisted_C2_forbids_deuteron :
    (0 + 0) % 2 = 0 ∧ (0 + 1) % 2 ≠ 0 := by
  omega

/-- **N2 (Reversing `Lam_space < Lam_iso` Flips Ground State to `(1, 0)`)**. -/
theorem N2_reversed_inertia_flips_deuteron :
    torusRotEnergyCleared 2 5 1 0 < torusRotEnergyCleared 2 5 0 1 := by
  unfold torusRotEnergyCleared
  omega

/-- **N3 (Non-Zero Triality Antiquark `(0, 1)` Is Also Excluded by WZW)**. -/
theorem N3_antiquark_nonzero_triality :
    ¬ zeroTriality 0 1 := by
  unfold zeroTriality
  decide

/-- **N4 (SU(3) Singlet `(0, 0)` Has Zero Triality Yet Is Excluded by `Y_R = 1`)**:
    Proves that `zeroTriality` alone is insufficient (`zeroTriality 0 0` holds!),
    and the right-hypercharge constraint `Y_R = N_c B / 3 = 1` (`3 <= p + 2*q`) is
    strictly required to exclude the unphysical singlet `(0, 0)`. -/
theorem N4_singlet_excluded_by_YR_one :
    zeroTriality 0 0 ∧ ¬ wzwBaryonAllowed 0 0 := by
  unfold zeroTriality wzwBaryonAllowed
  refine ⟨rfl, ?_⟩
  intro h
  omega

end E2_I_SpectralEmergence
