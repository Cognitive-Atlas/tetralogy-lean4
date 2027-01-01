/-
CheckNegative.lean — Anti-triviality and sharpness witnesses (N1-N3) for E2-II.
-/

import E2_II_EmergentChirality.WellVsKink

namespace E2_II_EmergentChirality

/-- **N1 (Odd Ising Kink Has Non-Zero Callias Index `-1`, Unlike Even Well `0`)**. -/
theorem N1_ising_kink_nonzero_index :
    calliasIndex2 (-1) 1 ≠ 0 := by
  unfold calliasIndex2
  omega

/-- **N2 (Above Threshold `omega > m/2`, No Effective Mass Sign Reversal Occurs)**. -/
theorem N2_above_threshold_positive_core_mass :
    0 < coreEffectiveMass 10 6 := by
  unfold coreEffectiveMass
  omega

/-- **N3 (Vanishing Anomaly Coupling `c_eff = 0` Gives Flat O(2) Circle with Zero Barrier)**. -/
theorem N3_zero_anomaly_zero_barrier (D0 : Int) :
    anomalyPotential 0 D0 (-1) - anomalyPotential 0 D0 1 = 0 := by
  unfold anomalyPotential
  grind

end E2_II_EmergentChirality
