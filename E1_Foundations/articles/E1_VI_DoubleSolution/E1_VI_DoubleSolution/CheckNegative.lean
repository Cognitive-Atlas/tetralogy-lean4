/-
CheckNegative.lean — Anti-triviality and sharpness witnesses (N1-N3) for E1-VI.

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import E1_VI_DoubleSolution.PhaseHarmony
import E1_VI_DoubleSolution.TolmanVonLaue

namespace E1_VI_DoubleSolution

/-- **Negative Check N1 (Nonzero Stress `S_1 != 0` Breaks Inertial Momentum)**.
    With `S_1 = 1 != 0`, `P_boost != gamma M_sol v`, proving Tolman-von Laue
    pressure balance (`S_1 = 0`) is strictly necessary for exact inertial transport. -/
theorem N1_nonzero_stress_breaks_inertial_momentum :
    P_boost_num 5 3 5 10 1 ≠ 5 * 3 * (10 * 5 * 5) := by
  unfold P_boost_num
  omega

/-- **Negative Check N2 (Relativistic Soler Spinor-Boost Share Is Strictly Positive)**.
    At the Soler UV-stabilized benchmark (`E = 98.101`, `omega_0 Q = 83.839`,
    scaled by 1000: `M_sol = 98101`, `Q_m_clock = 83839`), the spinor-boost and
    interaction fraction is strictly positive (`14262 / 98101 ~ 14.54%`). -/
theorem N2_relativistic_soler_spinor_boost_share :
    0 < P_spinor_stress_num 5 3 5 98101 83839
    ∧ 14 * 98101 < 100 * (98101 - 83839)
    ∧ 100 * (98101 - 83839) < 15 * 98101 := by
  unfold P_spinor_stress_num
  omega

/-- **Negative Check N3 (Galilean `gamma = 1` Breaks Relativistic Dispersion)**.
    Setting `gNum = gDen = 1` at nonzero velocity `v = 1, c = 2, omega_0 = 1`
    violates `omega_dB^2 - c^2 k_dB^2 = omega_0^2` (`16 - 4 = 12 != 16`). -/
theorem N3_galilean_gamma_one_breaks_dispersion :
    let c : Int := 2
    let v : Int := 1
    let gNum : Int := 1
    let gDen : Int := 1
    let omega0 : Int := 1
    let wDB := gNum * omega0 * c * c
    let kDB := gNum * omega0 * v
    wDB * wDB - (c * c) * (kDB * kDB)
      ≠ (gDen * c * c * omega0) * (gDen * c * c * omega0) := by
  omega

end E1_VI_DoubleSolution
