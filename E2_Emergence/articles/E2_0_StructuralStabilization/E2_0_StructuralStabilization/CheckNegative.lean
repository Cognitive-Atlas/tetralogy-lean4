/-
CheckNegative.lean — Anti-triviality and sharpness witnesses (N1-N3) for E2-0.
-/

import E2_0_StructuralStabilization.DispersiveAndSoler1D
import E2_0_StructuralStabilization.SpectralTruncation

namespace E2_0_StructuralStabilization

/-- **N1 (Loosely Bound Soler Has Positive Core Mass — No Sign Reversal)**. -/
theorem N1_loosely_bound_no_sign_reversal :
    0 < solerCoreMass 10 7 := by
  unfold solerCoreMass
  omega

/-- **N2 (Exact Critical Threshold `omega = m/2` Gives `m_eff(0) = 0`)**. -/
theorem N2_exact_threshold_zero_core_mass :
    solerCoreMass 10 5 = 0 := by
  unfold solerCoreMass
  omega

/-- **N3 (Nonlinear vs Linear Witness Flows Strictly Diverge at `(1, 0)`)**. -/
theorem N3_nonlinear_linear_flows_differ_at_unit :
    F_NL_witness (1, 0) ≠ F_lin_witness (1, 0) := by
  decide

end E2_0_StructuralStabilization
