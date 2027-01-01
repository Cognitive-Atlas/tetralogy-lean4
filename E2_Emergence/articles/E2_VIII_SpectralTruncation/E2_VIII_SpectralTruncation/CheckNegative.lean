/-
CheckNegative.lean — Sharpness and anti-triviality witnesses (N1-N3) for E2-VIII
(`E2_VIII_SpectralTruncation`).
-/

import E2_VIII_SpectralTruncation.IsoscalarMagneticZero

namespace E2_VIII_SpectralTruncation

/-- **N1 (Uncoupled Pure-`b` Component `c_a = 0` Kills Cranking Despite Non-Zero Path B)**:
    Proves that breaking `K = 0 <-> K = 1` isospin coupling (`c_a = 0`, pure `kappa = +2`)
    annihilates `ME_mag * ME_iso = 0` identically even though Path B magnetic coupling
    `pathB_mag3 = -sqrt(2)/3` is strictly non-zero. -/
theorem N1_zero_a_component_kills_isospin_coupling (c_b : Int) (hcb : c_b ≠ 0) :
    coupledK1_ME_mag3 0 c_b ≠ ZSqrt2.zero
    ∧ coupledK1_ME_iso 0 c_b = 0
    ∧ coupledK1_crankingProduct3 0 c_b = ZSqrt2.zero := by
  unfold coupledK1_crankingProduct3 coupledK1_ME_iso coupledK1_ME_mag3
  unfold ZSqrt2.scale ZSqrt2.add pathA_mag3 pathB_mag3 pathA_iso pathB_iso ZSqrt2.zero
  dsimp only
  refine ⟨?_, by omega, ?_⟩
  · intro h
    have hb := congrArg ZSqrt2.b h
    dsimp only at hb
    omega
  · apply ZSqrt2.ext <;> dsimp only <;> omega

/-- **N2 (Pure-`a` / `c_a != 0` Strictly Violates Static Zero at `O(Omega^1)`)**:
    Concrete witness `(c_a = 1, c_b = 1)` proving the `4x4` coupled `K = 1` product is
    `⟨2, 1⟩ != ⟨0, 0⟩` (directly refuting any naive `O(Omega^1) = 0` claim). -/
theorem N2_coupled_K1_witness_nonzero :
    coupledK1_crankingProduct3 1 1 = ⟨2, 1⟩
    ∧ coupledK1_crankingProduct3 1 1 ≠ ZSqrt2.zero := by
  decide

/-- **N3 (For `N_c = 5 != 3`, Non-Relativistic Factor `(N_c + 2)/N_c = 7/5 != 5/3`)**. -/
theorem N3_non3_Nc_changes_projection_factor :
    3 * (5 + 2) ≠ 5 * 5 := by
  omega

end E2_VIII_SpectralTruncation
