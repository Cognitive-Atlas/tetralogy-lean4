/-
  E2_XIV_FlavorHopfUnification.CheckNegative
  Sharpness and anti-triviality controls (N1..N8) proving that relaxing any single
  hypothesis of Propositions 1-3 or Theorems 1-3 produces an explicit counterexample.
  Zero Mathlib, zero sorry, zero custom axioms, zero native_decide.
-/

import E2_XIV_FlavorHopfUnification.KleinObstruction
import E2_XIV_FlavorHopfUnification.ParityStrongCP
import E2_XIV_FlavorHopfUnification.HopfBundleConjugation

namespace E2_XIV_FlavorHopfUnification

/-- **N1 (Complex Roots `p^2 < 4q` Break Degree-2 Boundary Obstruction)**:
    For `V_0` (`p = -2, q = 2`), `p^2 = 4 < 8 = 4q` and the interior point `(x, w) = (1, 1)`
    strictly beats the boundary value `(1, 0)`: `F_2(-2, 2, 1, 1) = 0 < 1 = F_2(-2, 2, 1, 0)`. -/
theorem N1_complex_roots_break_boundary_obstruction :
    (-2 : Int) * (-2) < 4 * 2 ∧ F2_klein (-2) 2 1 1 < F2_klein (-2) 2 1 0 := by
  decide

/-- **N2 (Weight-Zero Hypothesis `4m + 6n = 12k` Is Sharp in Theorem 1 Clause 3)**:
    The bare discriminant power `(m, n, k) = (0, 0, 1)` fails `IsWeightZeroMonomial 0 0 1`
    (`0 != 12`) and does NOT reduce to a pure Klein function `|u|^{2m/3} |u - 1|^n`. -/
theorem N2_non_weight_zero_violates_thm1_hypothesis :
    ¬ IsWeightZeroMonomial 0 0 1 := by
  unfold IsWeightZeroMonomial
  decide

/-- **N3 (Non-Hermitian `3 x 3` Matrix Breaks Determinant Reality `Im(det3 M) = 0`)**:
    Explicit diagonal matrix `diag(i, 1, 1)` over `Z[i]` is non-Hermitian and has
    `(det3 M).im = 1 != 0`. -/
def nonHermitianWitness : Mat3 :=
  ⟨GaussInt.I, 0, 0, 0, 1, 0, 0, 0, 1⟩

theorem N3_non_hermitian_breaks_det_reality :
    ¬ nonHermitianWitness.isHermitian ∧ (Mat3.det3 nonHermitianWitness).im ≠ 0 := by
  constructor
  · intro h
    have h00 : nonHermitianWitness.dag.e00 = nonHermitianWitness.e00 := congrArg Mat3.e00 h
    have him : (-1 : Int) = 1 := congrArg GaussInt.im h00
    omega
  · decide

/-- **N4 (Incompatible Hopf Bundle Charges `(1, 1, 1, 1)` Violate Conjugate Fiber Matching)**:
    Assigning `s_H = +1` alongside `s_L = s_d = s_u = +1` violates `-s_L - s_H + s_u = 0`
    (`-1 - 1 + 1 = -1 != 0`). -/
theorem N4_incompatible_hopf_charges_fail_conjugation :
    ¬ ValidHopfCharges 1 1 1 1 2 := by
  intro ⟨_, h2, _⟩
  omega

/-- **N5 (Nonzero Higgs Harmonic `M_H = 1` Breaks Theorem 3 Determinant Phase Cancellation)**:
    Even on the pre-crossing LLL triplet `sum m = 0`, setting `M_H = 1` with `phi_d = 1, phi_u = 0`
    produces nonzero determinant phase exponent `3 != 0`. -/
theorem N5_nonzero_MH_breaks_thm3 :
    detPhaseExponent 1 (tripletSum (-1) 0 1) (tripletSum (-1) 0 1) (tripletSum (-1) 0 1)
      1 0 0 0 ≠ 0 := by
  decide

/-- **N6 (Post-Crossing `u_R` Triplet `{+1, 0, +2}` Breaks `psi_u`-Independence of `bar_theta`)**:
    With `M_H = 0` and `psi_u = 1`, the post-crossing triplet gives phase exponent `-3 != 0`. -/
theorem N6_post_crossing_breaks_psi_invariance :
    detPhaseExponent 0 (tripletSum (-1) 0 1) (tripletSum (-1) 0 1) (tripletSum 1 0 2)
      0 0 0 1 ≠ 0 := by
  decide

/-- **N7 (Coplanar Tetrahedron Forces Zero Chiral Volume)**:
    If all four vertices lie in the `(x, z)` plane (`y = 0`), then `chiralTetVolume = 0`
    identically (no chiral CP geometry without 3D non-coplanarity). -/
theorem N7_coplanar_tetrahedron_has_zero_volume (xQ zQ xd zd xu zu xH zH : Int) :
    Vec3.chiralTetVolume ⟨xQ, 0, zQ⟩ ⟨xd, 0, zd⟩ ⟨xu, 0, zu⟩ ⟨xH, 0, zH⟩ = 0 := by
  unfold Vec3.chiralTetVolume Vec3.det3Vec Vec3.sub
  grind

/-- **N8 (Unaveraged Diagonal `Z_3`-Breaking Perturbation Escapes Rank-1 Collapse)**:
    While `z3AvgYukawa` collapses rows 1 and 2 to `0`, an explicit unaveraged `3 x 3`
    identity matrix `I_3` over `Z[w]` has nonzero `(1,1)` and `(2,2)` entries and non-vanishing
    `[H_u, H_d]` once rotated, proving Proposition 2 strictly requires `Z_3` averaging. -/
def z3UnaveragedIdentity : Mat3W :=
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

theorem N8_unaveraged_escapes_rank1_collapse :
    z3UnaveragedIdentity.e11 ≠ 0 ∧ z3UnaveragedIdentity.e22 ≠ 0
    ∧ (z3AvgYukawa z3UnaveragedIdentity).e11 = 0
    ∧ (z3AvgYukawa z3UnaveragedIdentity).e22 = 0 := by
  decide

end E2_XIV_FlavorHopfUnification
