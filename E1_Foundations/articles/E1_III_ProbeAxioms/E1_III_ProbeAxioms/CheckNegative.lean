/-
CheckNegative.lean — Anti-triviality and sharpness witnesses (N1-N4).

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import E1_III_ProbeAxioms.ExactLorentz
import E1_III_ProbeAxioms.ToeplitzNonComm
import E1_III_ProbeAxioms.SyntaxLatticeAndCPT

namespace E1_III_ProbeAxioms

/-- Identity `3 x 3` matrix (uncompressed KvN projection `P = I_3`). -/
def I3 : Mat 3 := fun i j => if i = j then 1 else 0

/-- **Negative Check N1 (Uncompressed KvN Preserves Commutativity)**.
    Without nontrivial spectral truncation (`P = I_3`), compressing `A_obs` and `B_obs`
    preserves exact commutativity `[I A I, I B I] = 0`. -/
theorem N1_uncompressed_kvn_stays_commutative :
    let U_A := matMul3 (matMul3 I3 A_obs) I3
    let U_B := matMul3 (matMul3 I3 B_obs) I3
    matMul3 U_A U_B = matMul3 U_B U_A := by
  funext i j
  unfold matMul3 I3 A_obs B_obs matDiag vec3
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨2, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨2, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ => rfl
  | ⟨2, _⟩, ⟨1, _⟩ => rfl
  | ⟨2, _⟩, ⟨2, _⟩ => rfl

/-- **Negative Check N2 (Spacelike Tachyon Violates Boosted Energy Positivity)**.
    For the spacelike four-momentum `(E = 1, p = 2, c = 1)` (`E^2 - c^2 p^2 = -3 < 0`),
    the explicit subluminal boost `v = 3/4` sends the boosted energy strictly negative. -/
theorem N2_tachyon_fails_boosted_positivity :
    let c : Int := 1
    let E : Int := 1
    let p : Int := 2
    let vNum : Int := 3
    let vDen : Int := 4
    E * E < c * c * p * p
    ∧ 0 < vDen ∧ -(c * vDen) < vNum ∧ vNum < c * vDen
    ∧ vDen * E - vNum * p < 0 := by
  omega

/-- **Negative Check N3 (Naive `F -> -F` Without `kappa -> -kappa` Fails CPT Anticommutation)**.
    As cautioned in Proposition 6, flipping only `F -> -F` at fixed `kappa != 0`
    fails `sigma_1 H_{+kappa}[-F] sigma_1 = -H_{+kappa}[+F]`. -/
theorem N3_naive_profile_flip_fails_cpt :
    sigma1 (H_dirac 0 0 1 0 1 0 0)
    ≠ let r := H_dirac 0 0 1 1 0 0 0
      (-r.1, -r.2) := by
  decide

/-- **Negative Check N4 (Galilean Velocity Addition Violates Finite Speed Bound)**.
    For `c = 3` and subluminal speeds `u = 2, v = 2`, naive Galilean composition
    `u + v = 4 > c` breaks the speed bound, proving the relativistic denominator
    `1 + u v / c^2` is necessary for subluminal closure. -/
theorem N4_galilean_addition_breaks_speed_bound :
    let c : Int := 3
    let u : Int := 2
    let v : Int := 2
    (-c < u ∧ u < c) ∧ (-c < v ∧ v < c) ∧ c < u + v := by
  omega

end E1_III_ProbeAxioms
