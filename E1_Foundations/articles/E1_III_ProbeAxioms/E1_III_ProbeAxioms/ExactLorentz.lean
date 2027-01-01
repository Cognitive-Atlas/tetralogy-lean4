/-
ExactLorentz.lean — Pure Lean 4 formalization of Propositions 1 and 3:
  1. Exact Lorentz interval invariance and boost reciprocity (Proposition 1).
  2. Exact relativistic velocity composition subluminal closure (Proposition 1).
  3. Exact probe forward-cone kinematics and Lorentz-covariant tachyon exclusion:
     E >= 0 in all subluminal inertial frames implies E^2 >= c^2 p^2 (Proposition 3 Lemma).

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace E1_III_ProbeAxioms

/-- Parametric embedded measurement probe satisfying axioms A1-A3 with ZERO global axioms:
    `E_pi > 0` (A1 finite nonzero energy), `|v_pi| <= c` (A2 finite causal speed `c > 0`),
    and `constitutiveScale > 0` (A3 strictly positive constitutive back-reaction coupling). -/
structure EmbeddedProbe where
  E_pi : Int
  c : Int
  v_pi : Int
  constitutiveScale : Int
  hA1 : 0 < E_pi
  hc : 0 < c
  hA2_lo : -c ≤ v_pi
  hA2_hi : v_pi ≤ c
  hA3 : 0 < constitutiveScale

/-- Concrete witness demonstrating joint consistency of A1-A3 (`E_pi = 1, c = 1, v_pi = 0, scale = 1`). -/
def canonicalProbe : EmbeddedProbe where
  E_pi := 1
  c := 1
  v_pi := 0
  constitutiveScale := 1
  hA1 := by omega
  hc := by omega
  hA2_lo := by omega
  hA2_hi := by omega
  hA3 := by omega

/-- Exact integer-parameterized subluminal Lorentz boost with cleared denominators.
    Represents `gamma = gNum / gDen` satisfying `gamma^2 * (1 - v^2 / c^2) = 1`,
    cleared as `gNum^2 * (c^2 - v^2) = gDen^2 * c^2`. -/
structure LorentzBoost where
  c : Int
  v : Int
  gNum : Int
  gDen : Int
  hc : 0 < c
  hv_lo : -c < v
  hv_hi : v < c
  hgNum : 0 < gNum
  hgDen : 0 < gDen
  h_gamma : gNum * gNum * (c * c - v * v) = gDen * gDen * c * c

/-- Boosted `c * t'` scaled by the positive factor `gDen * c`. -/
def boostCtScaled (B : LorentzBoost) (ct x : Int) : Int :=
  B.gNum * (B.c * ct - B.v * x)

/-- Boosted `x'` scaled by the positive factor `gDen * c`. -/
def boostXScaled (B : LorentzBoost) (ct x : Int) : Int :=
  B.gNum * (B.c * x - B.v * ct)

/-- Reciprocal (inverse) boost obtained by flipping `v -> -v` (Levy-Leblond reciprocity). -/
def LorentzBoost.inverse (B : LorentzBoost) : LorentzBoost where
  c := B.c
  v := -B.v
  gNum := B.gNum
  gDen := B.gDen
  hc := B.hc
  hv_lo := by have := B.hv_hi; omega
  hv_hi := by have := B.hv_lo; omega
  hgNum := B.hgNum
  hgDen := B.hgDen
  h_gamma := by
    have h := B.h_gamma
    grind

/-- **Proposition 1a (Exact Minkowski Interval Invariance)**.
    Under any subluminal Lorentz boost `B`, the quadratic form `(c t)^2 - x^2`
    is strictly preserved up to the positive common scaling factor `(gDen * c)^2`. -/
theorem lorentz_interval_invariant (B : LorentzBoost) (ct x : Int) :
    (boostCtScaled B ct x) * (boostCtScaled B ct x)
      - (boostXScaled B ct x) * (boostXScaled B ct x)
    = (B.gDen * B.c) * (B.gDen * B.c) * (ct * ct - x * x) := by
  unfold boostCtScaled boostXScaled
  have h := B.h_gamma
  grind

/-- **Proposition 1b (Boost Reciprocity / Exact Group Inverse)**.
    Applying the reciprocal boost `B.inverse` after `B` restores `(ct, x)`
    scaled by the positive factor `(gDen * c)^2`. -/
theorem boost_inverse_identity (B : LorentzBoost) (ct x : Int) :
    boostCtScaled B.inverse (boostCtScaled B ct x) (boostXScaled B ct x)
      = (B.gDen * B.c) * (B.gDen * B.c) * ct
    ∧ boostXScaled B.inverse (boostCtScaled B ct x) (boostXScaled B ct x)
      = (B.gDen * B.c) * (B.gDen * B.c) * x := by
  unfold boostCtScaled boostXScaled LorentzBoost.inverse
  dsimp only
  have h := B.h_gamma
  constructor <;> grind

/-- **Proposition 1c (Subluminal Relativistic Velocity Composition Closure)**.
    For any two subluminal velocities `|u| < c` and `|v| < c` (`c > 0`), the
    Einstein velocity composition `w = (u + v) / (1 + u v / c^2)` has strictly
    positive denominator `c^2 + u v > 0` and obeys `|w| < c`. -/
theorem velocity_composition_subluminal
    (c u v : Int) (hc : 0 < c)
    (hu_lo : -c < u) (hu_hi : u < c)
    (hv_lo : -c < v) (hv_hi : v < c) :
    0 < c * c + u * v
    ∧ -(c * (c * c + u * v)) < c * c * (u + v)
    ∧ c * c * (u + v) < c * (c * c + u * v) := by
  have h1 : 0 < c - u := by omega
  have h2 : 0 < c - v := by omega
  have h3 : 0 < c + u := by omega
  have h4 : 0 < c + v := by omega
  have h_pos_diff : 0 < (c - u) * (c - v) := Int.mul_pos h1 h2
  have h_pos_sum : 0 < (c + u) * (c + v) := Int.mul_pos h3 h4
  have h_den : 0 < c * c + u * v := by
    have hsum : 0 < (c - u) * (c - v) + (c + u) * (c + v) := Int.add_pos h_pos_diff h_pos_sum
    grind
  have h_hi : 0 < c * ((c - u) * (c - v)) := Int.mul_pos hc h_pos_diff
  have h_lo : 0 < c * ((c + u) * (c + v)) := Int.mul_pos hc h_pos_sum
  refine ⟨h_den, ?_, ?_⟩
  · grind
  · grind

/-- **Proposition 3(i) (Probe Forward-Cone Four-Momentum)**.
    Any physical probe obeying A1 (`E > 0`) and A2 (`|v| <= c`) with relativistic
    momentum `p` obeying `c^2 * p = E * v` lies inside the forward causal cone
    `E^2 >= c^2 p^2`. -/
theorem probe_forward_cone
    (c E p v : Int) (hc : 0 < c) (_hE : 0 < E)
    (hv_lo : -c ≤ v) (hv_hi : v ≤ c)
    (h_mom : c * c * p = E * v) :
    c * c * p * p ≤ E * E := by
  have h_cv : 0 ≤ (c - v) * (c + v) := Int.mul_nonneg (by omega) (by omega)
  have h_E2 : 0 ≤ E * E := Int.mul_nonneg (by omega) (by omega)
  have h_c2 : 0 < c * c := Int.mul_pos hc hc
  have h_prod : 0 ≤ E * E * ((c - v) * (c + v)) := Int.mul_nonneg h_E2 h_cv
  have h_scaled : 0 ≤ c * c * (E * E - c * c * p * p) := by
    have h_eq : c * c * (E * E - c * c * p * p) = E * E * ((c - v) * (c + v)) := by
      grind
    rw [h_eq]
    exact h_prod
  by_cases h : c * c * p * p ≤ E * E
  · exact h
  · have h_neg : E * E - c * c * p * p < 0 := by omega
    have h_lt : c * c * (E * E - c * c * p * p) < 0 := by
      have h_pos_neg : 0 < c * c * (-(E * E - c * c * p * p)) :=
        Int.mul_pos h_c2 (by omega)
      grind
    omega

/-- **Proposition 3 Lemma (Spectral Stability / Exact Tachyon Exclusion)**.
    Let a state carry energy-momentum `(E, p)` with `E >= 0` relative to the
    global vacuum minimum. If Lorentz-covariant energy positivity holds across
    all rational subluminal inertial boosts `v = vNum / vDen` (`|vNum| < c * vDen`),
    i.e., `E' = gamma * (E - v * p) >= 0` (cleared as `vDen * E - vNum * p >= 0`),
    then spacelike (tachyonic) four-momenta are strictly excluded: `E^2 >= c^2 p^2`. -/
theorem tachyon_exclusion_forward_cone
    (c E p : Int) (hc : 0 < c) (hE : 0 ≤ E)
    (h_cov : ∀ vNum vDen : Int,
      0 < vDen → -(c * vDen) < vNum → vNum < c * vDen →
      0 ≤ vDen * E - vNum * p) :
    c * c * p * p ≤ E * E := by
  by_cases hp_pos : 0 < p
  · -- Positive momentum branch: show E >= c * p by constructing v = (E + c p) / (2 p)
    by_cases h_ge : c * p ≤ E
    · have h1 : 0 ≤ E - c * p := by omega
      have hcp : 0 < c * p := Int.mul_pos hc hp_pos
      have h2 : 0 ≤ E + c * p := by omega
      have hprod : 0 ≤ (E - c * p) * (E + c * p) := Int.mul_nonneg h1 h2
      grind
    · have hlt : E < c * p := by omega
      have hvDen : 0 < 2 * p := by omega
      have hcp : 0 < c * p := Int.mul_pos hc hp_pos
      have hv_lo : -(c * (2 * p)) < E + c * p := by grind
      have hv_hi : E + c * p < c * (2 * p) := by grind
      have h_eval := h_cov (E + c * p) (2 * p) hvDen hv_lo hv_hi
      have h_neg : 0 < p * (c * p - E) := Int.mul_pos hp_pos (by omega)
      grind
  · by_cases hp_neg : p < 0
    · -- Negative momentum branch: show E >= -c * p by constructing v = (c p - E) / (-2 p)
      have hmp : 0 < -p := by omega
      by_cases h_ge : -(c * p) ≤ E
      · have h1 : 0 ≤ E + c * p := by omega
        have hcmp : 0 < c * (-p) := Int.mul_pos hc hmp
        have h2 : 0 ≤ E - c * p := by grind
        have hprod : 0 ≤ (E + c * p) * (E - c * p) := Int.mul_nonneg h1 h2
        grind
      · have hlt : E < -(c * p) := by omega
        have hvDen : 0 < -(2 * p) := by omega
        have hcmp : 0 < c * (-p) := Int.mul_pos hc hmp
        have hv_lo : -(c * (-(2 * p))) < c * p - E := by grind
        have hv_hi : c * p - E < c * (-(2 * p)) := by grind
        have h_eval := h_cov (c * p - E) (-(2 * p)) hvDen hv_lo hv_hi
        have h_neg : 0 < (-p) * (-(c * p) - E) := Int.mul_pos hmp (by omega)
        grind
    · -- Zero momentum branch: p = 0
      have hp0 : p = 0 := by omega
      subst hp0
      have hE2 : 0 ≤ E * E := Int.mul_nonneg hE hE
      grind

/-- **Proposition 3(i) Wired to `EmbeddedProbe` (A1-A2 Forward-Cone Causality)**:
    Any `EmbeddedProbe P` (carrying `P.E_pi > 0` from A1 and `-P.c <= P.v_pi <= P.c` from A2)
    with relativistic momentum `p` obeying `P.c^2 * p = P.E_pi * P.v_pi` lies strictly
    inside the forward causal cone `P.c^2 * p^2 <= P.E_pi^2`. -/
theorem embedded_probe_forward_cone
    (P : EmbeddedProbe) (p : Int) (h_mom : P.c * P.c * p = P.E_pi * P.v_pi) :
    P.c * P.c * p * p ≤ P.E_pi * P.E_pi :=
  probe_forward_cone P.c P.E_pi p P.v_pi P.hc P.hA1 P.hA2_lo P.hA2_hi h_mom

end E1_III_ProbeAxioms
