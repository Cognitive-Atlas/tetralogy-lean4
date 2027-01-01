/-
PhaseHarmony.lean — Pure Lean 4 formalization of Proposition 3 and Theorem 1(1):
  1. Exact Lorentz-boosted internal soliton clock (`BoostedClock`).
  2. Exact Phase Harmony along the moving core worldline `x = v t`:
     `k_dB * (v t) - omega_dB * t = - (omega_0 / gamma) * t` identically
     without any ad hoc phase-concordance postulate (Proposition 3, Eq. 17).
  3. Exact de Broglie phase-group velocity product `v * v_phi = c^2`
     and strict superluminality `v_phi > c` for `0 < v < c`.
  4. Exact relativistic de Broglie dispersion `omega_dB^2 - c^2 k_dB^2 = omega_0^2`
     (Theorem 1(1)).
  5. Strict exponential localization decay rate `m_0^2 - omega_0^2 > 0`
     for bound solitons `0 < omega_0 < m_0` (Eq. 5).

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace E1_VI_DoubleSolution

/-- Exact integer-parameterized Lorentz-boosted stationary soliton clock.
    `gamma = gNum / gDen` satisfies `gNum^2 * (c^2 - v^2) = gDen^2 * c^2`. -/
structure BoostedClock where
  c : Int
  v : Int
  gNum : Int
  gDen : Int
  omega0 : Int
  hc : 0 < c
  hv_lo : -c < v
  hv_hi : v < c
  hgNum : 0 < gNum
  hgDen : 0 < gDen
  homega0 : 0 < omega0
  h_gamma : gNum * gNum * (c * c - v * v) = gDen * gDen * c * c

/-- Boosted phase wave angular frequency `omega_dB = gamma * omega_0`,
    cleared by the positive denominator `gDen * c^2`. -/
def omegaDBNum (B : BoostedClock) : Int :=
  B.gNum * B.omega0 * B.c * B.c

/-- Boosted de Broglie wavenumber `k_dB = gamma * omega_0 * v / c^2`,
    cleared by the positive denominator `gDen * c^2`. -/
def kDBNum (B : BoostedClock) : Int :=
  B.gNum * B.omega0 * B.v

/-- Boosted plane-wave phase `theta(x, t) = k_dB * x - omega_dB * t`,
    cleared by the positive denominator `gDen * c^2`. -/
def wavePhaseNum (B : BoostedClock) (x t : Int) : Int :=
  kDBNum B * x - omegaDBNum B * t

/-- **Proposition 3 Claim 2 (Exact Lorentzian Phase Harmony Theorem)**.
    Along the moving core worldline `x = v * t`, the phase of the boosted
    de Broglie wave coincides identically with the time-dilated internal clock
    phase `-(omega_0 / gamma) * t`.
    Cleared of `gNum * gDen * c^2`:
    `gNum * (k_dB_num * (v * t) - omega_dB_num * t) = - gDen^2 * c^2 * omega_0 * t`. -/
theorem exact_phase_harmony (B : BoostedClock) (t : Int) :
    B.gNum * wavePhaseNum B (B.v * t) t
    = -(B.gDen * B.gDen * B.c * B.c * B.omega0 * t) := by
  unfold wavePhaseNum kDBNum omegaDBNum
  have h := B.h_gamma
  grind

/-- **De Broglie Phase-Group Velocity Product (`v * v_phi = c^2`)**.
    With `v_phi = omega_dB / k_dB`, the exact cleared identity
    `v * omega_dB_num = c^2 * k_dB_num` holds identically. -/
theorem de_broglie_phase_group_velocity_product (B : BoostedClock) :
    B.v * omegaDBNum B = (B.c * B.c) * kDBNum B := by
  unfold omegaDBNum kDBNum
  grind

/-- **Superluminal Phase Velocity (`v_phi > c`) and Positive Wavenumber (`k_dB > 0`) for `0 < v < c`**.
    Whenever `0 < v < c`, `0 < k_dB` AND `c * k_dB < omega_dB` strictly (cleared form). -/
theorem phase_velocity_superluminal (B : BoostedClock) (hv_pos : 0 < B.v) :
    0 < kDBNum B ∧ B.c * kDBNum B < omegaDBNum B := by
  unfold omegaDBNum kDBNum
  have h1 : 0 < B.gNum * B.omega0 := Int.mul_pos B.hgNum B.homega0
  have hk : 0 < (B.gNum * B.omega0) * B.v := Int.mul_pos h1 hv_pos
  have h2 : 0 < B.c * (B.c - B.v) := Int.mul_pos B.hc (by have := B.hv_hi; omega)
  have h3 : 0 < (B.gNum * B.omega0) * (B.c * (B.c - B.v)) := Int.mul_pos h1 h2
  exact ⟨hk, by grind⟩

/-- **Theorem 1(1) (Exact Relativistic de Broglie Dispersion Relation)**.
    `omega_dB^2 - c^2 * k_dB^2 = omega_0^2` (cleared of `(gDen * c^2)^2`). -/
theorem de_broglie_relativistic_dispersion (B : BoostedClock) :
    omegaDBNum B * omegaDBNum B - (B.c * B.c) * (kDBNum B * kDBNum B)
    = (B.gDen * B.c * B.c * B.omega0) * (B.gDen * B.c * B.c * B.omega0) := by
  unfold omegaDBNum kDBNum
  have h := B.h_gamma
  grind

/-- **Equation 5 (Exponential Localization Gap for Bound Solitons)**.
    For any stationary bound soliton with `0 < omega_0 < m_0` (natural units),
    the spatial decay rate squared `kappa^2 = m_0^2 - omega_0^2` is strictly positive. -/
theorem bound_clock_mass_strictly_below_bare_mass
    (m0 omega0 : Int) (h_pos : 0 < omega0) (h_bound : omega0 < m0) :
    0 < m0 * m0 - omega0 * omega0 := by
  have h1 : 0 < m0 - omega0 := by omega
  have h2 : 0 < m0 + omega0 := by omega
  have h3 : 0 < (m0 - omega0) * (m0 + omega0) := Int.mul_pos h1 h2
  grind

/-- Concrete Pythagorean Lorentz-boosted clock witness (`v/c = 3/5`, `gamma = 5/4`). -/
def canonicalBoostedClock : BoostedClock where
  c := 5
  v := 3
  gNum := 5
  gDen := 4
  omega0 := 1
  hc := by omega
  hv_lo := by omega
  hv_hi := by omega
  hgNum := by omega
  hgDen := by omega
  homega0 := by omega
  h_gamma := by omega

end E1_VI_DoubleSolution
