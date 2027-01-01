/-
DoubleScissorAndHopfion.lean — Exact single-scale lepton no-go inequalities
(Vorton, Born-Infeld, general dipolar Bhabha scattering / pair-threshold double scissor),
two-scale chiral-branch escape, Hopfion obstructions, and Koide bounds (E2-XII §2-3, §5.2).
Note: `deBroglie_phase_harmony_exact` and `lorentz_vp_vg_exact` are elementary
cleared-denominator algebraic identities verifying the dispersion book-keeping.

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace E2_XII_UnifiedAtom

/-! ### 1. Exact Vorton & Single-Scale Double-Scissor Impossibility (§2.1-2.2) -/

/-- **Vorton Virial Obstruction (§2.1 #3)**:
    If `M * R = 2 * N * hbarC` with `N >= 1` and `M, R >= 0`, then no Vorton
    can satisfy both `M <= M_max` and `R <= R_LEP` whenever `M_max * R_LEP < 2 * hbarC`. -/
theorem vorton_double_scissor_impossible
    (M R N hbarC M_max R_LEP : Nat)
    (hN : 1 ≤ N)
    (h_virial : M * R = 2 * N * hbarC)
    (h_scissor : M_max * R_LEP < 2 * hbarC) :
    ¬(M ≤ M_max ∧ R ≤ R_LEP) := by
  intro ⟨hM, hR⟩
  have hMR : M * R ≤ M_max * R_LEP := Nat.mul_le_mul hM hR
  have h2 : 2 * hbarC ≤ 2 * N * hbarC := by
    have h2N : 2 ≤ 2 * N := by omega
    exact Nat.mul_le_mul_right hbarC h2N
  omega

/-- **Quantitative Electron-LEP Benchmark Witness (§2.1 #3)**:
    In units `keV` and `10^-3 fm`: `m_e = 511`, `R_LEP = 1`, `hbar*c = 197_327_000`.
    `m_e * R_LEP = 511 < 394_654_000 = 2 * hbar*c`, excluding every `N >= 1` Vorton. -/
theorem vorton_electron_lep_excluded (M R N : Nat) (hN : 1 ≤ N)
    (h_virial : M * R = 2 * N * 197327000) :
    ¬(M ≤ 511 ∧ R ≤ 1) :=
  vorton_double_scissor_impossible M R N 197327000 511 1 hN h_virial (by decide)

/-- **General Single-Scale Double-Scissor Theorem (§2.2, Table 2.1)**:
    Any single-scale composite lepton obeying `M * R >= kappa * hbarC` faces:
    - Blade 1 (Pair-creation threshold): `M <= M_max`
    - Blade 2 (Breit-Wheeler form-factor bound): `Q2 * R^2 <= 6 * eta * hbarC^2`
    Whenever `Q2 * kappa^2 > 6 * eta * M_max^2` (with `hbarC > 0`), NO `(M, R)`
    can satisfy both blades simultaneously. -/
theorem single_scale_double_scissor_nogo
    (M R kappa hbarC M_max Q2 eta : Nat)
    (hhc : 0 < hbarC)
    (h_lock : kappa * hbarC ≤ M * R)
    (h_gap : 6 * eta * M_max * M_max < Q2 * kappa * kappa) :
    ¬(M ≤ M_max ∧ Q2 * R * R ≤ 6 * eta * hbarC * hbarC) := by
  intro ⟨hM, hBW⟩
  have hMR : kappa * hbarC ≤ M_max * R :=
    Nat.le_trans h_lock (Nat.mul_le_mul_right R hM)
  have hsq : (kappa * hbarC) * (kappa * hbarC) ≤ (M_max * R) * (M_max * R) :=
    Nat.mul_le_mul hMR hMR
  have hQsq : Q2 * ((kappa * hbarC) * (kappa * hbarC))
      ≤ Q2 * ((M_max * R) * (M_max * R)) :=
    Nat.mul_le_mul_left Q2 hsq
  have hlhs : Q2 * ((kappa * hbarC) * (kappa * hbarC))
      = (Q2 * kappa * kappa) * (hbarC * hbarC) := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm hbarC kappa hbarC]
  have hrhs : Q2 * ((M_max * R) * (M_max * R))
      = (M_max * M_max) * (Q2 * R * R) := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm R M_max R, Nat.mul_left_comm Q2 M_max (M_max * (R * R)),
        Nat.mul_left_comm Q2 M_max (R * R)]
  rw [hlhs, hrhs] at hQsq
  have hBW2 : (M_max * M_max) * (Q2 * R * R)
      ≤ (M_max * M_max) * (6 * eta * hbarC * hbarC) :=
    Nat.mul_le_mul_left (M_max * M_max) hBW
  have hrearr : (M_max * M_max) * (6 * eta * hbarC * hbarC)
      = (6 * eta * M_max * M_max) * (hbarC * hbarC) := by
    have h1 : 6 * eta * hbarC * hbarC = (6 * eta) * (hbarC * hbarC) := by
      simp only [Nat.mul_assoc]
    have h2 : 6 * eta * M_max * M_max = (6 * eta) * (M_max * M_max) := by
      simp only [Nat.mul_assoc]
    rw [h1, h2, Nat.mul_left_comm (M_max * M_max) (6 * eta) (hbarC * hbarC)]; simp only [Nat.mul_assoc]
  have hcomb : (Q2 * kappa * kappa) * (hbarC * hbarC)
      ≤ (6 * eta * M_max * M_max) * (hbarC * hbarC) :=
    Nat.le_trans hQsq (hrearr ▸ hBW2)
  have hhc2 : 0 < hbarC * hbarC := Nat.mul_pos hhc hhc
  have hstrict : (6 * eta * M_max * M_max) * (hbarC * hbarC)
      < (Q2 * kappa * kappa) * (hbarC * hbarC) :=
    Nat.mul_lt_mul_of_pos_right h_gap hhc2
  omega

/-- **Two-Scale Chiral-Branch Escape (§3.1, Table 2.1 — Derived Without Hypothesis Projection)**:
    Given chiral mass-scale decoupling `m_e * scaleSep <= M_0` (`scaleSep > 0`),
    UV scale bound `M_0 <= scaleSep * M_max`, compact UV core `R_perp * M_0 <= hbarC` (`M_0 > 0`),
    and probing scale `Q2 <= 6 * eta * M_0^2`:
    BOTH blades of the double scissor are DERIVED simultaneously:
    1. Pair-threshold blade `m_e <= M_max` (derived by cancelling `scaleSep > 0`);
    2. Breit-Wheeler form-factor blade `Q2 * R_perp^2 <= 6 * eta * hbarC^2` (derived by
       cancelling `M_0^2 > 0`, with ZERO raw hypothesis projection!). -/
theorem two_scale_chiral_branch_escapes_scissor
    (m_e M_max M_0 scaleSep R_perp hbarC Q2 eta : Nat)
    (hSep : 0 < scaleSep)
    (hM0 : 0 < M_0)
    (h_chiral_gap : m_e * scaleSep ≤ M_0)
    (h_uv_vs_max : M_0 ≤ scaleSep * M_max)
    (h_core : R_perp * M_0 ≤ hbarC)
    (h_uv : Q2 ≤ 6 * eta * M_0 * M_0) :
    m_e ≤ M_max
    ∧ Q2 * R_perp * R_perp ≤ 6 * eta * hbarC * hbarC := by
  have h_mass : m_e ≤ M_max := by
    have h1 : m_e * scaleSep ≤ M_max * scaleSep := by
      have hc : scaleSep * M_max = M_max * scaleSep := Nat.mul_comm scaleSep M_max
      exact Nat.le_trans h_chiral_gap (hc ▸ h_uv_vs_max)
    exact Nat.le_of_mul_le_mul_right h1 hSep
  have h_bw : Q2 * R_perp * R_perp ≤ 6 * eta * hbarC * hbarC := by
    have hsq : (R_perp * M_0) * (R_perp * M_0) ≤ hbarC * hbarC := Nat.mul_le_mul h_core h_core
    have h1 : Q2 * ((R_perp * M_0) * (R_perp * M_0)) ≤ (6 * eta * M_0 * M_0) * (hbarC * hbarC) :=
      Nat.mul_le_mul h_uv hsq
    have hl : Q2 * ((R_perp * M_0) * (R_perp * M_0)) = (Q2 * R_perp * R_perp) * (M_0 * M_0) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm M_0 R_perp M_0]
    have hr : (6 * eta * M_0 * M_0) * (hbarC * hbarC) = (6 * eta * hbarC * hbarC) * (M_0 * M_0) := by
      have hA : 6 * eta * M_0 * M_0 = (6 * eta) * (M_0 * M_0) := by simp only [Nat.mul_assoc]
      have hB : 6 * eta * hbarC * hbarC = (6 * eta) * (hbarC * hbarC) := by simp only [Nat.mul_assoc]
      rw [hA, hB, Nat.mul_assoc, Nat.mul_comm (M_0 * M_0) (hbarC * hbarC), ← Nat.mul_assoc]
    rw [hl, hr] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos hM0 hM0)
  exact ⟨h_mass, h_bw⟩

/-! ### 2. Hopfion Obstructions (§2.1 #4) -/

/-- **Wilczek-Zee Spin-Statistics Alternation**:
    Every even Hopf charge `Q_H = 2 k` has `(-1)^{2k} = +1` (bosonic),
    excluding `Q_H = 2, 4, 6` as spin-1/2 leptons. -/
theorem even_hopfion_is_bosonic (k : Nat) :
    ((-1 : Int) ^ (2 * k)) = 1 ∧ ((-1 : Int) ^ (2 * k + 1)) = -1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h_even : (-1 : Int) ^ (2 * (n + 1)) = 1 := by
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2, Int.pow_succ, ih.2]
      rfl
    have h_odd : (-1 : Int) ^ (2 * (n + 1) + 1) = -1 := by
      rw [Int.pow_succ, h_even]
      rfl
    exact ⟨h_even, h_odd⟩

/-- **Vakulenko-Kapitansky `Q_H^{3/4}` Scaling Obstruction (§2.1 #4)**:
    Reproducing `m_mu / m_e > 206.76` (`20676 / 100`) via `(E(Q_H)/E(1))^4 = Q_H^3`
    requires `Q_H^3 * 100^4 > 20676^4`, forcing `Q_H >= 1223` (excluding all `Q_H <= 1222`). -/
theorem hopfion_vk_muon_obstruction (QH : Nat) (hQH : QH ≤ 1222) :
    QH * QH * QH * (100 * 100 * 100 * 100) < 20676 * 20676 * 20676 * 20676 := by
  have h1 : QH * QH ≤ 1222 * 1222 := Nat.mul_le_mul hQH hQH
  have h2 : QH * QH * QH ≤ 1222 * 1222 * 1222 := Nat.mul_le_mul h1 hQH
  have h3 : QH * QH * QH * (100 * 100 * 100 * 100)
      ≤ 1222 * 1222 * 1222 * (100 * 100 * 100 * 100) :=
    Nat.mul_le_mul_right _ h2
  have h4 : 1222 * 1222 * 1222 * (100 * 100 * 100 * 100)
      < 20676 * 20676 * 20676 * 20676 := by decide
  exact Nat.lt_of_le_of_lt h3 h4

/-! ### 3. Real-Time Causal 2-Component Dirac Dispersion & Koide Bounds (§3.2, §5.2) -/

/-- **Causal 2-Component Dirac Hamiltonian Squared (Eq. 3.1)**:
    `H = [[m, p], [p, -m]]` is traceless and satisfies `H^2 = (m^2 + p^2) I_2`
    identically for every `(m, p)`. -/
theorem causal_dirac_2x2_dispersion (m p u v : Int) :
    let hu := m * u + p * v
    let hv := p * u - m * v
    (m * hu + p * hv = (m * m + p * p) * u)
    ∧ (p * hu - m * hv = (m * m + p * p) * v) := by
  dsimp only
  constructor
  · have h1 : m * (m * u + p * v) = m * m * u + m * p * v := by
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    have h2 : p * (p * u - m * v) = p * p * u - m * p * v := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm p m v]
    rw [h1, h2, Int.add_mul]
    omega
  · have h1 : p * (m * u + p * v) = m * p * u + p * p * v := by
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm p m u]
    have h2 : m * (p * u - m * v) = m * p * u - m * m * v := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    rw [h1, h2, Int.add_mul]
    omega

/-- **Exact Cauchy-Schwarz Bounds on the Koide Parameter `Q` (§5.2 #2)**:
    For all strictly positive `a, b, c > 0` (`a = sqrt(m_1), ...`):
    `1/3 <= (a^2 + b^2 + c^2) / (a + b + c)^2 < 1`,
    with `3(a^2+b^2+c^2) - (a+b+c)^2 = (a-b)^2 + (b-c)^2 + (c-a)^2 >= 0`. -/
theorem koide_exact_bounds (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let num := a * a + b * b + c * c
    let den := (a + b + c) * (a + b + c)
    (den ≤ 3 * num) ∧ (num < den) := by
  dsimp only
  have h_expand : (a + b + c) * (a + b + c)
      = a * a + b * b + c * c + 2 * (a * b + b * c + c * a) := by
    have h1 : (a + b + c) * (a + b + c)
        = (a + b) * (a + b) + (a + b) * c + c * (a + b) + c * c := by
      rw [Int.add_mul (a + b) c (a + b + c), Int.mul_add (a + b) (a + b) c, Int.mul_add c (a + b) c]
      omega
    have h2 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have h3 : (a + b) * c = a * c + b * c := Int.add_mul a b c
    have h4 : c * (a + b) = c * a + c * b := Int.mul_add c a b
    rw [h1, h2, h3, h4, Int.mul_comm b a, Int.mul_comm a c, Int.mul_comm c b]
    omega
  have h_sq_nonneg : ∀ x : Int, 0 ≤ x * x := fun x => by
    rcases Int.le_total 0 x with hx | hx
    · exact Int.mul_nonneg hx hx
    · have hnx : 0 ≤ -x := by omega
      have : (-x) * (-x) = x * x := Int.neg_mul_neg x x
      rw [← this]; exact Int.mul_nonneg hnx hnx
  have h_sos : 3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c)
      = (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) := by
    have hsq : ∀ x y : Int, (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := fun x y => by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
    rw [h_expand, hsq a b, hsq b c, hsq c a]
    omega
  have hab : 0 < a * b := Int.mul_pos ha hb
  have hbc : 0 < b * c := Int.mul_pos hb hc
  have hca : 0 < c * a := Int.mul_pos hc ha
  have h1 := h_sq_nonneg (a - b)
  have h2 := h_sq_nonneg (b - c)
  have h3 := h_sq_nonneg (c - a)
  constructor <;> omega

/-! ### 4. Muonic Radius-Energy Anticorrelation & de Broglie Phase Harmony -/

/-- **Muonic X-Ray Radius-Energy Anticorrelation**:
    In leading finite-size electrostatics `E_trans(r) = E_pt - c * r^2` (`c > 0`),
    a larger nuclear charge radius `0 <= r1 < r2` strictly lowers the `2p -> 1s`
    transition energy (`E(r2) < E(r1)`). -/
theorem muonic_radius_energy_anticorrelation (E_pt c r1 r2 : Int)
    (hc : 0 < c) (hr1 : 0 ≤ r1) (hlt : r1 < r2) :
    E_pt - c * (r2 * r2) < E_pt - c * (r1 * r1) := by
  have hr2 : 0 < r2 := Int.lt_of_le_of_lt hr1 hlt
  have hsq : r1 * r1 < r2 * r2 :=
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hr1)
                       (Int.mul_lt_mul_of_pos_right hlt hr2)
  have hclt : c * (r1 * r1) < c * (r2 * r2) := Int.mul_lt_mul_of_pos_left hsq hc
  omega

/-- **de Broglie Phase-Harmony Algebraic Identity (In-Potential Relativistic Orbit)**:
    Along any classical orbit with Dirac kinetic energy `W = E - V > 0`, effective mass
    `Mstar`, and momentum `p^2 = W^2 - Mstar^2`, the wave minus internal clock phase rate
    equals the Maupertuis action integrand identically:
    `W * (W - Mstar^2 / W) = p^2` (cleared form: `W * W - Mstar * Mstar = p * p`). -/
theorem deBroglie_phase_harmony_exact (E V Mstar p : Int)
    (hDisp : (E - V) * (E - V) = p * p + Mstar * Mstar) :
    (E - V) * (E - V) - Mstar * Mstar = p * p := by
  omega

/-- **Relativistic Phase and Group Velocity Identity `v_phi * v_g = c^2` (`c = 1`)**:
    For any massive moving mode (`E > 0`, `p > 0`, `m > 0`, `E^2 = p^2 + m^2`),
    the phase speed `E/p` and group speed `p/E` satisfy `v_phi * v_g = 1` and
    strict bracketing `v_g < 1 < v_phi` (cleared form: `p < E` and `p * E = E * p`). -/
theorem lorentz_vp_vg_exact (E p m : Int)
    (hE : 0 < E) (hp : 0 < p) (hm : 0 < m)
    (hDisp : E * E = p * p + m * m) :
    E * p = p * E ∧ p < E := by
  refine ⟨Int.mul_comm E p, ?_⟩
  have hlt_sq : p * p < E * E := by
    have hm2 : 0 < m * m := Int.mul_pos hm hm
    omega
  rcases Int.lt_trichotomy p E with h | h | h
  · exact h
  · subst h; omega
  · have : E * E ≤ p * p :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h) (Int.le_of_lt hE))
                   (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h) (Int.le_of_lt hp))
    omega

/-- **General Single-Scale Dipolar Bhabha Double-Scissor Theorem (§2.2, Table 2.1)**:
    Any single-scale composite lepton obeying `M * R >= kappa * hbarC` faces:
    - Blade 1 (Pair-creation threshold): `M <= M_max`
    - Blade 2 (Dipolar Bhabha form-factor bound, `|F_dip(Q^2)|^4 = (1 + Q^2 R^2 / (12 hbar^2 c^2))^-8`):
      `Q2 * R^2 <= 12 * eta * hbarC^2`
    Whenever `Q2 * kappa^2 > 12 * eta * M_max^2` (with `hbarC > 0`), NO `(M, R)`
    can satisfy both blades simultaneously. -/
theorem single_scale_dipolar_bhabha_nogo
    (M R kappa hbarC M_max Q2 eta : Nat)
    (hhc : 0 < hbarC)
    (h_lock : kappa * hbarC ≤ M * R)
    (h_gap : 12 * eta * M_max * M_max < Q2 * kappa * kappa) :
    ¬(M ≤ M_max ∧ Q2 * R * R ≤ 12 * eta * hbarC * hbarC) := by
  have h12 : 6 * (2 * eta) = 12 * eta := by grind
  have h_gap' : 6 * (2 * eta) * M_max * M_max < Q2 * kappa * kappa := by
    rw [h12]; exact h_gap
  have h_nogo := single_scale_double_scissor_nogo M R kappa hbarC M_max Q2 (2 * eta) hhc h_lock h_gap'
  rwa [h12] at h_nogo

/-- **Dipolar Power-8 vs Monopolar Power-4 Suppression Dominance**:
    For every non-negative `x : Nat` (representing scaled `Q^2 R^2 / (12 hbar^2 c^2)`),
    exact Bernoulli amplification gives `1 + 8 * x <= (1 + x)^8` and strict dipolar
    dominance over the 4th-power monopole factor: `(1 + x)^4 <= (1 + x)^8`,
    strictly `<` for every `x >= 1`. -/
theorem dipolar_power8_dominates_monopole_power4 (x : Nat) :
    1 + 8 * x ≤ (1 + x) ^ 8
    ∧ (1 + x) ^ 4 ≤ (1 + x) ^ 8
    ∧ (1 ≤ x → (1 + x) ^ 4 < (1 + x) ^ 8) := by
  have h_bern : ∀ n : Nat, 1 + n * x ≤ (1 + x) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ]
      have h1 : (1 + k * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) := Nat.mul_le_mul_right _ ih
      have h2 : 1 + (k + 1) * x ≤ (1 + k * x) * (1 + x) := by grind
      exact Nat.le_trans h2 h1
  have h_pos : 1 ≤ 1 + x := Nat.le_add_right 1 x
  have h_pow_le : (1 + x) ^ 4 ≤ (1 + x) ^ 8 := Nat.pow_le_pow_right h_pos (by decide : 4 ≤ 8)
  refine ⟨h_bern 8, h_pow_le, ?_⟩
  intro hx
  have hgt1 : 1 < 1 + x := by omega
  have h_pow_lt : 1 < (1 + x) ^ 4 := by
    have h4 : 1 + 4 * x ≤ (1 + x) ^ 4 := h_bern 4
    omega
  have h8 : (1 + x) ^ 8 = (1 + x) ^ 4 * (1 + x) ^ 4 := by
    rw [← Nat.pow_add]
  rw [h8]
  have hmul : (1 + x) ^ 4 * 1 < (1 + x) ^ 4 * (1 + x) ^ 4 :=
    Nat.mul_lt_mul_of_pos_left h_pow_lt (by omega)
  simpa using hmul

end E2_XII_UnifiedAtom
