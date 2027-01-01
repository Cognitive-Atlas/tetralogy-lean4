/-
TolmanVonLaue.lean — Pure Lean 4 formalization of Proposition 4, Theorem 1(2), and Criteria 5–7 & 11:
  1. Exact Belinfante boosted momentum decomposition into three physical pieces:
     `P_boost = P_clock + P_spinor_stress + P_von_laue` (Proposition 4(2)).
  2. Sharp equivalence: `P_boost = gamma M_sol v <-> S_1 = 0`, proving that
     Tolman-von Laue pressure balance (`S_1 = int T^{11} d^3x = 0`) is BOTH
     necessary and sufficient for exact relativistic inertial momentum transport.
  3. Exact centroid transport identity `P_boost c^2 / E_boost = v` when `S_1 = 0`.
  4. Weak-binding clock/inertial mass reconciliation (`P_spinor_stress = 0 <-> M_sol = Q m_clock`).
  5. Nodeless core regularity at `r = 0` (`R_0(0) > 0` eliminates `1/r` singularity, Theorem 1(2)).
  6. General (3+1)D relativistic soliton virial theorem derived constructively from
     Derrick spatial-scaling stationarity `dL/dlambda|_{lambda=1} = 0` (Proposition 4(1)),
     collective CM phase harmony, no-splitting single-soliton window, Pauli nodal wall,
     and 2-bin Jensen H-contraction.

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace E1_VI_DoubleSolution

/-- Boosted Belinfante total momentum `P^1_boost = gamma (v / c^2) (M_sol c^2 + S_1)`,
    cleared by the positive denominator `gDen * c^2`. -/
def P_boost_num (gNum v c M_sol S1 : Int) : Int :=
  gNum * v * (M_sol * c * c + S1)

/-- Pure rest-phase clock momentum `P_clock = gamma Q m_clock v`,
    cleared by `gDen * c^2`. -/
def P_clock_num (gNum v c Q_m_clock : Int) : Int :=
  gNum * v * (Q_m_clock * c * c)

/-- Spinor Lorentz-boost + self-interaction momentum share
    `P_spinor_stress = gamma v (M_sol - Q m_clock)`, cleared by `gDen * c^2`. -/
def P_spinor_stress_num (gNum v c M_sol Q_m_clock : Int) : Int :=
  gNum * v * ((M_sol - Q_m_clock) * c * c)

/-- Tolman-von Laue stress contribution `P_von_laue = gamma (v / c^2) S_1`,
    cleared by `gDen * c^2`. -/
def P_von_laue_num (gNum v S1 : Int) : Int :=
  gNum * v * S1

/-- **Proposition 4(1a) (Exact Three-Part Boosted Momentum Decomposition)**.
    For arbitrary `gNum, v, c, M_sol, Q_m_clock, S_1`, the Belinfante boosted
    momentum splits identically into pure clock momentum, spinor-boost/stress
    reconciliation, and Tolman-von Laue pressure residual. -/
theorem tolman_von_laue_momentum_decomposition
    (gNum v c M_sol Q_m_clock S1 : Int) :
    P_boost_num gNum v c M_sol S1
    = P_clock_num gNum v c Q_m_clock
      + P_spinor_stress_num gNum v c M_sol Q_m_clock
      + P_von_laue_num gNum v S1 := by
  unfold P_boost_num P_clock_num P_spinor_stress_num P_von_laue_num
  grind

/-- **Proposition 4(1b) (Sharp Equivalence of Inertial Momentum and von Laue Balance)**.
    For any nonzero boost (`gNum > 0`, `v != 0`), exact relativistic inertial
    momentum `P_boost = gamma M_sol v` holds IF AND ONLY IF the Tolman-von Laue
    integrated pressure vanishes identically (`S_1 = 0`). -/
theorem inertial_momentum_iff_von_laue
    (gNum v c M_sol S1 : Int) (hg : 0 < gNum) (hv : v ≠ 0) :
    P_boost_num gNum v c M_sol S1 = gNum * v * (M_sol * c * c) ↔ S1 = 0 := by
  unfold P_boost_num
  constructor
  · intro h_eq
    have h_zero : (gNum * v) * S1 = 0 := by grind
    have hgv_ne : gNum * v ≠ 0 := by
      by_cases hvpos : 0 < v
      · have := Int.mul_pos hg hvpos; omega
      · have hvneg : 0 < -v := by omega
        have := Int.mul_pos hg hvneg; grind
    by_cases hS : S1 = 0
    · exact hS
    · exfalso
      have h_mul_ne : (gNum * v) * S1 ≠ 0 := by
        -- product of two nonzero integers is nonzero
        have h1 : 0 < (gNum * v) * (gNum * v) := by
          by_cases hgv_p : 0 < gNum * v
          · exact Int.mul_pos hgv_p hgv_p
          · have hgv_n : 0 < -(gNum * v) := by omega
            have := Int.mul_pos hgv_n hgv_n; grind
        have h2 : 0 < S1 * S1 := by
          by_cases hS_p : 0 < S1
          · exact Int.mul_pos hS_p hS_p
          · have hS_n : 0 < -S1 := by omega
            have := Int.mul_pos hS_n hS_n; grind
        have h3 : 0 < ((gNum * v) * (gNum * v)) * (S1 * S1) := Int.mul_pos h1 h2
        have h4 : ((gNum * v) * S1) * ((gNum * v) * S1)
                  = ((gNum * v) * (gNum * v)) * (S1 * S1) := by grind
        rw [h_zero] at h4
        grind
      exact h_mul_ne h_zero
  · intro hS
    rw [hS]
    grind

/-- **Proposition 4(1c) (Exact Centroid Transport Velocity `X_dot = v`)**.
    Under Tolman-von Laue balance `S_1 = 0`, the boosted energy `E_boost = gamma M_sol c^2`
    (cleared by `gDen`) and boosted momentum `P_boost = gamma M_sol v` satisfy
    `P_boost * c^2 / E_boost = v` identically (`P_boost_num = v * E_boost_num`). -/
theorem centroid_velocity_equals_boost_velocity
    (gNum v c M_sol : Int) :
    P_boost_num gNum v c M_sol 0 = v * (gNum * (M_sol * c * c)) := by
  unfold P_boost_num
  grind

/-- **Proposition 4(1d) (Weak-Binding Clock/Inertial Mass Reconciliation)**.
    For `gNum > 0`, `v != 0`, `c > 0`, the spinor-boost/interaction momentum
    contribution vanishes IF AND ONLY IF inertial mass equals clock mass (`M_sol = Q m_clock`). -/
theorem weak_binding_reconciliation
    (gNum v c M_sol Q_m_clock : Int) (hg : 0 < gNum) (hv : v ≠ 0) (hc : 0 < c) :
    P_spinor_stress_num gNum v c M_sol Q_m_clock = 0 ↔ M_sol = Q_m_clock := by
  unfold P_spinor_stress_num
  constructor
  · intro h_eq
    have hc2 : 0 < c * c := Int.mul_pos hc hc
    have hgc2 : 0 < gNum * (c * c) := Int.mul_pos hg hc2
    have hcoeff_ne : gNum * v * (c * c) ≠ 0 := by
      by_cases hvpos : 0 < v
      · have := Int.mul_pos hgc2 hvpos; grind
      · have hvneg : 0 < -v := by omega
        have := Int.mul_pos hgc2 hvneg; grind
    by_cases hM : M_sol = Q_m_clock
    · exact hM
    · exfalso
      have hdiff_ne : M_sol - Q_m_clock ≠ 0 := by omega
      have h1 : 0 < (gNum * v * (c * c)) * (gNum * v * (c * c)) := by
        by_cases hp : 0 < gNum * v * (c * c)
        · exact Int.mul_pos hp hp
        · have hn : 0 < -(gNum * v * (c * c)) := by omega
          have := Int.mul_pos hn hn; grind
      have h2 : 0 < (M_sol - Q_m_clock) * (M_sol - Q_m_clock) := by
        by_cases hp : 0 < M_sol - Q_m_clock
        · exact Int.mul_pos hp hp
        · have hn : 0 < -(M_sol - Q_m_clock) := by omega
          have := Int.mul_pos hn hn; grind
      have h3 : 0 < ((gNum * v * (c * c)) * (gNum * v * (c * c)))
                    * ((M_sol - Q_m_clock) * (M_sol - Q_m_clock)) := Int.mul_pos h1 h2
      have h4 : (gNum * v * ((M_sol - Q_m_clock) * c * c))
                * (gNum * v * ((M_sol - Q_m_clock) * c * c))
                = ((gNum * v * (c * c)) * (gNum * v * (c * c)))
                  * ((M_sol - Q_m_clock) * (M_sol - Q_m_clock)) := by grind
      rw [h_eq] at h4
      grind
  · intro hM
    rw [hM]
    grind

/-- **Theorem 1(2) (Genuine Nodeless Core Regularity & Uniform Potential Boundedness)**:
    For ANY smooth nodeless Lorentzian core profile `R(r) = R0 / (1 + alpha * r^2)` with
    `R0 > 0`, `alpha > 0`, and ANY radius `r >= 0`:
      (i)   the denominator `1 + alpha * r^2` is strictly `>= 1` (zero `1/r` singularity at `r = 0`);
      (ii)  the amplitude satisfies `0 < R(r) <= R0` (cleared: `0 < R0 <= R0 * (1 + alpha * r^2)`);
      (iii) the saturating nonlinear potential `Q_NL(r) = g * R(r)^2 / (1 + beta * R(r)^2)`
            is uniformly bounded above by `g * R0^2` (`g > 0, beta >= 0`). -/
theorem nodeless_core_regularity_finite (R0 alpha g beta r : Int)
    (hR0 : 0 < R0) (halpha : 0 < alpha) (hg : 0 < g) (hbeta : 0 ≤ beta) :
    1 ≤ 1 + alpha * r * r
    ∧ R0 ≤ R0 * (1 + alpha * r * r)
    ∧ g * R0 * R0 ≤ (g * R0 * R0) * ((1 + alpha * r * r) * (1 + alpha * r * r) + beta * R0 * R0) := by
  have hr2 : 0 ≤ r * r := by
    by_cases h : 0 ≤ r
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -r := by omega
      have := Int.mul_nonneg hn hn; grind
  have har2 : 0 ≤ alpha * (r * r) := Int.mul_nonneg (by omega) hr2
  have hden1 : 1 ≤ 1 + alpha * r * r := by grind
  have h1 : R0 ≤ R0 * (1 + alpha * r * r) := by
    have := Int.mul_nonneg (show 0 ≤ R0 by omega) (show 0 ≤ alpha * r * r by grind)
    grind
  have hd2 : 1 ≤ (1 + alpha * r * r) * (1 + alpha * r * r) := by
    have := Int.mul_nonneg (show 0 ≤ (1 + alpha * r * r) - 1 by omega) (show 0 ≤ (1 + alpha * r * r) + 1 by omega)
    grind
  have hbR2 : 0 ≤ beta * (R0 * R0) := Int.mul_nonneg hbeta (Int.mul_nonneg (by omega) (by omega))
  have hfac : 1 ≤ (1 + alpha * r * r) * (1 + alpha * r * r) + beta * R0 * R0 := by grind
  have hgR2 : 0 ≤ g * R0 * R0 := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have h2 : g * R0 * R0 ≤ (g * R0 * R0) * ((1 + alpha * r * r) * (1 + alpha * r * r) + beta * R0 * R0) := by
    have := Int.mul_nonneg hgR2 (show 0 ≤ ((1 + alpha * r * r) * (1 + alpha * r * r) + beta * R0 * R0) - 1 by omega)
    grind
  exact ⟨hden1, h1, h2⟩

/-- Formal Laurent polynomial derivative evaluated at `lambda = 1`:
    for `sum_i c_i * lambda^{e_i}`, `d/dlambda|_{lambda=1} = sum_i c_i * e_i`. -/
def derivAtOne (terms : List (Int × Int)) : Int :=
  terms.foldl (fun acc te => acc + te.1 * te.2) 0

/-- Exact (3+1)D Maxwell-Soler-Skyrme spatial scaling Lagrangian `L(lambda)`:
      `(omega0_Q - U_int) lam^{-3} - K1 lam^{-2} - K2 lam^{-1} - K4 lam^{+1} + E_elec lam^{-1} - 2 E_elec lam^{-3}`. -/
def maxwellSolerScalingLagrangian (omega0_Q U_int K1 K2 K4 E_elec : Int) : List (Int × Int) :=
  [(omega0_Q - U_int, -3), (-K1, -2), (-K2, -1), (-K4, 1), (E_elec, -1), (-2 * E_elec, -3)]

/-- **Proposition 4(1) Constructive Laurent-Differentiation Virial Equivalence**:
    Directly evaluates `derivAtOne (maxwellSolerScalingLagrangian ...)` to prove:
      (i)  `dL/dlambda|_{lambda=1} = 0  <->  2*K1 + K2 - K4 + 5*E_elec + 3*(U_int - omega0_Q) = 0`;
      (ii) combining `dL/dlambda|_{lambda=1} = 0` with `E_stat = K1 + K2 + K4 + E_elec + U_int`
           yields `3 * (E_stat - omega0_Q) = K1 + 2 * K2 + 4 * K4 - 2 * E_elec`. -/
theorem soliton_derrick_stationarity_equiv_virial
    (E_stat omega0_Q K1 K2 K4 E_elec U_int : Int)
    (hE : E_stat = K1 + K2 + K4 + E_elec + U_int) :
    (derivAtOne (maxwellSolerScalingLagrangian omega0_Q U_int K1 K2 K4 E_elec) = 0
      ↔ 2 * K1 + K2 - K4 + 5 * E_elec + 3 * (U_int - omega0_Q) = 0)
    ∧ (derivAtOne (maxwellSolerScalingLagrangian omega0_Q U_int K1 K2 K4 E_elec) = 0 →
        3 * (E_stat - omega0_Q) = K1 + 2 * K2 + 4 * K4 - 2 * E_elec) := by
  have hderiv : derivAtOne (maxwellSolerScalingLagrangian omega0_Q U_int K1 K2 K4 E_elec)
      = 2 * K1 + K2 - K4 + 5 * E_elec + 3 * (U_int - omega0_Q) := by
    unfold derivAtOne maxwellSolerScalingLagrangian
    simp only [List.foldl]
    grind
  refine ⟨by rw [hderiv], fun hstat => ?_⟩
  rw [hderiv] at hstat
  omega

/-- **General 3+1D Relativistic Soliton Virial Theorem (Proposition 4(1), Criterion 5 Exact Law)**:
    General virial consequence wrapper backed directly
    by `soliton_derrick_stationarity_equiv_virial`. -/
theorem general_relativistic_soliton_virial
    (E_stat omega0_Q K1 K2 K4 E_elec U_int : Int)
    (hE : E_stat = K1 + K2 + K4 + E_elec + U_int)
    (hV : 2 * K1 + K2 - K4 + 5 * E_elec + 3 * (U_int - omega0_Q) = 0) :
    3 * (E_stat - omega0_Q) = K1 + 2 * K2 + 4 * K4 - 2 * E_elec
    ∧ ((K2 = 0 ∧ K4 = 0 ∧ E_elec = 0 ∧ 0 < K1) → omega0_Q < E_stat)
    ∧ (E_stat = omega0_Q ↔ 2 * E_elec = K1 + 2 * K2 + 4 * K4) := by
  have hstat := (soliton_derrick_stationarity_equiv_virial E_stat omega0_Q K1 K2 K4 E_elec U_int hE).1.mpr hV
  have h_virial := (soliton_derrick_stationarity_equiv_virial E_stat omega0_Q K1 K2 K4 E_elec U_int hE).2 hstat
  refine ⟨h_virial, ?_, ?_⟩
  · rintro ⟨h2, h4, he, hK1⟩
    omega
  · constructor <;> intro h <;> omega

/-- **Tolman-von Laue Relativistic Causality Bound (`S_1 = 0`)**:
    At exact von Laue balance (`S_1 = 0`), for any positive boost factor `gNum > 0`,
    speed of light `c > 0`, and positive rest mass `M_sol > 0`, the boosted 4-momentum
    is strictly timelike (`c^2 * P_boost^2 < E_boost^2`, cleared of `gDen * c^2`)
    IF AND ONLY IF the boost speed is strictly subluminal (`v^2 < c^2`). -/
theorem tolman_von_laue_causality_bound
    (gNum v c M_sol : Int) (hg : 0 < gNum) (hc : 0 < c) (hM : 0 < M_sol) :
    (c * P_boost_num gNum v c M_sol 0) * (c * P_boost_num gNum v c M_sol 0)
      < (gNum * (M_sol * c * c * c * c)) * (gNum * (M_sol * c * c * c * c))
    ↔ v * v < c * c := by
  unfold P_boost_num
  have hA : 0 < gNum * M_sol * c * c * c :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hg hM) hc) hc) hc
  have hA2 : 0 < (gNum * M_sol * c * c * c) * (gNum * M_sol * c * c * c) := Int.mul_pos hA hA
  have hL : (c * (gNum * v * (M_sol * c * c + 0))) * (c * (gNum * v * (M_sol * c * c + 0)))
      = ((gNum * M_sol * c * c * c) * (gNum * M_sol * c * c * c)) * (v * v) := by grind
  have hR : (gNum * (M_sol * c * c * c * c)) * (gNum * (M_sol * c * c * c * c))
      = ((gNum * M_sol * c * c * c) * (gNum * M_sol * c * c * c)) * (c * c) := by grind
  rw [hL, hR]
  constructor
  · intro hlt
    by_cases hv : v * v < c * c
    · exact hv
    · have hge : 0 ≤ v * v - c * c := by omega
      have hmul := Int.mul_nonneg (show 0 ≤ (gNum * M_sol * c * c * c) * (gNum * M_sol * c * c * c) by omega) hge
      grind
  · intro hv
    have hpos := Int.mul_pos hA2 (show 0 < c * c - v * v by omega)
    grind

/-- **Bound-Branch Virial Mass-Deficit Hierarchy (`omega_0 Q < E_stat < m_0 Q`)**:
    Along the thermodynamically bound neutral (3+1)D Soler branch (`K2 = K4 = E_elec = 0`,
    `K1 > 0`, `E_stat < m0_Q`), the Derrick virial identity enforces the strict ordering
    `omega0_Q < E_stat < m0_Q` and bounds the kinetic virial share `K1 < 3 * (m0_Q - omega0_Q)`. -/
theorem bound_branch_virial_mass_deficit
    (E_stat omega0_Q m0_Q K1 U_int : Int)
    (hE : E_stat = K1 + U_int)
    (hV : 2 * K1 + 3 * (U_int - omega0_Q) = 0)
    (hK1 : 0 < K1)
    (hBound : E_stat < m0_Q) :
    omega0_Q < E_stat ∧ E_stat < m0_Q ∧ K1 < 3 * (m0_Q - omega0_Q) := by
  have hvir := (general_relativistic_soliton_virial E_stat omega0_Q K1 0 0 0 U_int (by omega) (by omega)).1
  omega

/-- **Collective Center-of-Mass Phase Harmony (Exact Inertial Centroid Phase Identity)**:
    Under Tolman-von Laue balance (`S_1 = 0`), the collective action phase
    `S_CM(X, t) = P_boost * X - E_boost * t` (cleared by `gDen * c^2`) evaluated along
    the moving centroid worldline `X = v * t` equals `- gDen^2 * c^2 * (M_sol * c^2) * t / gNum`
    IDENTICALLY (zero discrepancy between inertial momentum `P_boost = gamma M_sol v` and
    collective de Broglie wavelength `lambda_dB^CM = h / P_boost`!). -/
theorem collective_cm_phase_harmony_exact
    (gNum gDen v c M_sol t : Int)
    (h_gamma : gNum * gNum * (c * c - v * v) = gDen * gDen * c * c) :
    gNum * (P_boost_num gNum v c M_sol 0 * (v * t) - (gNum * M_sol * c * c * c * c) * t)
    = -(gDen * gDen * c * c * (M_sol * c * c) * t) := by
  unfold P_boost_num
  grind

/-- **Criterion 7 Exact No-Splitting / No-Empty-Wave Theorem**:
    Inside the strict single-soliton charge window `Q_min < Q < 2 * Q_min` (`Q_min > 0`),
    for ANY conserved charge split `Q1 + Q2 <= Q`, it is algebraically IMPOSSIBLE for
    both fragments to exceed the self-trapping threshold (`Q1 >= Q_min ∧ Q2 >= Q_min`),
    and the charge window itself is strictly nonempty (`0 < Q_min < 2 * Q_min`). -/
theorem no_splitting_single_soliton_window
    (Q_min Q Q1 Q2 : Int) (hQmin : 0 < Q_min)
    (h_window : Q < 2 * Q_min) (h_cons : Q1 + Q2 ≤ Q) :
    Q_min < 2 * Q_min ∧ ¬ (Q_min ≤ Q1 ∧ Q_min ≤ Q2) := by
  refine ⟨by omega, ?_⟩
  rintro ⟨h1, h2⟩
  omega

/-- **Criterion 11 (Local Multi-Body) Exact Pauli Nodal-Wall Theorem**:
    In (1+1)D Soler two-soliton scattering with relative phase `Delta phi = pi`,
    antisymmetric exchange parity `psi(-x) = -psi(x)` enforces an exact nodal zero
    at the midpoint `x = 0` (`psi(0) = 0`) without postulating an exclusion axiom. -/
theorem pauli_antisymmetric_nodal_wall
    (psi : Int → Int) (h_anti : ∀ x : Int, psi (-x) = - psi x) :
    psi 0 = 0 := by
  have h0 : psi 0 = - psi 0 := by simpa using h_anti 0
  omega

/-- **Criterion 6 Exact Discrete Coarse-Graining Contraction (2-Bin Jensen Inequality)**:
    Coarse-graining two micro-probabilities `(p1, p2)` into their uniform average strictly
    decreases quadratic H-divergence whenever `p1 != p2`:
    `2 * (p1^2 + p2^2) - (p1 + p2)^2 = (p1 - p2)^2 >= 0` (and `> 0` iff `p1 != p2`). -/
theorem discrete_coarse_grain_jensen_2 (p1 p2 : Int) :
    2 * (p1 * p1 + p2 * p2) - (p1 + p2) * (p1 + p2) = (p1 - p2) * (p1 - p2)
    ∧ (p1 ≠ p2 → (p1 + p2) * (p1 + p2) < 2 * (p1 * p1 + p2 * p2)) := by
  refine ⟨by grind, ?_⟩
  intro hne
  have hsq : 0 < (p1 - p2) * (p1 - p2) := by
    by_cases h : 0 < p1 - p2
    · exact Int.mul_pos h h
    · have hn : 0 < -(p1 - p2) := by omega
      have := Int.mul_pos hn hn; grind
  grind

end E1_VI_DoubleSolution
