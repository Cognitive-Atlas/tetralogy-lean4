/-
ShellMagicAndDiracSO.lean — Exact 3D harmonic oscillator shell formula (Eq. 3.5),
Goeppert-Mayer / Dirac intruder magic numbers {2, 8, 20, 28, 50, 82, 126, 184}
(Eq. 3.7b), exact relativistic (V - S) spin-orbit amplification (Eq. 4.2), exact
spin-orbit center-of-gravity conservation, and exact two-body center-of-mass
kinetic-energy decomposition for E2-XI.
Note: `beta2_Req_correction_exact` and `triaxial_saddle_lowering_and_barrier_preservation`
are elementary algebraic identities/inequalities accompanying the numerical 2D/3D HFB
calculations (which replace the retired empirical `-3/4 hbar omega_0` subtraction).

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace E2_XI_NuclearStructure

/-! ### 1. Exact 3D Harmonic Oscillator Shell Closures (§3.3, Eq. 3.5) -/

/-- Spin-doubled 3D isotropic harmonic oscillator shell degeneracy `(n+1)(n+2)`. -/
def hoShellDeg (n : Nat) : Nat :=
  (n + 1) * (n + 2)

/-- Cumulative HO occupancy up to major shell `N`: `sum_{n=0}^{N} (n+1)(n+2)`. -/
def hoCumulative : Nat → Nat
  | 0 => hoShellDeg 0
  | n + 1 => hoCumulative n + hoShellDeg (n + 1)

/-- **Inductive Closed Form (Eq. 3.5)**:
    For every `N : Nat`, `3 * hoCumulative N = (N + 1) * (N + 2) * (N + 3)`. -/
theorem ho_cumulative_closed_form (N : Nat) :
    3 * hoCumulative N = (N + 1) * (N + 2) * (N + 3) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [hoCumulative, hoShellDeg]
    rw [Nat.mul_add, ih]
    have h1 : (k + 1) * (k + 2) * (k + 3) + 3 * ((k + 2) * (k + 3))
        = (k + 4) * ((k + 2) * (k + 3)) := by
      have ha : (k + 1) * (k + 2) * (k + 3) = (k + 1) * ((k + 2) * (k + 3)) := Nat.mul_assoc _ _ _
      rw [ha, ← Nat.add_mul]
    have h2 : (k + 4) * ((k + 2) * (k + 3)) = (k + 2) * (k + 3) * (k + 4) := by
      rw [Nat.mul_comm]
    exact Eq.trans h1 h2

/-- **Exact Level-1 HO Closures (Eq. 3.5)**: `{2, 8, 20, 40, 70, 112, 168}`. -/
theorem ho_level1_closures :
    hoCumulative 0 = 2
    ∧ hoCumulative 1 = 8
    ∧ hoCumulative 2 = 20
    ∧ hoCumulative 3 = 40
    ∧ hoCumulative 4 = 70
    ∧ hoCumulative 5 = 112
    ∧ hoCumulative 6 = 168 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Exact Goeppert-Mayer / Dirac Spin-Orbit Intruder Magic Numbers (§3.3, Eq. 3.7b) -/

/-- Stretched intruder subshell (`j = N + 1/2`) degeneracy `2 j + 1 = 2 N + 2`. -/
def intruderDeg (N : Nat) : Nat :=
  2 * N + 2

/-- Shell closure formed by dropping the `j = N + 1/2` intruder from shell `N`
    down onto closed HO core `N - 1` (`N >= 3`). -/
def magicWithIntruder (N : Nat) : Nat :=
  hoCumulative (N - 1) + intruderDeg N

/-- **Exact Closed Form for All Spin-Orbit Magic Closures (`N >= 1`)**:
    `3 * magicWithIntruder N = N * (N + 1) * (N + 2) + 6 * (N + 1)`. -/
theorem magic_with_intruder_closed_form (N : Nat) (hN : 1 ≤ N) :
    3 * magicWithIntruder N = N * (N + 1) * (N + 2) + 6 * (N + 1) := by
  unfold magicWithIntruder intruderDeg
  rw [Nat.mul_add, ho_cumulative_closed_form (N - 1)]
  have h1 : N - 1 + 1 = N := by omega
  have h2 : N - 1 + 2 = N + 1 := by omega
  have h3 : N - 1 + 3 = N + 2 := by omega
  rw [h1, h2, h3]
  omega

/-- **Exact Generation of All 8 Physical & Superheavy Magic Numbers (Eq. 3.7b)**:
    `{2, 8, 20}` from HO cores + `{28, 50, 82, 126, 184}` from Dirac `j = N + 1/2`
    intruder shifts (`1f_7/2, 1g_9/2, 1h_11/2, 1i_13/2, 1j_15/2`) — zero axioms! -/
theorem all_eight_nuclear_magic_numbers :
    hoCumulative 0 = 2
    ∧ hoCumulative 1 = 8
    ∧ hoCumulative 2 = 20
    ∧ magicWithIntruder 3 = 28
    ∧ magicWithIntruder 4 = 50
    ∧ magicWithIntruder 5 = 82
    ∧ magicWithIntruder 6 = 126
    ∧ magicWithIntruder 7 = 184 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Exact Relativistic Dirac `(V - S)` Spin-Orbit Amplification (§4.2, Eq. 4.2) -/

def absInt (x : Int) : Int :=
  if x ≥ 0 then x else -x

/-- **Relativistic Dirac `(V - S)` Spin-Orbit Amplification Theorem (§4.2, Eq. 4.2)**:
    In every relativistic scalar-vector nuclear mean field with attractive scalar
    potential `S < 0`, repulsive vector potential `V > 0`, nucleon mass `M_N > 0`,
    and positive Dirac effective denominator `D_eff = 2 M_N + S - V > 0`:
    1. Constructive `(V - S)` strictly exceeds destructive central `|V + S|`;
    2. Effective denominator shrinks strictly: `D_eff^2 < (2 M_N)^2`;
    3. Cleared-denominator amplification holds strictly:
       `(V - S) * (2 M_N)^2 > |V + S| * D_eff^2` (proving `kappa_Dirac > kappa_NR`). -/
theorem relativistic_dirac_so_strict_amplification
    (MN S V : Int) (hMN : 0 < MN) (hS : S < 0) (hV : 0 < V)
    (hDeff : 0 < 2 * MN + S - V) :
    absInt (V + S) < V - S
    ∧ (2 * MN + S - V) * (2 * MN + S - V) < (2 * MN) * (2 * MN)
    ∧ absInt (V + S) * ((2 * MN + S - V) * (2 * MN + S - V))
        < (V - S) * ((2 * MN) * (2 * MN)) := by
  have h1 : absInt (V + S) < V - S := by
    unfold absInt; split <;> omega
  have hDeff_lt : 2 * MN + S - V < 2 * MN := by omega
  have h2 : (2 * MN + S - V) * (2 * MN + S - V) < (2 * MN) * (2 * MN) := by
    have ha : (2 * MN + S - V) * (2 * MN + S - V) < (2 * MN + S - V) * (2 * MN) :=
      Int.mul_lt_mul_of_pos_left hDeff_lt hDeff
    have hb : (2 * MN + S - V) * (2 * MN) < (2 * MN) * (2 * MN) :=
      Int.mul_lt_mul_of_pos_right hDeff_lt (by omega)
    exact Int.lt_trans ha hb
  have h3 : absInt (V + S) * ((2 * MN + S - V) * (2 * MN + S - V))
      < (V - S) * ((2 * MN) * (2 * MN)) := by
    have hD2pos : 0 < (2 * MN + S - V) * (2 * MN + S - V) := Int.mul_pos hDeff hDeff
    have hVSpos : 0 < V - S := by omega
    have hstep1 : absInt (V + S) * ((2 * MN + S - V) * (2 * MN + S - V))
        < (V - S) * ((2 * MN + S - V) * (2 * MN + S - V)) :=
      Int.mul_lt_mul_of_pos_right h1 hD2pos
    have hstep2 : (V - S) * ((2 * MN + S - V) * (2 * MN + S - V))
        < (V - S) * ((2 * MN) * (2 * MN)) :=
      Int.mul_lt_mul_of_pos_left h2 hVSpos
    exact Int.lt_trans hstep1 hstep2
  exact ⟨h1, h2, h3⟩

/-- **Exact Spin-Orbit Center-of-Gravity Conservation & Doublet Splitting**:
    For every orbital angular momentum `l >= 1`, the spin-orbit expectation values
    (scaled by 2) are `+l` for `j = l + 1/2` (degeneracy `2 l + 2`) and `-(l + 1)`
    for `j = l - 1/2` (degeneracy `2 l`):
    - Exact degeneracy-weighted average vanishes identically:
      `(2 l + 2) * l + (2 l) * (-(l + 1)) = 0`;
    - Exact doublet splitting equals `2 l + 1` (in units of `1/2`). -/
theorem spin_orbit_center_of_gravity_exact (l : Int) :
    (2 * l + 2) * l + (2 * l) * (-(l + 1)) = 0
    ∧ l - (-(l + 1)) = 2 * l + 1 := by
  constructor
  · have h1 : (2 * l + 2) * l = 2 * (l * l) + 2 * l := by
      rw [Int.add_mul, Int.mul_assoc]
    have h2 : (2 * l) * (-(l + 1)) = -(2 * (l * l) + 2 * l) := by
      rw [Int.mul_neg, Int.mul_add, Int.mul_one, Int.mul_assoc]
    rw [h1, h2]
    omega
  · omega

/-! ### 4. Concrete `^208Pb` Amplification & Exact Schmidt Magnetic Limits with Parity `(-1)^l` -/

/-- Quantitative `^208Pb` central mean-field witness (`M_N = 939, S = -367, V = 301 MeV`):
    Dirac `(V - S) = 668` vs central `|V + S| = 66` amplifies spin-orbit by strictly `> 20x`. -/
theorem pb208_relativistic_so_amplification_exceeds_20x :
    20 * absInt (301 + (-367)) * ((2 * 939 + (-367) - 301) * (2 * 939 + (-367) - 301))
      < (301 - (-367)) * ((2 * 939) * (2 * 939)) := by
  decide

/-- Orbital parity `(-1)^l` (`+1` for even `l`, `-1` for odd `l`). -/
def orbitalParity (l : Nat) : Int :=
  if l % 2 = 0 then 1 else -1

/-- Exact Schmidt magnetic moment (scaled by `2`) for stretched orbital `j = l + 1/2`:
    `2 * mu_Schmidt(j = l + 1/2) = 2 * l * g_l + g_s` (with `g_l = 1` proton, `g_l = 0` neutron). -/
def schmidtStretched2 (l : Nat) (g_l g_s : Int) : Int :=
  2 * (l : Int) * g_l + g_s

/-- Exact Schmidt magnetic moment (scaled by `2 * (2l + 1)`) for anti-aligned orbital `j = l - 1/2`:
    `2 * (2l + 1) * mu_Schmidt(j = l - 1/2) = (2l - 1) * (2 * (l + 1) * g_l - g_s)`. -/
def schmidtAntiAlignedCleared (l : Nat) (g_l g_s : Int) : Int :=
  (2 * (l : Int) - 1) * (2 * ((l : Int) + 1) * g_l - g_s)

/-- **Exact Schmidt Limit & Orbital Parity Verification (`1i_{11/2}`, `1h_{11/2}`, `1i_{13/2}`, `1j_{15/2}`)**:
    1. `1i_{11/2}` has `l = 6` (`j = l - 1/2 = 11/2`), so parity is POSITIVE (`(-1)^6 = +1`, NOT `-1`!).
    2. Stretched intruders: `1h_{11/2}` (`l = 5`, parity `-1`), `1i_{13/2}` (`l = 6`, parity `+1`),
       `1j_{15/2}` (`l = 7`, parity `-1`).
    3. For a neutron (`g_l = 0`), `mu_Schmidt(j = l + 1/2) = g_s / 2` is independent of `l`,
       whereas for a proton (`g_l = 1`), it grows linearly as `l + g_s / 2`! -/
theorem schmidt_limits_and_orbital_parities (l : Nat) (g_s : Int) :
    orbitalParity 6 = 1
    ∧ orbitalParity 5 = -1
    ∧ orbitalParity 7 = -1
    ∧ schmidtStretched2 l 0 g_s = g_s
    ∧ schmidtStretched2 l 1 g_s = 2 * (l : Int) + g_s
    ∧ schmidtAntiAlignedCleared 6 0 g_s = -11 * g_s
    ∧ schmidtAntiAlignedCleared 6 1 g_s = 11 * (14 - g_s) := by
  unfold orbitalParity schmidtStretched2 schmidtAntiAlignedCleared
  refine ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩

/-! ### 5. Exact Deformation, TRK Dipole, Tensor, Rotational & Polarization Identities -/

/-- **Exact `beta2` `R_eq^2 = (5/3)<r^2>` Correction Identity**:
    Cleared-denominator comparison between the exact Bohr-Mottelson factor
    `beta2_exact = C * Q20 / (5 * A * r2)` and the legacy factor `beta2_legacy = C * Q20 / (3 * A * r2)`
    proves `5 * beta2_exact = 3 * beta2_legacy` identically (removing the `5/3` inflation). -/
theorem beta2_Req_correction_exact (C Q20 A r2 b_ex b_leg : Int)
    (h_ex  : 5 * A * r2 * b_ex  = C * Q20)
    (h_leg : 3 * A * r2 * b_leg = C * Q20)
    (hAr   : A * r2 ≠ 0) :
    5 * b_ex = 3 * b_leg := by
  have h1 : (A * r2) * (5 * b_ex) = (A * r2) * (3 * b_leg) := by
    have ha : (A * r2) * (5 * b_ex) = 5 * A * r2 * b_ex := by grind
    have hb : (A * r2) * (3 * b_leg) = 3 * A * r2 * b_leg := by grind
    rw [ha, hb, h_ex, h_leg]
  exact Int.eq_of_mul_eq_mul_left hAr h1

/-- **Two-Species Isovector Dipole TRK Center-of-Mass Invariance**:
    With `A = N + Z`, the mass-weighted isovector dipole `A * D_IV = N * sum_p - Z * sum_n`
    is strictly invariant under every uniform spatial translation `x -> x + a`. -/
theorem trk_two_species_cm_identity (N Z sum_p sum_n a : Int) :
    N * (sum_p + Z * a) - Z * (sum_n + N * a) = N * sum_p - Z * sum_n := by
  grind

/-- **Spin-Triplet Tensor Operator `S_12` Characteristic Polynomial**:
    The reduced `2 x 2` triplet tensor matrix `K = [[0, sqrt(2)], [sqrt(2), 1]]`
    has exact trace `1`, determinant `-2`, and characteristic polynomial
    `lambda^2 - tr * lambda + det = (lambda - 2)(lambda + 1)` with exact roots `2` and `-1`. -/
theorem tensor_K_S12_charpoly (lam : Int) :
    lam * lam - 1 * lam + (-2) = (lam - 2) * (lam + 1)
    ∧ ((lam - 2) * (lam + 1) = 0 ↔ lam = 2 ∨ lam = -1) := by
  constructor
  · grind
  · constructor
    · intro h
      rcases Int.mul_eq_zero.mp h with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · rintro (rfl | rfl) <;> decide

/-- **Stretched Ideal Rigid-Rotor Energy Ratios (`E(J) = A * J * (J + 1)`)**:
    Proves exact yrast band ratios `R_{4/2} = 10/3`, `R_{6/2} = 7`, and `R_{8/2} = 12`. -/
theorem stretched_E2_rotor_ratios (A : Int) :
    let E2 := A * (2 * 3)
    let E4 := A * (4 * 5)
    let E6 := A * (6 * 7)
    let E8 := A * (8 * 9)
    3 * E4 = 10 * E2 ∧ E6 = 7 * E2 ∧ E8 = 12 * E2 := by
  dsimp only
  refine ⟨by omega, by omega, by omega⟩

/-- **Exact `K = 1/2` Decoupling Degeneracy at `a = +1` (`s_{1/2}` Orbit)**:
    Scaled by `4` to stay exact in `Int` (`E4(J2, a) = J2*(J2+2) + 2*a*sign*(J2+1)` where
    `J2 = 2*J` and `sign = (-1)^{(J2+1)/2}`): at `a = +1`, `E4(3/2) = E4(5/2) = 23` identically! -/
def kHalfBandE4 (J2 : Int) (sign : Int) (a : Int) : Int :=
  J2 * (J2 + 2) + 2 * a * sign * (J2 + 1)

theorem s12_decoupling_R2_degeneracy :
    kHalfBandE4 1 (-1) 1 = -1
    ∧ kHalfBandE4 3 1 1 = 23
    ∧ kHalfBandE4 5 (-1) 1 = 23
    ∧ kHalfBandE4 3 1 1 = kHalfBandE4 5 (-1) 1
    ∧ kHalfBandE4 7 1 1 = 79 := by
  decide

/-- **Dyson Thouless-Valatin Covariant Inertia Boost**:
    Given `I_cr > 0`, `lam >= 0`, positive denominator `den = scale - lam * I_cr > 0`,
    and Dyson equation `I_TV * den = scale * I_cr`:
    1. `lam = 0 <-> I_TV = I_cr` (zero time-odd vector field recovers Inglis-Belyaev);
    2. `lam > 0 -> I_cr < I_TV` strictly (covariant time-odd coupling always raises inertia). -/
theorem dyson_thouless_valatin_boost (I_cr I_TV lam scale : Int)
    (hI : 0 < I_cr) (hScale : 0 < scale) (hDen : 0 < scale - lam * I_cr)
    (hDyson : I_TV * (scale - lam * I_cr) = scale * I_cr) :
    (lam = 0 → I_TV = I_cr)
    ∧ (0 < lam → I_cr < I_TV) := by
  constructor
  · intro hl
    subst hl
    have h1 : I_TV * scale = I_cr * scale := by
      have : scale * I_cr = I_cr * scale := Int.mul_comm scale I_cr
      grind
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hScale) h1
  · intro hl
    have hpos : 0 < lam * I_cr * I_cr := Int.mul_pos (Int.mul_pos hl hI) hI
    have hlt : I_cr * (scale - lam * I_cr) < I_TV * (scale - lam * I_cr) := by
      rw [hDyson]
      have hdiff : scale * I_cr - I_cr * (scale - lam * I_cr) = lam * I_cr * I_cr := by grind
      omega
    exact Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt hDen)

/-- **Arima-Horie RPA Spin-Polarization Quenching Bounds**:
    In cleared-denominator form `(scale + chi) * g_eff = scale * g_s` with `scale > 0`,
    `chi > 0`, and `g_s > 0`, repulsive spin-isospin polarization strictly quenches `0 < g_eff < g_s`. -/
theorem arima_horie_rpa_bounds (scale chi g_s g_eff : Int)
    (hScale : 0 < scale) (hChi : 0 < chi) (hGs : 0 < g_s)
    (hEq : (scale + chi) * g_eff = scale * g_s) :
    0 < g_eff ∧ g_eff < g_s := by
  have hD : 0 < scale + chi := by omega
  have h1 : 0 < (scale + chi) * g_eff := by rw [hEq]; exact Int.mul_pos hScale hGs
  have hpos : 0 < g_eff := by
    rcases Int.lt_trichotomy g_eff 0 with hn | hz | hp
    · have : (scale + chi) * g_eff < 0 := by
        have hlt := Int.mul_lt_mul_of_pos_left hn hD
        simpa using hlt
      omega
    · subst hz; simp at h1
    · exact hp
  have h2 : (scale + chi) * g_eff < (scale + chi) * g_s := by
    rw [hEq]
    have : scale * g_s + chi * g_s = (scale + chi) * g_s := by grind
    have hcg : 0 < chi * g_s := Int.mul_pos hChi hGs
    omega
  exact ⟨hpos, Int.lt_of_mul_lt_mul_left h2 (Int.le_of_lt hD)⟩

/-! ### 6. Liquid-Drop Fissility Ordering & Local Klein-Gordon vs Folded Range -/

/-- **Liquid-Drop Fissility Surface-Tension Ordering (Eq. 7.1)**:
    For fixed Coulomb energy `E_C > 0`, surface factor `A23 > 0`, and two positive
    surface-energy coefficients `0 < aS1 < aS2`:
    1. Cleared fissility obeys strict inverse ordering:
       `E_C * (2 * aS1 * A23) < E_C * (2 * aS2 * A23)` (so `x(aS2) < x(aS1)`);
    2. Whenever `2 * aS1 * A23 <= E_C < 2 * aS2 * A23`, the softer surface energy
       crosses spherical instability (`x_1 >= 1`) while the stiffer remains stable (`x_2 < 1`). -/
theorem fissility_surface_tension_ordering (EC A23 aS1 aS2 : Int)
    (hEC : 0 < EC) (hA : 0 < A23) (ha1 : 0 < aS1) (hlt : aS1 < aS2) :
    let ES1 := aS1 * A23
    let ES2 := aS2 * A23
    (0 < ES1 ∧ ES1 < ES2)
    ∧ (EC * (2 * ES1) < EC * (2 * ES2))
    ∧ ((2 * ES1 ≤ EC ∧ EC < 2 * ES2) → (2 * ES1 ≤ EC ∧ ¬(2 * ES2 ≤ EC))) := by
  dsimp only
  have hES1 : 0 < aS1 * A23 := Int.mul_pos ha1 hA
  have hESlt : aS1 * A23 < aS2 * A23 := Int.mul_lt_mul_of_pos_right hlt hA
  have h2lt : 2 * (aS1 * A23) < 2 * (aS2 * A23) := by omega
  have hEC_lt : EC * (2 * (aS1 * A23)) < EC * (2 * (aS2 * A23)) :=
    Int.mul_lt_mul_of_pos_left h2lt hEC
  exact ⟨⟨hES1, hESlt⟩, hEC_lt, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩

/-- **Local Klein-Gordon vs Double-Convolved Propagator Range Ordering**:
    Comparing the squared interaction range `R_KG^2 = 6 / m^2` of a local Klein-Gordon
    Yukawa propagator against a form-factor-convolved propagator
    `R_fold^2 = 6 / m^2 + c_ff / Lam^2` (`c_ff > 0`, e.g. `c_ff = 24` for squared dipole):
    in cleared-denominator form (`m^2 * Lam^2 > 0`), `R_fold^2 > R_KG^2` strictly,
    proving that double convolution strictly broadens the interaction range and surface width. -/
theorem qmc_kg_vs_double_conv_range_ordering (m Lam c_ff : Int)
    (hm : 0 < m) (hLam : 0 < Lam) (hc : 0 < c_ff) :
    let r2_kg_num   := 6 * (Lam * Lam)
    let r2_fold_num := 6 * (Lam * Lam) + c_ff * (m * m)
    0 < (m * m) * (Lam * Lam)
    ∧ r2_kg_num < r2_fold_num
    ∧ r2_fold_num - r2_kg_num = c_ff * (m * m) := by
  dsimp only
  have hm2 : 0 < m * m := Int.mul_pos hm hm
  have hL2 : 0 < Lam * Lam := Int.mul_pos hLam hLam
  have hcm2 : 0 < c_ff * (m * m) := Int.mul_pos hc hm2
  exact ⟨Int.mul_pos hm2 hL2, by omega, by omega⟩

/-! ### 7. Surface-Gradient Stiffness Decomposition & Center-of-Mass Weizsacker Proxy Bias -/

/-- **Surface-Gradient Stiffness Decomposition (`C_grad = C_sig + C_om + C_2pi`)**:
    In the finite-range Hartree gradient expansion (`C_sig > 0`, `C_om_KG < C_om_BS < 0`,
    and finite-range `N-Delta` `2pi`-box attraction `C_2pi > 0`):
    1. Spacelike Bethe-Salpeter vector hardening (`C_om_KG < C_om_BS`) strictly raises
       the net Hartree surface stiffness `C_sig + C_om_KG < C_sig + C_om_BS`;
    2. Promoting the finite-range `2pi`-box out of the local density functional strictly
       raises the stiffness `C_sig + C_om_KG < C_sig + C_om_KG + C_2pi`;
    3. Exact scaled-by-10 witness `(303, -266, -151, 647)` confirms `> 4x` BS boost
       (`37 -> 152`) and `> 18x` `2pi`-box restoration (`37 -> 684`). -/
theorem surface_gradient_cancellation_and_box_restoration
    (C_sig C_om_KG C_om_BS C_box : Int)
    (hBS : C_om_KG < C_om_BS) (hBox : 0 < C_box) :
    C_sig + C_om_KG < C_sig + C_om_BS
    ∧ C_sig + C_om_KG < C_sig + C_om_KG + C_box
    ∧ C_sig + C_om_KG + C_box < C_sig + C_om_BS + C_box
    ∧ 4 * (303 + (-266) : Int) < 303 + (-151)
    ∧ 18 * (303 + (-266) : Int) < 303 + (-266) + 647 := by
  refine ⟨by omega, by omega, by omega, by decide, by decide⟩

/-- **Exact Proof of Center-of-Mass Weizsacker Proxy Bias (`a_S^{proxy} < a_S^{true}`)**:
    Consider two nuclei with surface-to-volume ratios `0 < x_H < x_L` (`A^{-1/3}`) whose
    true liquid-drop energies satisfy `y_L = aV + aS * x_L` and `y_H = aV + aS * x_H`.
    Subtracting a center-of-mass shift `y'_i = y_i - d_i` that decreases with mass
    (`0 < d_H < d_L`, since `-(3/4) hbar omega / A ~ A^{-4/3}`) yields proxy coefficients
    `aS_p, aV_p` satisfying `y'_L = aV_p + aS_p * x_L` and `y'_H = aV_p + aS_p * x_H`:
    1. **Strict surface underestimation**: `aS_p < aS` strictly (`(x_L - x_H)(aS - aS_p) = d_L - d_H > 0`);
    2. **Strict volume-intercept upward shift**: whenever `x_L * d_H < x_H * d_L`
       (automatic for `d ~ x^4` since `x_H < x_L`), `aV < aV_p` strictly
       (explaining why `fit_weizsacker` reports `a_S = 9.47 < 14.71` and `a_V = -13.66 > -15.09`). -/
theorem weizsacker_cm_subtraction_surface_bias
    (xH xL aV aS dH dL aVp aSp : Int)
    (hx : xH < xL) (hd : dH < dL)
    (hL : aV + aS * xL - dL = aVp + aSp * xL)
    (hH : aV + aS * xH - dH = aVp + aSp * xH) :
    (xL - xH) * (aS - aSp) = dL - dH
    ∧ aSp < aS
    ∧ (xL - xH) * (aVp - aV) = xH * dL - xL * dH
    ∧ (xL * dH < xH * dL → aV < aVp) := by
  have hdx : 0 < xL - xH := by omega
  have hslope : (xL - xH) * (aS - aSp) = dL - dH := by grind
  have hS_lt : aSp < aS := by
    have hmul : (xL - xH) * aSp < (xL - xH) * aS := by grind
    exact Int.lt_of_mul_lt_mul_left hmul (Int.le_of_lt hdx)
  have hint : (xL - xH) * (aVp - aV) = xH * dL - xL * dH := by grind
  refine ⟨hslope, hS_lt, hint, ?_⟩
  intro hsteep
  have hmul : (xL - xH) * aV < (xL - xH) * aVp := by grind
  exact Int.lt_of_mul_lt_mul_left hmul (Int.le_of_lt hdx)

/-! ### 8. Beyond-Mean-Field PVC Fragmentation, RPA EWSR Phase Coherence & Triaxial Fission -/

/-- **Dyson PVC Quasiparticle Spectral Weight Bounds & Two-Orbital GT Quenching**:
    For Dyson self-energy derivative `-dSigma/dE = d >= 0` (`scale > 0`, normalization `S > 0`)
    satisfying `(scale + d) * Z = scale * S`:
    1. Strict positivity, unitarity ceiling, and monotone fragmentation:
       for `0 <= d1 < d2`, `0 < Z2 < Z1 <= S` (stronger phonon coupling strictly lowers `Z_qp`);
    2. Strict fragmentation (`Z < S`) whenever `d > 0` (and `Z = S` at `d = 0`);
    3. Multiplicative two-orbital Gamow-Teller / transition quenching:
       whenever `0 < Zp < S` and `0 < Zn < S`, `0 < Zp * Zn < S * S` strictly. -/
theorem pvc_spectral_weight_and_gt_quenching
    (scale S d1 d2 Z1 Z2 Zp Zn : Int)
    (hScale : 0 < scale) (hS : 0 < S) (hd1 : 0 ≤ d1) (hd12 : d1 < d2)
    (hEq1 : (scale + d1) * Z1 = scale * S)
    (hEq2 : (scale + d2) * Z2 = scale * S)
    (hZp0 : 0 < Zp) (hZpS : Zp < S) (hZn0 : 0 < Zn) (hZnS : Zn < S) :
    (0 < Z2 ∧ Z2 < Z1 ∧ Z1 ≤ S)
    ∧ (d1 = 0 → Z1 = S)
    ∧ (0 < d1 → Z1 < S)
    ∧ (0 < Zp * Zn ∧ Zp * Zn < S * S) := by
  have hD1 : 0 < scale + d1 := by omega
  have hD2 : 0 < scale + d2 := by omega
  have hProd : 0 < scale * S := Int.mul_pos hScale hS
  have hZ2pos : 0 < Z2 := by
    rcases Int.lt_trichotomy Z2 0 with hn | hz | hp
    · have : (scale + d2) * Z2 < 0 := by
        simpa using Int.mul_lt_mul_of_pos_left hn hD2
      omega
    · subst hz; simp at hEq2; omega
    · exact hp
  have hZ2ltZ1 : Z2 < Z1 := by
    have hmul : (scale + d1) * Z2 < (scale + d1) * Z1 := by
      have hsub : (scale + d1) * Z2 < (scale + d2) * Z2 :=
        Int.mul_lt_mul_of_pos_right (by omega) hZ2pos
      omega
    exact Int.lt_of_mul_lt_mul_left hmul (Int.le_of_lt hD1)
  have hZ1leS : Z1 ≤ S := by
    have hmul : (scale + d1) * Z1 ≤ (scale + d1) * S := by
      have hd1S : 0 ≤ d1 * S := Int.mul_nonneg hd1 (Int.le_of_lt hS)
      have hdecomp : (scale + d1) * S = scale * S + d1 * S := by grind
      omega
    exact Int.le_of_mul_le_mul_left hmul hD1
  have hZero : d1 = 0 → Z1 = S := by
    intro h0
    subst h0
    have hmul : scale * Z1 = scale * S := by simpa using hEq1
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hScale) hmul
  have hPos : 0 < d1 → Z1 < S := by
    intro hp
    have hd1S : 0 < d1 * S := Int.mul_pos hp hS
    have hmul : (scale + d1) * Z1 < (scale + d1) * S := by
      have hdecomp : (scale + d1) * S = scale * S + d1 * S := by grind
      omega
    exact Int.lt_of_mul_lt_mul_left hmul (Int.le_of_lt hD1)
  have hGTpos : 0 < Zp * Zn := Int.mul_pos hZp0 hZn0
  have hGTlt : Zp * Zn < S * S := by
    have ha : Zp * Zn < S * Zn := Int.mul_lt_mul_of_pos_right hZpS hZn0
    have hb : S * Zn < S * S := Int.mul_lt_mul_of_pos_left hZnS hS
    exact Int.lt_trans ha hb
  exact ⟨⟨hZ2pos, hZ2ltZ1, hZ1leS⟩, hZero, hPos, ⟨hGTpos, hGTlt⟩⟩

/-- **RPA Multipole EWSR Phase-Coherence Contrast (`X + Y` vs `X - Y`)**:
    For every collective RPA transition amplitude pair `0 < Y < X` (positive norm `X^2 - Y^2 > 0`):
    1. Exact constructive-vs-destructive gap `(X + Y)^2 - (X - Y)^2 = 4 * X * Y > 0`;
    2. Strict ordering `(X - Y)^2 < X^2 - Y^2 < (X + Y)^2`, certifying why the exact
       `X + (-1)^lambda Y` phase enhances multipole collectivity and preserves EWSR
       whereas the wrong sign strictly suppresses transition strength below the TDA norm. -/
theorem rpa_ewsr_phase_coherence_contrast (X Y : Int) (hY : 0 < Y) (hYX : Y < X) :
    (X + Y) * (X + Y) - (X - Y) * (X - Y) = 4 * X * Y
    ∧ 0 < 4 * X * Y
    ∧ (X - Y) * (X - Y) < X * X - Y * Y
    ∧ X * X - Y * Y < (X + Y) * (X + Y) := by
  have hX : 0 < X := by omega
  have hXmY : 0 < X - Y := by omega
  have hXpY : 0 < X + Y := by omega
  have h4XY : 0 < 4 * X * Y := Int.mul_pos (Int.mul_pos (by decide) hX) hY
  have hgap : (X + Y) * (X + Y) - (X - Y) * (X - Y) = 4 * X * Y := by grind
  have hfact : X * X - Y * Y = (X - Y) * (X + Y) := by grind
  have h1 : (X - Y) * (X - Y) < X * X - Y * Y := by
    rw [hfact]
    exact Int.mul_lt_mul_of_pos_left (by omega) hXmY
  have h2 : X * X - Y * Y < (X + Y) * (X + Y) := by
    rw [hfact]
    exact Int.mul_lt_mul_of_pos_right (by omega) hXpY
  exact ⟨hgap, h4XY, h1, h2⟩

/-- **3D Triaxial Fission Saddle Lowering & Barrier Survival Criterion**:
    For ground-state energy `E_gs`, axial first saddle `E_ax > E_gs`, and triaxial saddle
    `E_tr <= E_ax`, setting `B_ax = E_ax - E_gs`, `B_tr = E_tr - E_gs`, and `dE = E_tr - E_ax`:
    1. Exact decomposition `B_tr = B_ax + dE` with `dE <= 0` and `B_tr <= B_ax`;
    2. Strict lowering iff `E_tr < E_ax` and exact axial stiffness (`B_tr = B_ax`) iff `E_tr = E_ax`;
    3. Exact positive-barrier survival criterion `0 < B_tr <-> E_ax - E_tr < B_ax`. -/
theorem triaxial_saddle_lowering_and_barrier_preservation (E_gs E_ax E_tr : Int)
    (hAx : E_gs < E_ax) (hTr : E_tr ≤ E_ax) :
    let B_ax := E_ax - E_gs
    let B_tr := E_tr - E_gs
    let dE   := E_tr - E_ax
    (0 < B_ax ∧ B_tr = B_ax + dE ∧ dE ≤ 0 ∧ B_tr ≤ B_ax)
    ∧ (E_tr < E_ax ↔ B_tr < B_ax)
    ∧ (E_tr = E_ax ↔ B_tr = B_ax)
    ∧ (0 < B_tr ↔ E_ax - E_tr < B_ax) := by
  dsimp only
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

/-! ### 9. Exact Two-Body Center-of-Mass Kinetic Decomposition (Zero Empirical `-3/4 hw_0`) -/

/-- **Exact `A`-Body Center-of-Mass Momentum Decomposition**:
    For any finite momentum list `ps` of length `A` with total momentum `P = sum p_i`,
    defining cleared relative momenta `q_i = A * p_i - P`:
    1. Exact zero center-of-mass momentum: `sum q_i = 0`;
    2. Exact kinetic-energy split (cleared by `A^2`):
       `A^2 * sum p_i^2 = sum q_i^2 + A * P^2` (so `T_int = T_tot - P^2 / (2 M A)` exactly!);
    3. Exact uniform boost invariance: shifting every `p_i -> p_i + c` leaves every
       relative momentum `q_i` strictly invariant. -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

private theorem listSum_shift (ps : List Int) (s : Int) :
    listSum (ps.map (fun p => s + p)) = (ps.length : Int) * s + listSum ps := by
  induction ps with
  | nil => simp [listSum]
  | cons p rest ih =>
    simp only [List.map_cons, listSum, List.length_cons, ih]
    grind

private theorem listSum_rel (ps : List Int) (A P : Int) :
    listSum (ps.map (fun p => A * p - P)) = A * listSum ps - (ps.length : Int) * P := by
  induction ps with
  | nil => simp [listSum]
  | cons p rest ih =>
    simp only [List.map_cons, listSum, List.length_cons, ih]
    grind

private theorem listSumSq_rel (ps : List Int) (A P : Int) :
    listSumSq (ps.map (fun p => A * p - P))
    = A * A * listSumSq ps - 2 * A * P * listSum ps + (ps.length : Int) * P * P := by
  induction ps with
  | nil => simp [listSumSq, listSum]
  | cons p rest ih =>
    simp only [List.map_cons, listSumSq, listSum, List.length_cons, ih]
    grind

theorem exact_tcm_kinetic_decomposition (ps : List Int) (c : Int) :
    let A : Int := ps.length
    let P : Int := listSum ps
    listSum (ps.map (fun p => A * p - P)) = 0
    ∧ A * A * listSumSq ps = listSumSq (ps.map (fun p => A * p - P)) + A * P * P
    ∧ (ps.map (fun p => p + c)).map (fun p => A * p - listSum (ps.map (fun x => x + c)))
      = ps.map (fun p => A * p - P) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [listSum_rel]; grind
  · rw [listSumSq_rel]; grind
  · have hP : listSum (ps.map (fun x => x + c)) = listSum ps + (ps.length : Int) * c := by
      have hmap : ps.map (fun x => x + c) = ps.map (fun x => c + x) := by
        congr 1; funext x; omega
      rw [hmap, listSum_shift]; omega
    rw [hP, List.map_map]
    congr 1; funext p; grind

end E2_XI_NuclearStructure
