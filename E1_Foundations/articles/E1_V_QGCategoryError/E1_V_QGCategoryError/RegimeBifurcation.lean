/-
RegimeBifurcation.lean — Pure Lean 4 formalization of §4.4.3, Proposition 3, and §8.1:
  1. Legacy single-ratio precursor `(theta, bulkKappa)` showing `theta << 1` alone fails to
     separate QM from GR.
  2. Full mode-resolved **Proposition 3** (`ModeResolvedRegime` carrying `(theta, bulkKappa,
     etaMode, actionRatio)`): conjunctive `D_QM` channel (`actionRatio < 10 ∧ etaMode >= 1/2`)
     vs. collective `D_GR` channel (`theta < 1/1000 ∧ actionRatio >= 1000 ∧ etaMode < 1/1000`),
     with explicit witnesses for:
       - `ligoMirrorRegime`      (`bulkKappa << 1`, yet `D_QM` on squeezed mechanical mode)
       - `binaryBlackHoleRegime` (`bulkKappa ~ 1`, §4.4.3, yet collective `D_GR`!)
       - `lunarLaserRegime`      (`bulkKappa << 1`, uncoupled optical photon -> collective `D_GR`!)
       - `bmvMesoscopicRegime`   (`theta << 1, bulkKappa << 1`, open mesoscopic discriminating test)
  3. Exact deduction of zero Planck-scale Lorentz-violating dispersion (`xi = 0`,
     massive and massless photon `n in {1, 2}` channels, §8.1).

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace E1_V_QGCategoryError

/-- Non-negative exact rational parameter `num / den` (`den > 0`). -/
structure NonNegFrac where
  num : Int
  den : Int
  h_num : 0 ≤ num
  h_den : 0 < den

/-- Strict upper bound `f < p / q` (`q > 0`), cleared of denominators. -/
def NonNegFrac.ltRatio (f : NonNegFrac) (p q : Int) : Prop :=
  f.num * q < p * f.den

/-- Lower bound `p / q <= f` (`q > 0`), cleared of denominators. -/
def NonNegFrac.geRatio (f : NonNegFrac) (p q : Int) : Prop :=
  p * f.den ≤ f.num * q

/-- Legacy single-ratio operational descriptor `(theta, bulkKappa)` of §4.4.3:
    `theta = l_P / L_coh`, `bulkKappa = E_pi / (M_coh c^2)`. -/
structure RegimeParams where
  theta : NonNegFrac
  bulkKappa : NonNegFrac

/-- Atomic/hadronic regime witness (`theta << 1`, `bulkKappa ~ 1` -> `D_QM`). -/
def atomicRegime : RegimeParams where
  theta := ⟨1, 1000000, by omega, by omega⟩
  bulkKappa := ⟨1, 1, by omega, by omega⟩

/-- Astrophysical regime witness (`theta << 1`, `bulkKappa << 1` -> collective `D_GR`). -/
def astrophysicalRegime : RegimeParams where
  theta := ⟨1, 1000000, by omega, by omega⟩
  bulkKappa := ⟨1, 1000000, by omega, by omega⟩

/-- Planckian horizon core witness (`theta ~ 1`, `bulkKappa ~ 1` -> both syntaxes break). -/
def planckRegime : RegimeParams where
  theta := ⟨1, 1, by omega, by omega⟩
  bulkKappa := ⟨1, 1, by omega, by omega⟩

/-- **Section 4.4.3 Theorem (`theta << 1` Alone Does Not Separate `D_QM` from `D_GR`)**.
    Both atomic/hadronic QM and astrophysical GR satisfy `theta < 1/1000`, yet they
    sit on strictly opposite sides of the operational coupling scale. -/
theorem theta_alone_does_not_separate_QM_from_GR :
    atomicRegime.theta.ltRatio 1 1000
    ∧ astrophysicalRegime.theta.ltRatio 1 1000
    ∧ atomicRegime.bulkKappa.geRatio 1 2
    ∧ astrophysicalRegime.bulkKappa.ltRatio 1 1000 := by
  unfold NonNegFrac.ltRatio NonNegFrac.geRatio atomicRegime astrophysicalRegime
  dsimp only
  omega

/-- **Historical Single-Ratio Exclusivity (superseded on macroscopic squeezed modes and
    equal-mass BBHs by Mode-Resolved Proposition 3 below; §4.4.3)**. -/
theorem channel_exclusivity_category_error
    (R : RegimeParams) (epsNum epsDen : Int)
    (heps_den : 0 < epsDen) (heps_small : 2 * epsNum ≤ epsDen) :
    ¬ (R.bulkKappa.ltRatio epsNum epsDen ∧ R.bulkKappa.geRatio 1 2) := by
  rintro ⟨h_gr, h_qm⟩
  unfold NonNegFrac.ltRatio at h_gr
  unfold NonNegFrac.geRatio at h_qm
  have hden := R.bulkKappa.h_den
  have h1 : 2 * (R.bulkKappa.num * epsDen) < 2 * (epsNum * R.bulkKappa.den) := by omega
  have h2 : (2 * epsNum) * R.bulkKappa.den ≤ epsDen * R.bulkKappa.den := by
    have := Int.mul_nonneg (show 0 ≤ epsDen - 2 * epsNum by omega) (show 0 ≤ R.bulkKappa.den by omega)
    grind
  have h3 : epsDen * R.bulkKappa.den ≤ epsDen * (R.bulkKappa.num * 2) := by
    have := Int.mul_nonneg (show 0 ≤ epsDen by omega) (show 0 ≤ R.bulkKappa.num * 2 - R.bulkKappa.den by omega)
    grind
  grind

/-- **Section 8.1 Prediction (Exact Lorentz Invariance Forces Zero Planck Dispersion `xi = 0`)**.
    In the Planck-scale modified dispersion relation
    `E_P * (E^2 - c^2 p^2 - m^2 c^4) = xi * E^3`,
    if exact Lorentz dispersion `E^2 - c^2 p^2 = m^2 c^4` holds at any strictly
    positive energy `E > 0`, then the LIV coefficient vanishes identically: `xi = 0`. -/
theorem lorentz_invariance_forces_zero_planck_dispersion
    (c E p m E_P xi : Int) (hE : 0 < E)
    (h_mdr : E_P * (E * E - c * c * p * p - m * m * c * c * c * c) = xi * (E * E * E))
    (h_lorentz : E * E - c * c * p * p = m * m * c * c * c * c) :
    xi = 0 := by
  have h_zero : xi * (E * E * E) = 0 := by
    rw [← h_mdr, h_lorentz]
    grind
  have hE3 : 0 < E * E * E := Int.mul_pos (Int.mul_pos hE hE) hE
  by_cases hxi : xi = 0
  · exact hxi
  · by_cases hpos : 0 < xi
    · have := Int.mul_pos hpos hE3
      omega
    · have hneg : 0 < -xi := by omega
      have := Int.mul_pos hneg hE3
      grind

/-- **Section 8.1 Massless Photon MDR Theorem (`n in {1, 2}`)**:
    For massless photons obeying exact relativistic dispersion `E = c * p` (`E > 0`),
    BOTH the linear (`n = 1`) and quadratic (`n = 2`) Planck-scale LIV parameters vanish
    identically: `xi_1 = 0 ∧ xi_2 = 0`. -/
theorem photon_mdr_forces_xi_zero_n1_n2
    (c E p E_P xi1 xi2 : Int) (hE : 0 < E)
    (h_photon : E = c * p)
    (h_n1 : E_P * (E * E - c * c * p * p) = xi1 * (E * E * E))
    (h_n2 : E_P * E_P * (E * E - c * c * p * p) = xi2 * (E * E * E * E)) :
    xi1 = 0 ∧ xi2 = 0 := by
  have h_disp : E * E - c * c * p * p = 0 := by
    rw [h_photon]; grind
  have h1 : xi1 = 0 := by
    have hz : xi1 * (E * E * E) = 0 := by rw [← h_n1, h_disp]; grind
    have hE3 : 0 < E * E * E := Int.mul_pos (Int.mul_pos hE hE) hE
    by_cases h : xi1 = 0
    · exact h
    · by_cases hp : 0 < xi1
      · have := Int.mul_pos hp hE3; omega
      · have := Int.mul_pos (show 0 < -xi1 by omega) hE3; grind
  have h2 : xi2 = 0 := by
    have hz : xi2 * (E * E * E * E) = 0 := by rw [← h_n2, h_disp]; grind
    have hE4 : 0 < E * E * E * E := Int.mul_pos (Int.mul_pos (Int.mul_pos hE hE) hE) hE
    by_cases h : xi2 = 0
    · exact h
    · by_cases hp : 0 < xi2
      · have := Int.mul_pos hp hE4; omega
      · have := Int.mul_pos (show 0 < -xi2 by omega) hE4; grind
  exact ⟨h1, h2⟩

/-- Full mode-resolved operational regime descriptor (§4.4.3):
    - `theta`       : Planckian resolution ratio `l_P / L_coh`
    - `bulkKappa`   : naive total-mass ratio `E_pi / (M_coh c^2)` (fails in BOTH directions!)
    - `etaMode`     : coherent mode-coupled resolution `Delta E_{pi -> mode} / Delta E_mode`
    - `actionRatio` : dynamical action ratio `S_mode / hbar` of the probed degree of freedom. -/
structure ModeResolvedRegime where
  theta       : NonNegFrac
  bulkKappa   : NonNegFrac
  etaMode     : NonNegFrac
  actionRatio : NonNegFrac

/-- Conjunctive `D_QM` operational channel predicate (§4.4.3): BOTH coherent quantum-scale
    action (`S_mode / hbar < 10`) AND coherent probe-to-mode resolution (`eta_mode >= 1/2`).
    Using conjunction (`AND`, not bare incident-energy `OR`) prevents false `D_QM` classification
    of uncoupled macroscopic optical probes such as Lunar Laser Ranging! -/
def isQuantumChannel (R : ModeResolvedRegime) : Prop :=
  R.actionRatio.ltRatio 10 1 ∧ R.etaMode.geRatio 1 2

/-- Collective `D_GR` operational channel predicate (§4.4.3): macroscopic coherence scale
    (`theta < 1/1000`), macroscopic action (`S_mode / hbar >= 1000`), AND negligible coherent
    single-mode coupling (`eta_mode < 1/1000`). -/
def isCollectiveGRChannel (R : ModeResolvedRegime) : Prop :=
  R.theta.ltRatio 1 1000 ∧ R.actionRatio.geRatio 1000 1 ∧ R.etaMode.ltRatio 1 1000

/-- LIGO 40 kg mirror squeezed mechanical-mode witness: tiny bulk ratio `bulkKappa ~ 10^-37 << 1`,
    YET near-SQL coherent mode action (`actionRatio ~ 1`) AND strong coherent mode coupling
    (`etaMode >= 1`) -> `D_QM` on its suspended differential mechanical mode. -/
def ligoMirrorRegime : ModeResolvedRegime where
  theta       := ⟨1, 1000000000, by omega, by omega⟩
  bulkKappa   := ⟨1, 1000000000, by omega, by omega⟩
  etaMode     := ⟨1, 1, by omega, by omega⟩
  actionRatio := ⟨1, 1, by omega, by omega⟩

/-- Binary black-hole inspiral witness (equal-mass coalescence, §4.4.3):
    LARGE bulk mass ratio `bulkKappa = E_1 / (M_2 c^2) ~ 1`, YET macroscopic orbital action
    `actionRatio >> 1` and unresolved internal modes `etaMode << 1` -> pure collective `D_GR`! -/
def binaryBlackHoleRegime : ModeResolvedRegime where
  theta       := ⟨1, 1000000000, by omega, by omega⟩
  bulkKappa   := ⟨1, 1, by omega, by omega⟩
  etaMode     := ⟨1, 1000000000, by omega, by omega⟩
  actionRatio := ⟨1000000000, 1, by omega, by omega⟩

/-- Lunar Laser Ranging counterexample witness (§4.4.3): an optical photon reflects off a
    macroscopic retroreflector (`bulkKappa << 1`), but couples negligibly to the Moon's
    collective orbital mode (`etaMode << 1`, `actionRatio >> 1`) -> pure collective `D_GR`
    on the orbital trajectory (while local surface electron scattering sits in its own `D_QM` mode). -/
def lunarLaserRegime : ModeResolvedRegime where
  theta       := ⟨1, 1000000000, by omega, by omega⟩
  bulkKappa   := ⟨1, 1000000000, by omega, by omega⟩
  etaMode     := ⟨1, 1000000000, by omega, by omega⟩
  actionRatio := ⟨1000000000, 1, by omega, by omega⟩

/-- **Proposition 3 & LIGO/BBH/Lunar Counterexample Theorem (Full Mode-Resolved Separation)**:
    Proves formally that `bulkKappa` fails in BOTH directions (tiny on `D_QM` LIGO AND on `D_GR`
    Lunar Laser, yet `O(1)` on `D_GR` equal-mass BBH), whereas the conjunctive mode-resolved
    channels (`isQuantumChannel` vs `isCollectiveGRChannel`) cleanly classify ALL THREE systems
    and are strictly mutually exclusive for every `R : ModeResolvedRegime`. -/
theorem ligo_mirror_separates_mode_coupling_from_bulk_mass :
    ligoMirrorRegime.bulkKappa.ltRatio 1 1000
    ∧ lunarLaserRegime.bulkKappa.ltRatio 1 1000
    ∧ binaryBlackHoleRegime.bulkKappa.geRatio 1 2
    ∧ isQuantumChannel ligoMirrorRegime
    ∧ isCollectiveGRChannel binaryBlackHoleRegime
    ∧ isCollectiveGRChannel lunarLaserRegime
    ∧ ¬ (∃ R : ModeResolvedRegime, isQuantumChannel R ∧ isCollectiveGRChannel R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold NonNegFrac.ltRatio ligoMirrorRegime; dsimp only; omega
  · unfold NonNegFrac.ltRatio lunarLaserRegime; dsimp only; omega
  · unfold NonNegFrac.geRatio binaryBlackHoleRegime; dsimp only; omega
  · unfold isQuantumChannel NonNegFrac.ltRatio NonNegFrac.geRatio ligoMirrorRegime; dsimp only; omega
  · unfold isCollectiveGRChannel NonNegFrac.ltRatio NonNegFrac.geRatio binaryBlackHoleRegime; dsimp only; omega
  · unfold isCollectiveGRChannel NonNegFrac.ltRatio NonNegFrac.geRatio lunarLaserRegime; dsimp only; omega
  · rintro ⟨R, ⟨hActLow, hEtaHi⟩, ⟨_, hActHi, hEtaLow⟩⟩
    unfold NonNegFrac.ltRatio at hActLow hEtaLow
    unfold NonNegFrac.geRatio at hActHi hEtaHi
    have hd1 := R.actionRatio.h_den
    omega

/-- Mesoscopic BMV-type interferometric witness (`10^-14 kg` mass in coherent spatial path
    superposition, §4.3 & §4.4.3): shares `theta << 1` and `bulkKappa << 1` with astrophysical
    `D_GR`, yet enters the open mesoscopic discriminating window where integrated Newtonian
    gravitational phase `Delta phi = G m^2 tau / (hbar d) ~ O(1)` (`actionRatio ~ O(1)`,
    `etaMode >= 1/2`), testing non-separable `G`-level coupling / fixed-background tree-level
    EFT against classical LOCC-constrained metric transmission. -/
def bmvMesoscopicRegime : ModeResolvedRegime where
  theta       := ⟨1, 1000000000, by omega, by omega⟩
  bulkKappa   := ⟨1, 1000000000, by omega, by omega⟩
  etaMode     := ⟨2, 1, by omega, by omega⟩
  actionRatio := ⟨2, 1, by omega, by omega⟩

/-- **5-Level Regime Chain Certification (`bmvMesoscopicRegime` Discriminating Window)**:
    Certifies that the mesoscopic BMV witness shares `theta < 1/1000` and `bulkKappa < 1/1000`
    with `lunarLaserRegime`, yet enters `isQuantumChannel` cleanly separated from collective
    `isCollectiveGRChannel` (`binaryBlackHoleRegime` & `lunarLaserRegime`). -/
theorem bmv_mesoscopic_regime_separation :
    bmvMesoscopicRegime.theta.ltRatio 1 1000
    ∧ bmvMesoscopicRegime.bulkKappa.ltRatio 1 1000
    ∧ isQuantumChannel bmvMesoscopicRegime
    ∧ isCollectiveGRChannel binaryBlackHoleRegime
    ∧ isCollectiveGRChannel lunarLaserRegime := by
  unfold isQuantumChannel isCollectiveGRChannel NonNegFrac.ltRatio NonNegFrac.geRatio
         bmvMesoscopicRegime binaryBlackHoleRegime lunarLaserRegime
  dsimp only
  omega

end E1_V_QGCategoryError
