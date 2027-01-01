/-
  E1_II_StructuralStability.RAGEDispersion
  Discrete rational-scaled algebraic skeleton of Theorem 1 (Linear Dispersive Collapse / RAGE)
  and Section 2.3 (center-of-mass quantum dispersive decay vs. relative-coordinate binding):
    - Uses explicit rational scale denominator `D > 0` (`E_num(t) / D`) to avoid integer
      granularity degeneracy on sub-unit energy densities;
    - Pointwise dispersive decay `E_num(t) * (1 + t)^d <= C * D` (`d >= 1`) defeats any
      strictly positive uniform localization bound `E_num(t) / D >= p / q`;
    - RAGE Cesaro vanishing defeats uniform localization;
    - Comoving inertial shift preserves bounded ball containment;
    - Center-of-mass dispersive decay (`E_CM(t)/D <= C/(1+t)^d`, even at `v_CM = 0`)
      strictly drops below any uniformly bound relative-coordinate energy `E_rel(t)/D >= p/q`.

  Pure Lean 4 core (ZERO Mathlib, ZERO sorry, ZERO custom axioms, ZERO native_decide).
-/

namespace E1_II_StructuralStability.RAGEDispersion

/-- Integer power `(x : Int) ^ (n : Nat)`. -/
def powNat (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * powNat x n

/-- For `t : Nat` and `d >= 1`, `(1 + t)^d >= 1 + t`. -/
theorem one_add_pow_ge (t d : Nat) (hd : d ≥ 1) : powNat (1 + (t : Int)) d ≥ 1 + (t : Int) := by
  cases d with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      simp [powNat]
    | succ m ih =>
      have hprev : powNat (1 + (t : Int)) (m + 1) ≥ 1 + (t : Int) := ih (by omega)
      have hmul : (1 + (t : Int)) * powNat (1 + (t : Int)) (m + 1)
                  ≥ 1 * powNat (1 + (t : Int)) (m + 1) := by
        have := Int.mul_nonneg (show 0 ≤ (1 + (t : Int)) - 1 by omega)
                               (show 0 ≤ powNat (1 + (t : Int)) (m + 1) by omega)
        grind
      change (1 + (t : Int)) * powNat (1 + (t : Int)) (m + 1) ≥ 1 + (t : Int)
      omega

/-- **THEOREM 1a (Rational-Scaled Pointwise Dispersive Decay Defeats Uniform Localization)**:
    Let `E(t) / D` (`D > 0` arbitrary rational scale denominator) represent the ball-localized
    energy at time `t`, obeying the dispersive bound `E(t) * (1 + t)^d <= C * D` (`d >= 1`, `C >= 0`).
    Then for ANY positive threshold `p / q > 0` (`p > 0`, `q > 0`), at `t0 = (C * q).toNat`
    we have `1 + t0 > C * q`, forcing `q * E(t0) < p * D` (i.e. `E(t0) / D < p / q`).
    Hence NO uniformly localized state (`forall t, E(t) / D >= p / q`) exists. -/
theorem dispersive_decay_defeats_localization
    (d : Nat) (hd : d ≥ 1)
    (C D : Int) (hC : C ≥ 0) (hD : D > 0)
    (E : Nat → Int)
    (p q : Int) (hp : p > 0) (hq : q > 0)
    (hDecay : ∀ t : Nat, E t * powNat (1 + (t : Int)) d ≤ C * D) :
    ¬ (∀ t : Nat, q * E t ≥ p * D) := by
  intro hLoc
  let t0 : Nat := (C * q).toNat
  have ht0 : (1 + (t0 : Int)) > C * q := by
    have hCq : 0 ≤ C * q := Int.mul_nonneg hC (by omega)
    omega
  have hpow : powNat (1 + (t0 : Int)) d ≥ 1 + (t0 : Int) := one_add_pow_ge t0 d hd
  have hpow_pos : powNat (1 + (t0 : Int)) d > 0 := by omega
  have hdec := hDecay t0
  have hloc := hLoc t0
  have hL : (p * D) * powNat (1 + (t0 : Int)) d ≤ (q * E t0) * powNat (1 + (t0 : Int)) d := by
    have := Int.mul_nonneg (show 0 ≤ q * E t0 - p * D by omega)
                           (by omega : 0 ≤ powNat (1 + (t0 : Int)) d)
    grind
  have hU : (q * E t0) * powNat (1 + (t0 : Int)) d ≤ q * (C * D) := by
    have := Int.mul_nonneg (by omega : 0 ≤ q)
                           (show 0 ≤ C * D - E t0 * powNat (1 + (t0 : Int)) d by omega)
    grind
  have hP1 : D * powNat (1 + (t0 : Int)) d ≤ (p * D) * powNat (1 + (t0 : Int)) d := by
    have hDp : 0 ≤ (p - 1) * D := Int.mul_nonneg (by omega) (by omega)
    have := Int.mul_nonneg hDp (by omega : 0 ≤ powNat (1 + (t0 : Int)) d)
    grind
  have hGt : q * (C * D) < D * powNat (1 + (t0 : Int)) d := by
    have := Int.mul_pos hD (show 0 < powNat (1 + (t0 : Int)) d - C * q by omega)
    grind
  omega

/-- Finite sum `sum_{t=0}^{T-1} E(t)`. -/
def cesaroSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | T + 1, E => cesaroSum T E + E T

/-- If `E(t) >= eps` for all `t`, then `cesaroSum T E >= T * eps`. -/
theorem cesaroSum_lower_bound (E : Nat → Int) (eps : Int) (h : ∀ t, E t ≥ eps) :
    ∀ T : Nat, cesaroSum T E ≥ (T : Int) * eps := by
  intro T
  induction T with
  | zero => simp [cesaroSum]
  | succ k ih =>
    have hk := h k
    simp only [cesaroSum]
    grind

/-- **THEOREM 1b (RAGE Cesaro Vanishing Defeats Uniform Localization)**:
    If an evolution obeys RAGE Cesaro vanishing (for some `T >= 1`,
    `(1/T) sum_{t=0}^{T-1} E(t) < eps`, cleared as `cesaroSum T E < T * eps`),
    then NO uniformly localized state (`forall t, E(t) >= eps`) can exist. -/
theorem rage_cesaro_defeats_uniform_localization
    (E : Nat → Int) (eps : Int) (_heps : eps > 0)
    (hRAGE : ∃ T : Nat, T ≥ 1 ∧ cesaroSum T E < (T : Int) * eps) :
    ¬ (∀ t : Nat, E t ≥ eps) := by
  intro hLoc
  obtain ⟨T, _, hLT⟩ := hRAGE
  have hGE := cesaroSum_lower_bound E eps hLoc T
  omega

/-- **THEOREM 1c (Comoving Inertial Shift Preserves Bounded Ball Containment)**:
    If a particle follows an inertial trajectory `x(t) = x0 + v*t + r(t)` with
    uniformly bounded deviation `|r(t)| <= M`, then any point `y` inside the moving
    ball `|y - x(t)| <= R` lies in the fixed comoving-frame ball
    `|(y - v*t)| <= R + |x0| + M`. -/
theorem comoving_ball_containment
    (y x0 v t r R M ax0 : Int)
    (hr1 : -M ≤ r) (hr2 : r ≤ M)
    (hx01 : -ax0 ≤ x0) (hx02 : x0 ≤ ax0)
    (hball1 : -R ≤ y - (x0 + v * t + r))
    (hball2 : y - (x0 + v * t + r) ≤ R) :
    -(R + ax0 + M) ≤ y - v * t ∧ y - v * t ≤ R + ax0 + M := by
  constructor <;> omega

/-- **THEOREM 1d (Center-of-Mass Quantum Dispersive Decay vs. Relative-Coordinate Binding, §2.3)**:
    With explicit rational scale denominator `D > 0` (`E_CM(t)/D`, `E_rel(t)/D`),
    even when the relative coordinate sector stays uniformly bound (`E_rel(t)/D >= p/q > 0`),
    free center-of-mass dispersive decay `E_CM(t) * (1 + t)^d <= C * D` (even at `v_CM = 0`)
    constructively yields an explicit crossover time `T0 = (C * q).toNat` after which
    `E_CM(t) < E_rel(t)` strictly for ALL `t >= T0`, and proves `E_CM` cannot stay uniformly
    localized above `p / q`. -/
theorem cm_vs_relative_dispersion_separation
    (d : Nat) (hd : d ≥ 1)
    (C D : Int) (hC : C ≥ 0) (hD : D > 0)
    (E_CM E_rel : Nat → Int)
    (p q : Int) (hp : p > 0) (hq : q > 0)
    (hCMDecay : ∀ t : Nat, E_CM t * powNat (1 + (t : Int)) d ≤ C * D)
    (hRelBound : ∀ t : Nat, q * E_rel t ≥ p * D) :
    (¬ ∀ t : Nat, q * E_CM t ≥ p * D) ∧
    (∃ T0 : Nat, ∀ t : Nat, T0 ≤ t → E_CM t < E_rel t) := by
  refine ⟨dispersive_decay_defeats_localization d hd C D hC hD E_CM p q hp hq hCMDecay, ?_⟩
  let T0 : Nat := (C * q).toNat
  refine ⟨T0, fun t ht => ?_⟩
  have hCq : 0 ≤ C * q := Int.mul_nonneg hC (by omega)
  have ht_gt : (1 + (t : Int)) > C * q := by omega
  have hpow : powNat (1 + (t : Int)) d ≥ 1 + (t : Int) := one_add_pow_ge t d hd
  have hpow_pos : powNat (1 + (t : Int)) d > 0 := by omega
  have hdec := hCMDecay t
  have hrel := hRelBound t
  by_cases hlt : E_CM t < E_rel t
  · exact hlt
  · have hge : E_CM t ≥ E_rel t := by omega
    have hqge : q * E_CM t ≥ p * D := by
      have := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ E_CM t - E_rel t by omega)
      grind
    have hL : (p * D) * powNat (1 + (t : Int)) d ≤ (q * E_CM t) * powNat (1 + (t : Int)) d := by
      have := Int.mul_nonneg (show 0 ≤ q * E_CM t - p * D by omega)
                             (by omega : 0 ≤ powNat (1 + (t : Int)) d)
      grind
    have hU : (q * E_CM t) * powNat (1 + (t : Int)) d ≤ q * (C * D) := by
      have := Int.mul_nonneg (by omega : 0 ≤ q)
                             (show 0 ≤ C * D - E_CM t * powNat (1 + (t : Int)) d by omega)
      grind
    have hP1 : D * powNat (1 + (t : Int)) d ≤ (p * D) * powNat (1 + (t : Int)) d := by
      have hDp : 0 ≤ (p - 1) * D := Int.mul_nonneg (by omega) (by omega)
      have := Int.mul_nonneg hDp (by omega : 0 ≤ powNat (1 + (t : Int)) d)
      grind
    have hGt : q * (C * D) < D * powNat (1 + (t : Int)) d := by
      have := Int.mul_pos hD (show 0 < powNat (1 + (t : Int)) d - C * q by omega)
      grind
    omega

end E1_II_StructuralStability.RAGEDispersion
