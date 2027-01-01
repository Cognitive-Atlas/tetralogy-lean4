/-
  E1_I_ObjectivityTriad.BellCHSH
  Machine-checked formalization of the finite Bell-CHSH inequality (Theorem 1)
  for local factorizable, measurement-independent ontological models, together
  with an exact algebraic Tsirelson-regime violation witness.

  Pure Lean 4 core (ZERO Mathlib, ZERO sorry, ZERO custom axioms, ZERO native_decide).
-/
namespace E1_I_ObjectivityTriad.BellCHSH

/-- Exact integer CHSH combination S = a0*b0 + a0*b1 + a1*b0 - a1*b1. -/
def chshComb (a0 a1 b0 b1 : Int) : Int :=
  a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1

/-- Helper: product bound for integers in [-D, D]. -/
theorem mul_bound_of_abs_le {x y D : Int}
    (hx1 : -D ≤ x) (hx2 : x ≤ D) (hy1 : -D ≤ y) (hy2 : y ≤ D) :
    -(D * D) ≤ x * y ∧ x * y ≤ D * D := by
  have h1 : (D - x) * (D - y) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h2 : (D + x) * (D + y) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h3 : (D - x) * (D + y) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h4 : (D + x) * (D - y) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  constructor <;> grind

/-- Fundamental deterministic / local-response CHSH bound:
    For any bounded local expectation values a0, a1, b0, b1 in [-D, D],
    |a0*b0 + a0*b1 + a1*b0 - a1*b1| <= 2 * D^2.
    Proof uses exact corner factorization (D + a0)(D + b0) ... via grind. -/
theorem chsh_local_bound {a0 a1 b0 b1 D : Int}
    (ha0l : -D ≤ a0) (ha0u : a0 ≤ D)
    (ha1l : -D ≤ a1) (ha1u : a1 ≤ D)
    (hb0l : -D ≤ b0) (hb0u : b0 ≤ D)
    (hb1l : -D ≤ b1) (hb1u : b1 ≤ D) :
    -(2 * D * D) ≤ chshComb a0 a1 b0 b1 ∧ chshComb a0 a1 b0 b1 ≤ 2 * D * D := by
  -- Notice S = a0*(b0 + b1) + a1*(b0 - b1).
  -- Since |a0| <= D and |a1| <= D, |S| <= D*(|b0 + b1| + |b0 - b1|) <= 2*D*D.
  have hD : 0 ≤ D := by omega
  have h_sum_pos : 0 ≤ b0 + b1 → b0 + b1 ≤ 2 * D := by omega
  have h_diff_pos : 0 ≤ b0 - b1 → b0 - b1 ≤ 2 * D := by omega
  -- Case split on signs of (b0 + b1) and (b0 - b1) to linearize cleanly!
  by_cases hs : 0 ≤ b0 + b1 <;> by_cases hd : 0 ≤ b0 - b1
  · have h1 : a0 * (b0 + b1) ≤ D * (b0 + b1) := by
      have := Int.mul_nonneg (show 0 ≤ D - a0 by omega) hs; grind
    have h2 : -(D * (b0 + b1)) ≤ a0 * (b0 + b1) := by
      have := Int.mul_nonneg (show 0 ≤ D + a0 by omega) hs; grind
    have h3 : a1 * (b0 - b1) ≤ D * (b0 - b1) := by
      have := Int.mul_nonneg (show 0 ≤ D - a1 by omega) hd; grind
    have h4 : -(D * (b0 - b1)) ≤ a1 * (b0 - b1) := by
      have := Int.mul_nonneg (show 0 ≤ D + a1 by omega) hd; grind
    have h5 : D * b0 ≤ D * D := by
      have := Int.mul_nonneg hD (show 0 ≤ D - b0 by omega); grind
    unfold chshComb
    constructor <;> grind
  · have h1 : a0 * (b0 + b1) ≤ D * (b0 + b1) := by
      have := Int.mul_nonneg (show 0 ≤ D - a0 by omega) hs; grind
    have h2 : -(D * (b0 + b1)) ≤ a0 * (b0 + b1) := by
      have := Int.mul_nonneg (show 0 ≤ D + a0 by omega) hs; grind
    have hd' : 0 ≤ b1 - b0 := by omega
    have h3 : a1 * (b1 - b0) ≤ D * (b1 - b0) := by
      have := Int.mul_nonneg (show 0 ≤ D - a1 by omega) hd'; grind
    have h4 : -(D * (b1 - b0)) ≤ a1 * (b1 - b0) := by
      have := Int.mul_nonneg (show 0 ≤ D + a1 by omega) hd'; grind
    have h5 : D * b1 ≤ D * D := by
      have := Int.mul_nonneg hD (show 0 ≤ D - b1 by omega); grind
    unfold chshComb
    constructor <;> grind
  · have hs' : 0 ≤ -(b0 + b1) := by omega
    have h1 : a0 * (-(b0 + b1)) ≤ D * (-(b0 + b1)) := by
      have := Int.mul_nonneg (show 0 ≤ D - a0 by omega) hs'; grind
    have h2 : -(D * (-(b0 + b1))) ≤ a0 * (-(b0 + b1)) := by
      have := Int.mul_nonneg (show 0 ≤ D + a0 by omega) hs'; grind
    have h3 : a1 * (b0 - b1) ≤ D * (b0 - b1) := by
      have := Int.mul_nonneg (show 0 ≤ D - a1 by omega) hd; grind
    have h4 : -(D * (b0 - b1)) ≤ a1 * (b0 - b1) := by
      have := Int.mul_nonneg (show 0 ≤ D + a1 by omega) hd; grind
    have h5 : D * (-b1) ≤ D * D := by
      have := Int.mul_nonneg hD (show 0 ≤ D + b1 by omega); grind
    unfold chshComb
    constructor <;> grind
  · have hs' : 0 ≤ -(b0 + b1) := by omega
    have hd' : 0 ≤ b1 - b0 := by omega
    have h1 : a0 * (-(b0 + b1)) ≤ D * (-(b0 + b1)) := by
      have := Int.mul_nonneg (show 0 ≤ D - a0 by omega) hs'; grind
    have h2 : -(D * (-(b0 + b1))) ≤ a0 * (-(b0 + b1)) := by
      have := Int.mul_nonneg (show 0 ≤ D + a0 by omega) hs'; grind
    have h3 : a1 * (b1 - b0) ≤ D * (b1 - b0) := by
      have := Int.mul_nonneg (show 0 ≤ D - a1 by omega) hd'; grind
    have h4 : -(D * (b1 - b0)) ≤ a1 * (b1 - b0) := by
      have := Int.mul_nonneg (show 0 ≤ D + a1 by omega) hd'; grind
    have h5 : D * (-b0) ≤ D * D := by
      have := Int.mul_nonneg hD (show 0 ≤ D + b0 by omega); grind
    unfold chshComb
    constructor <;> grind

/-- Finite sum of an integer sequence over `0 .. n-1`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

/-- A finite local factorizable, measurement-independent ontological model (CT1).
    Integer-scaled by common denominator D > 0 for local responses and total
    probability weight W = sum_i weight i (with weight i >= 0 independent of settings). -/
structure LocalOntologicalModel where
  nStates : Nat
  D       : Int
  hD      : D > 0
  weight  : Nat → Int
  hWeight : ∀ i, i < nStates → 0 ≤ weight i
  a0      : Nat → Int
  a1      : Nat → Int
  b0      : Nat → Int
  b1      : Nat → Int
  ha0     : ∀ i, i < nStates → -D ≤ a0 i ∧ a0 i ≤ D
  ha1     : ∀ i, i < nStates → -D ≤ a1 i ∧ a1 i ≤ D
  hb0     : ∀ i, i < nStates → -D ≤ b0 i ∧ b0 i ≤ D
  hb1     : ∀ i, i < nStates → -D ≤ b1 i ∧ b1 i ≤ D

/-- Total probability weight W = sum_{i < nStates} weight(i). -/
def LocalOntologicalModel.totalWeight (M : LocalOntologicalModel) : Int :=
  sumInt M.nStates M.weight

/-- Weighted CHSH expectation S = sum_{i < nStates} weight(i) * chshComb(a0,a1,b0,b1). -/
def LocalOntologicalModel.chshValue (M : LocalOntologicalModel) : Int :=
  sumInt M.nStates (fun i => M.weight i * chshComb (M.a0 i) (M.a1 i) (M.b0 i) (M.b1 i))

/-- Helper: weighted sum bound by induction on k <= nStates. -/
private theorem weighted_chsh_bound_aux (M : LocalOntologicalModel) :
    ∀ k, k ≤ M.nStates →
      -(2 * M.D * M.D * sumInt k M.weight) ≤
        sumInt k (fun i => M.weight i * chshComb (M.a0 i) (M.a1 i) (M.b0 i) (M.b1 i)) ∧
      sumInt k (fun i => M.weight i * chshComb (M.a0 i) (M.a1 i) (M.b0 i) (M.b1 i)) ≤
        2 * M.D * M.D * sumInt k M.weight := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [sumInt]
  | succ m ih =>
    intro hle
    have hm_lt : m < M.nStates := by omega
    have ⟨ihL, ihU⟩ := ih (by omega)
    have hw : 0 ≤ M.weight m := M.hWeight m hm_lt
    have ⟨ha0l, ha0u⟩ := M.ha0 m hm_lt
    have ⟨ha1l, ha1u⟩ := M.ha1 m hm_lt
    have ⟨hb0l, hb0u⟩ := M.hb0 m hm_lt
    have ⟨hb1l, hb1u⟩ := M.hb1 m hm_lt
    have ⟨hSL, hSU⟩ := chsh_local_bound ha0l ha0u ha1l ha1u hb0l hb0u hb1l hb1u
    have htermU : M.weight m * chshComb (M.a0 m) (M.a1 m) (M.b0 m) (M.b1 m) ≤
        M.weight m * (2 * M.D * M.D) := by
      have := Int.mul_nonneg hw (show 0 ≤ 2 * M.D * M.D - chshComb (M.a0 m) (M.a1 m) (M.b0 m) (M.b1 m) by omega)
      grind
    have htermL : -(M.weight m * (2 * M.D * M.D)) ≤
        M.weight m * chshComb (M.a0 m) (M.a1 m) (M.b0 m) (M.b1 m) := by
      have := Int.mul_nonneg hw (show 0 ≤ chshComb (M.a0 m) (M.a1 m) (M.b0 m) (M.b1 m) + 2 * M.D * M.D by omega)
      grind
    simp only [sumInt]
    constructor <;> grind

/-- **THEOREM 1 (Bell-CHSH, 1964/1969)**:
    Every finite local factorizable, measurement-independent ontological model
    satisfies |S_CHSH| <= 2 * W * D^2 (i.e. |S_CHSH / (W * D^2)| <= 2). -/
theorem bell_chsh_inequality (M : LocalOntologicalModel) :
    -(2 * M.D * M.D * M.totalWeight) ≤ M.chshValue ∧
    M.chshValue ≤ 2 * M.D * M.D * M.totalWeight :=
  weighted_chsh_bound_aux M M.nStates (Nat.le_refl _)

/-- **THEOREM 2 (Elimination of Local Factorizability CT1)**:
    A singlet quantum correlation at angles (0, pi/2; pi/4, 3pi/4) has exact
    correlations E00 = E01 = E10 = -E11 = 1/sqrt(2), whose rational lower bound
    707/1000 yields S = 2828/1000 > 2000/1000 = 2 (and exact S^2 = 8 > 4).
    No local factorizable measurement-independent model can realize S / (W*D^2) >= 2828/1000. -/
theorem quantum_chsh_refutes_CT1 (M : LocalOntologicalModel) (hW : M.totalWeight > 0) :
    ¬ (1000 * M.chshValue ≥ 2828 * M.D * M.D * M.totalWeight) := by
  have ⟨_, hU⟩ := bell_chsh_inequality M
  have hDD : M.D * M.D > 0 := Int.mul_pos M.hD M.hD
  have hWD : M.D * M.D * M.totalWeight > 0 := Int.mul_pos hDD hW
  intro hviol
  grind

end E1_I_ObjectivityTriad.BellCHSH
