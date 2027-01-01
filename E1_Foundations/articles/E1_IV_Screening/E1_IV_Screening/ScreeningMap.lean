/-
ScreeningMap.lean — Pure Lean 4 formalization of Definition 1, §2.2, Theorem 1(iii),
and Proposition 12 (Habitat Incompatibility):
  1. Explicit distinction between surjective record projection (`RecordProjection`)
     and non-injective, non-surjective descriptive coarse-graining (`EnsembleScreening`).
  2. Non-injectivity implies non-invertibility (no left inverse) and nontrivial
     equivalence fiber multiplicity (Definitions 1.1 and Proposition 3).
  3. Equivariant fiber partition invariance and intra-fiber blindness (Theorem 1(iii)).
  4. Stationary one-body operator indistinguishability (§2.2).
  5. Formal Habitat Incompatibility (Proposition 12): no injective additive map
     can intertwine genuinely non-additive substrate evolution with additive descriptive evolution.

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace E1_IV_Screening

/-- Record projection `Pi_rec : G -> L` onto realized macroscopic records:
    surjective onto realized records (every realized record has a substrate preimage). -/
structure RecordProjection (G L : Type) where
  piRec : G → L
  h_surj : ∀ r : L, ∃ g : G, piRec g = r

/-- Descriptive coarse-graining `Pi_ens : G -> D` into a formal linear habitat `D`:
    explicitly BOTH non-injective (Def. 1.1) and non-surjective (Def. 1.2,
    e.g. macroscopic pointer superpositions without single-basin substrate preimages). -/
structure EnsembleScreening (G D : Type) where
  piEns : G → D
  h_non_inj : ∃ g1 g2 : G, g1 ≠ g2 ∧ piEns g1 = piEns g2
  h_non_surj : ∃ d : D, ∀ g : G, piEns g ≠ d

/-- **Definition 1.1a (No Exact Left Inverse Under Screening)**.
    Any non-injective coarse-graining `pi : G -> D` admits no exact reconstruction
    map `inv : D -> G` recovering every substrate state `g` from `pi g`. -/
theorem non_injective_no_left_inverse
    {G D : Type} (pi : G → D)
    (h_non_inj : ∃ g1 g2 : G, g1 ≠ g2 ∧ pi g1 = pi g2) :
    ¬ ∃ inv : D → G, ∀ g : G, inv (pi g) = g := by
  rintro ⟨inv, h_inv⟩
  rcases h_non_inj with ⟨g1, g2, hne, heq⟩
  have h1 := h_inv g1
  have h2 := h_inv g2
  rw [heq] at h1
  exact hne (h1.symm.trans h2)

/-- **Definition 1.1b (Nontrivial Equivalence Fiber Multiplicity)**.
    Non-injectivity guarantees the existence of a descriptive state `d : D` whose
    screening fiber `pi^{-1}(d)` contains at least two distinct substrate states. -/
theorem non_injective_fiber_multiplicity
    {G D : Type} (pi : G → D)
    (h_non_inj : ∃ g1 g2 : G, g1 ≠ g2 ∧ pi g1 = pi g2) :
    ∃ d : D, ∃ g1 g2 : G, g1 ≠ g2 ∧ pi g1 = d ∧ pi g2 = d := by
  rcases h_non_inj with ⟨g1, g2, hne, heq⟩
  exact ⟨pi g1, g1, g2, hne, rfl, heq.symm⟩

/-- **Definition 1.2 (No Right Inverse / Section Under Non-Surjective Screening)**.
    Any non-surjective screening map `pi : G -> D` admits NO section `sec : D -> G`
    satisfying `pi (sec d) = d` for all formal states `d : D` (formal states outside
    `im(pi)` cannot be lifted back to single substrate configurations). -/
theorem non_surjective_no_right_inverse
    {G D : Type} (pi : G → D)
    (h_non_surj : ∃ d : D, ∀ g : G, pi g ≠ d) :
    ¬ ∃ sec : D → G, ∀ d : D, pi (sec d) = d := by
  rintro ⟨sec, h_sec⟩
  rcases h_non_surj with ⟨d, hd⟩
  exact hd (sec d) (h_sec d)

/-- **Theorem 1(iii) (Equivariant Fiber Partition and Intra-Fiber Blindness)**.
    If `pi` intertwines substrate flow `Phi` with descriptive evolution `U`
    (`pi (Phi g) = U (pi g)`), then:
    (1) `Phi` maps equivalent substrate configurations into the same evolved fiber;
    (2) every descriptive observable `O : D -> Int` is strictly blind to intra-fiber
        differences at every step of the evolution. -/
theorem equivariant_fiber_blindness
    {G D : Type} (pi : G → D) (Phi : G → G) (U : D → D)
    (h_inter : ∀ g, pi (Phi g) = U (pi g))
    (g1 g2 : G) (h_same_fiber : pi g1 = pi g2) :
    pi (Phi g1) = pi (Phi g2)
    ∧ ∀ (O : D → Int), O (pi (Phi g1)) = O (pi (Phi g2)) := by
  have h_eq : pi (Phi g1) = pi (Phi g2) := by
    rw [h_inter g1, h_inter g2, h_same_fiber]
  exact ⟨h_eq, fun O => congrArg O h_eq⟩

/-- Iterate a one-body operator `k` times (`H^k v`). -/
def iterOp {α : Type} (op : α → α) : Nat → α → α
  | 0, v => v
  | k + 1, v => op (iterOp op k v)

/-- **Section 2.2 (Stationary One-Body All-Powers Spectral Indistinguishability)**.
    If a linearized soliton operator and an external-potential linear operator agree
    pointwise on every state (`∀ v, H_sol v = H_ext v`), then ALL spectral powers
    `H_sol^k v = H_ext^k v` coincide identically for every `k : Nat` and every vector `v`. -/
theorem stationary_operator_indistinguishability
    {α : Type} (H_sol H_ext : α → α)
    (h_pointwise : ∀ v : α, H_sol v = H_ext v) :
    ∀ (k : Nat) (v : α), iterOp H_sol k v = iterOp H_ext k v := by
  intro k
  induction k with
  | zero => intro v; rfl
  | succ n ih =>
    intro v
    simp only [iterOp]
    rw [ih v, h_pointwise]

/-- **Proposition 12 (Formal Habitat Incompatibility)**.
    Let `(G, addG)` carry a genuinely nonlinear (non-additive) evolution `T : G -> G`
    and let `(D, addD)` carry an additive linear evolution `U : D -> D`.
    Then NO injective additive map `pi : G -> D` can intertwine `T` and `U`.
    Equivalently, any exact linear descriptive representation `U` of nonlinear
    substrate dynamics `T` must drop injectivity or additivity (structural screening). -/
theorem habitat_incompatibility_prop12
    {G D : Type} (addG : G → G → G) (addD : D → D → D)
    (T : G → G) (U : D → D) (pi : G → D)
    (hT_nonadd : ∃ x y : G, T (addG x y) ≠ addG (T x) (T y))
    (hU_add : ∀ a b : D, U (addD a b) = addD (U a) (U b))
    (hpi_add : ∀ x y : G, pi (addG x y) = addD (pi x) (pi y))
    (hpi_inj : ∀ x y : G, pi x = pi y → x = y) :
    ¬ (∀ g : G, pi (T g) = U (pi g)) := by
  intro h_inter
  rcases hT_nonadd with ⟨x, y, h_neq⟩
  have h_eq : pi (T (addG x y)) = pi (addG (T x) (T y)) := by
    calc
      pi (T (addG x y))
          = U (pi (addG x y)) := h_inter (addG x y)
      _   = U (addD (pi x) (pi y)) := by rw [hpi_add x y]
      _   = addD (U (pi x)) (U (pi y)) := hU_add (pi x) (pi y)
      _   = addD (pi (T x)) (pi (T y)) := by rw [← h_inter x, ← h_inter y]
      _   = pi (addG (T x) (T y)) := (hpi_add (T x) (T y)).symm
  exact h_neq (hpi_inj _ _ h_eq)

/-- **Theorem 1(iii) Unital Purity Contraction (2-State Bistochastic Channel)**:
    Under any 2-state doubly stochastic (unital, trace-preserving) transition matrix
    `[[a, b], [b, a]]` with `a >= 0, b >= 0, D = a + b > 0`, the updated populations
    `p1' = a*p1 + b*p2`, `p2' = b*p1 + a*p2` obey the exact algebraic identity:
      `D^2 * (p1^2 + p2^2) - ((p1')^2 + (p2')^2) = 2 * a * b * (p1 - p2)^2 >= 0`.
    Hence unital coarse-graining NEVER increases purity (equivalently never decreases
    linear/Rényi-2 entropy), with strict contraction whenever `a > 0, b > 0, p1 != p2`. -/
theorem bistochastic_unital_purity_contraction
    (a b p1 p2 : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let D := a + b
    let p1' := a * p1 + b * p2
    let p2' := b * p1 + a * p2
    D * D * (p1 * p1 + p2 * p2) - (p1' * p1' + p2' * p2') = 2 * a * b * (p1 - p2) * (p1 - p2)
    ∧ p1' * p1' + p2' * p2' ≤ D * D * (p1 * p1 + p2 * p2)
    ∧ ((0 < a ∧ 0 < b ∧ p1 ≠ p2) → p1' * p1' + p2' * p2' < D * D * (p1 * p1 + p2 * p2)) := by
  dsimp only
  have hid : (a + b) * (a + b) * (p1 * p1 + p2 * p2)
      - ((a * p1 + b * p2) * (a * p1 + b * p2) + (b * p1 + a * p2) * (b * p1 + a * p2))
      = 2 * a * b * (p1 - p2) * (p1 - p2) := by grind
  have hsq : 0 ≤ (p1 - p2) * (p1 - p2) := by
    by_cases h : 0 ≤ p1 - p2
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(p1 - p2) := by omega
      have := Int.mul_nonneg hn hn; grind
  have hab : 0 ≤ 2 * a * b := by
    have := Int.mul_nonneg ha hb; grind
  have hdiff : 0 ≤ 2 * a * b * ((p1 - p2) * (p1 - p2)) := Int.mul_nonneg hab hsq
  refine ⟨hid, by grind, ?_⟩
  rintro ⟨ha', hb', hne⟩
  have hab' : 0 < 2 * a * b := by
    have := Int.mul_pos ha' hb'; grind
  have hsq' : 0 < (p1 - p2) * (p1 - p2) := by
    by_cases h : 0 < p1 - p2
    · exact Int.mul_pos h h
    · have hn : 0 < -(p1 - p2) := by omega
      have := Int.mul_pos hn hn; grind
  have hpos : 0 < 2 * a * b * ((p1 - p2) * (p1 - p2)) := Int.mul_pos hab' hsq'
  grind

end E1_IV_Screening
