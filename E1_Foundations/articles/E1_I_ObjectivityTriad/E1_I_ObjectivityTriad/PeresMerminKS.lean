/-
  E1_I_ObjectivityTriad.PeresMerminKS
  Algebraic Kochen-Specker no-go theorem (Theorem 2) via the 3x3 Peres-Mermin
  Magic Square: no noncontextual value assignment v : Fin 3 -> Fin 3 -> {-1, +1}
  can satisfy all six product constraints (3 rows = +1, cols 0,1 = +1, col 2 = -1).

  Pure Lean 4 core (ZERO Mathlib, ZERO sorry, ZERO custom axioms, ZERO native_decide).
-/
namespace E1_I_ObjectivityTriad.PeresMerminKS

/-- A dichotomous (+1 / -1) value assignment on the 3x3 Peres-Mermin grid. -/
def IsUnitValued (v : Fin 3 → Fin 3 → Int) : Prop :=
  ∀ i j : Fin 3, v i j = 1 ∨ v i j = -1

/-- Row product of row i. -/
def rowProd (v : Fin 3 → Fin 3 → Int) (i : Fin 3) : Int :=
  v i 0 * v i 1 * v i 2

/-- Column product of column j. -/
def colProd (v : Fin 3 → Fin 3 → Int) (j : Fin 3) : Int :=
  v 0 j * v 1 j * v 2 j

/-- The six algebraic operator-product constraints of the Peres-Mermin square. -/
structure SatisfiesPeresMermin (v : Fin 3 → Fin 3 → Int) : Prop where
  r0 : rowProd v 0 = 1
  r1 : rowProd v 1 = 1
  r2 : rowProd v 2 = 1
  c0 : colProd v 0 = 1
  c1 : colProd v 1 = 1
  c2 : colProd v 2 = -1

/-- Exact commutativity identity: product of all 3 row products equals product
    of all 3 column products for ANY 3x3 integer grid. -/
theorem prod_rows_eq_prod_cols (v : Fin 3 → Fin 3 → Int) :
    rowProd v 0 * rowProd v 1 * rowProd v 2 =
    colProd v 0 * colProd v 1 * colProd v 2 := by
  unfold rowProd colProd
  grind

/-- **THEOREM 2 (Kochen-Specker Algebraic No-Go — Peres-Mermin Magic Square)**:
    No noncontextual assignment v : Fin 3 -> Fin 3 -> Int (even without restricting
    to {-1, +1}!) can satisfy all six Peres-Mermin algebraic constraints. -/
theorem peres_mermin_no_noncontextual_assignment :
    ¬ ∃ v : Fin 3 → Fin 3 → Int, SatisfiesPeresMermin v := by
  rintro ⟨v, h⟩
  have hEq := prod_rows_eq_prod_cols v
  rw [h.r0, h.r1, h.r2, h.c0, h.c1, h.c2] at hEq
  omega

/-- Corollary specifically for dichotomous {-1, +1} noncontextual assignments. -/
theorem kochen_specker_dichotomous_nogo :
    ¬ ∃ v : Fin 3 → Fin 3 → Int, IsUnitValued v ∧ SatisfiesPeresMermin v := by
  rintro ⟨v, _, hpm⟩
  exact peres_mermin_no_noncontextual_assignment ⟨v, hpm⟩

/-- Explicit (+1 / -1) assignment satisfying 5 of the 6 Peres-Mermin constraints
    (all rows = +1, cols 0,1 = +1), proving no single constraint is inconsistent. -/
def allOnesGrid : Fin 3 → Fin 3 → Int := fun _ _ => 1

theorem five_of_six_constraints_satisfiable :
    IsUnitValued allOnesGrid ∧
    rowProd allOnesGrid 0 = 1 ∧ rowProd allOnesGrid 1 = 1 ∧ rowProd allOnesGrid 2 = 1 ∧
    colProd allOnesGrid 0 = 1 ∧ colProd allOnesGrid 1 = 1 := by
  refine ⟨fun _ _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩

end E1_I_ObjectivityTriad.PeresMerminKS
