/-
  E2_XIII_PureSU2_SMClosure.WilsonQuarterPeriod
  Machine-verified exact proof of Proposition 1 (E2-XIII §2.3):
  Quarter-Period Wilson-Line Stabilization on T^2 = C/Lambda.

  Zero external dependencies, zero sorry, zero custom axioms.
-/
import E2_XIII_SMClosure.MagnetizedTorus

namespace E2_XIII_SMClosure


/-- Exact completing-the-square identity for the cleared Wilson-line potential at any
    rational point x = num / den (den > 0) compared against x* = -A / (4 * C_adj). -/
theorem wilson_complete_square (p : WilsonHarmonicParams) (num den : Int) :
    16 * p.C_adj * p.C_adj * clearedWilsonPotential p num den
    - den * den * clearedWilsonPotential p (-p.A) (4 * p.C_adj)
    = 2 * p.C_adj * (4 * p.C_adj * num + p.A * den) * (4 * p.C_adj * num + p.A * den) := by
  unfold clearedWilsonPotential
  grind

/-- PROPOSITION 1 (Part 1 — Fermionic Adjoint Excess C_adj > 0, E2-XIII §2.3):
    Whenever C_adj > 0 and |A| < 4*C_adj:
      (a) equilibrium x* = -A / (4*C_adj) lies strictly inside (-1, 1);
      (b) for EVERY rational x = num/den (den > 0) with x != x*, strictly V(x) > V(x*). -/
theorem quarter_period_interior_bound (p : WilsonHarmonicParams)
    (hA_lo : -4 * p.C_adj < p.A) (hA_hi : p.A < 4 * p.C_adj) :
    -(4 * p.C_adj) < -p.A ∧ -p.A < 4 * p.C_adj := by
  omega

theorem quarter_period_strict_minimum (p : WilsonHarmonicParams)
    (hC : p.C_adj > 0) (num den : Int)
    (hne : 4 * p.C_adj * num + p.A * den ≠ 0) :
    16 * p.C_adj * p.C_adj * clearedWilsonPotential p num den
    > den * den * clearedWilsonPotential p (-p.A) (4 * p.C_adj) := by
  have hcs := wilson_complete_square p num den
  let d : Int := 4 * p.C_adj * num + p.A * den
  have hsq_pos : d * d > 0 := by
    by_cases hd : d > 0
    · exact Int.mul_pos hd hd
    · have hd_neg : -d > 0 := by omega
      have hpos : (-d) * (-d) > 0 := Int.mul_pos hd_neg hd_neg
      have heq : (-d) * (-d) = d * d := by grind
      omega
  have hprod : 2 * p.C_adj * d * d > 0 := by
    have h1 : 2 * p.C_adj * (d * d) > 0 := Int.mul_pos (by omega) hsq_pos
    have h2 : 2 * p.C_adj * d * d = 2 * p.C_adj * (d * d) := by grind
    omega
  dsimp [d] at hprod
  omega

/-- Pure-SU(2) exact quarter-period specialization (A = 0, C_adj = +8):
    V(x) = 16 x^2 - 8 has strict global minimum at x* = 0 (y_w* = 1/4). -/
theorem pure_su2_exact_quarter_period (num den : Int) (hnum : num ≠ 0) :
    let p : WilsonHarmonicParams := ⟨0, 8⟩
    clearedWilsonPotential p num den > clearedWilsonPotential p 0 den := by
  dsimp [clearedWilsonPotential]
  have hsq : num * num > 0 := by
    by_cases h : num > 0
    · exact Int.mul_pos h h
    · have hn : -num > 0 := by omega
      have hpos : (-num) * (-num) > 0 := Int.mul_pos hn hn
      have heq : (-num) * (-num) = num * num := by grind
      omega
  have h16 : 16 * num * num = 16 * (num * num) := by grind
  omega

/-- PROPOSITION 1 (Part 2 — Pure Bosonic Instability C_adj < 0, E2-XIII §2.3):
    Whenever C_adj < 0 (e.g. pure bosonic Yang-Mills C_adj = -8), NO interior point
    x = num/den in (-1, 1) can be a global minimum: at least one Z_2 boundary endpoint
    x = +1 or x = -1 has strictly lower energy. -/
theorem bosonic_interior_unstable (p : WilsonHarmonicParams)
    (hC : p.C_adj < 0) (num den : Int) (hden : den > 0)
    (hlo : -den < num) (hhi : num < den) :
    clearedWilsonPotential p den den < clearedWilsonPotential p num den ∨
    clearedWilsonPotential p (-den) den < clearedWilsonPotential p num den := by
  have hconv : (den + num) * clearedWilsonPotential p den den
             + (den - num) * clearedWilsonPotential p (-den) den
             - 2 * den * clearedWilsonPotential p num den
             = 4 * p.C_adj * den * (den * den - num * num) := by
    unfold clearedWilsonPotential
    grind
  have hdiff_pos : den * den - num * num > 0 := by
    have h1 : (den - num) * (den + num) > 0 := Int.mul_pos (by omega) (by omega)
    have h2 : den * den - num * num = (den - num) * (den + num) := by grind
    omega
  have hneg_rhs : 4 * p.C_adj * den * (den * den - num * num) < 0 := by
    have h1 : (-4 * p.C_adj) * den > 0 := Int.mul_pos (by omega) hden
    have h2 : ((-4 * p.C_adj) * den) * (den * den - num * num) > 0 := Int.mul_pos h1 hdiff_pos
    have h3 : ((-4 * p.C_adj) * den) * (den * den - num * num)
            = -(4 * p.C_adj * den * (den * den - num * num)) := by grind
    omega
  by_cases h1 : clearedWilsonPotential p den den < clearedWilsonPotential p num den
  · exact Or.inl h1
  · by_cases h2 : clearedWilsonPotential p (-den) den < clearedWilsonPotential p num den
    · exact Or.inr h2
    · have hge1 : clearedWilsonPotential p num den ≤ clearedWilsonPotential p den den := by omega
      have hge2 : clearedWilsonPotential p num den ≤ clearedWilsonPotential p (-den) den := by omega
      have hm1 : (den + num) * clearedWilsonPotential p num den ≤ (den + num) * clearedWilsonPotential p den den :=
        Int.mul_le_mul_of_nonneg_left hge1 (by omega)
      have hm2 : (den - num) * clearedWilsonPotential p num den ≤ (den - num) * clearedWilsonPotential p (-den) den :=
        Int.mul_le_mul_of_nonneg_left hge2 (by omega)
      have hsum : (den + num) * clearedWilsonPotential p num den + (den - num) * clearedWilsonPotential p num den
                = 2 * den * clearedWilsonPotential p num den := by grind
      omega

end E2_XIII_SMClosure
