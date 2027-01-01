/-
  E2_XIII_SMClosure.MagnetizedTorus
  Autonomous integer-cleared parameters for magnetized complex torus T^2 = C/Lambda
  area-flux potentials (Theorem 1) and Wilson-line harmonics (Proposition 1).
  Uses exact integer-cleared inequalities (valid over any ordered field Q / R)
  with zero external dependencies and zero axioms.
-/

namespace E2_XIII_SMClosure

/-- Exact homogeneous local one-loop (F^2 + F^4 + Casimir) potential parameters on T^2.
    For area A > 0 and integer/positive flux M >= 1:
      V(A, M) = Lambda6 * A + c2 * M^2 / A - cL * M^3 / A^2 + c4 * M^4 / A^3 + cBulk / A^2.
    Clearing A^3 > 0 gives the exact numerator polynomial:
      A^3 * V(A, M) = Lambda6 * A^4 + c2 * M^2 * A^2 - cL * M^3 * A + c4 * M^4 + cBulk * A. -/
structure TorusFluxParams where
  Lambda6 : Int
  c2      : Int
  cL      : Int
  c4      : Int
  cBulk   : Int
  h_L6    : Lambda6 > 0
  h_c2    : c2 > 0
  h_c4    : c4 > 0
  h_cBulk : cBulk ≥ 0

/-- Exact cleared numerator A^3 * V(A, M) (preserving strict inequalities whenever A > 0). -/
def clearedFluxEnergy (p : TorusFluxParams) (A M : Int) : Int :=
  p.Lambda6 * A * A * A * A
  + p.c2 * M * M * A * A
  - p.cL * M * M * M * A
  + p.c4 * M * M * M * M
  + p.cBulk * A

/-- Exact cleared magnetic part A^3 * Delta V_mag(A, M). -/
def clearedMagPart (c2 cL c4 A M : Int) : Int :=
  c2 * M * M * A * A - cL * M * M * M * A + c4 * M * M * M * M

/-- Exact leading Wilson-line harmonic potential V(x) = 2 * C_adj * x^2 + A * x - C_adj,
    where x = cos(2 pi y_w) in [-1, 1]. -/
structure WilsonHarmonicParams where
  A     : Int
  C_adj : Int

def wilsonPotential (p : WilsonHarmonicParams) (x : Int) : Int :=
  2 * p.C_adj * x * x + p.A * x - p.C_adj

/-- Rational point x = num / den (den > 0) evaluated with cleared denominator den^2 > 0:
    den^2 * V(num / den) = 2 * C_adj * num^2 + A * num * den - C_adj * den^2. -/
def clearedWilsonPotential (p : WilsonHarmonicParams) (num den : Int) : Int :=
  2 * p.C_adj * num * num + p.A * num * den - p.C_adj * den * den

end E2_XIII_SMClosure
