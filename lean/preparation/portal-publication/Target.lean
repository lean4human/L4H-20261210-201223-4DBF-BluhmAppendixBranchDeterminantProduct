import Mathlib

/-- The first numerator term in the two branches on pp. 54–55. -/
noncomputable def bluhmC6Zeta1 (θ : ℝ) : ℝ :=
  12 * (2 + Real.sqrt 3) * Real.sin θ - 4 * Real.sqrt 3

/-- The radical term in the two branch numerators. -/
noncomputable def bluhmC6Zeta2 (θ : ℝ) : ℝ :=
  let r := Real.sqrt 3
  let η1 := 12 + 7 * r
  let η2 := 54 + 31 * r
  Real.sqrt 6 * Real.sqrt
    (8 * η1 * Real.sin θ + 6 * η1 * Real.sin (2 * θ) + 6 * η2 * Real.cos θ +
      6 * (2 + r) * Real.cos (2 * θ) + 181 * r + 318)

/-- The common denominator of the two branches. -/
noncomputable def bluhmC6Zeta3 (θ : ℝ) : ℝ :=
  -6 * Real.sin θ + 12 * (2 + Real.sqrt 3) * Real.cos θ + 14 * Real.sqrt 3 + 21

noncomputable def bluhmC6BetaMinus (θ : ℝ) : ℝ :=
  (bluhmC6Zeta1 θ - bluhmC6Zeta2 θ) / bluhmC6Zeta3 θ

noncomputable def bluhmC6BetaPlus (θ : ℝ) : ℝ :=
  (bluhmC6Zeta1 θ + bluhmC6Zeta2 θ) / bluhmC6Zeta3 θ

/-- The coefficient α on p. 54, evaluated at the chosen β. -/
noncomputable def bluhmC6Alpha (β : ℝ) : ℝ :=
  2 / (6 + 4 * Real.sqrt 3 + Real.sqrt 3 * β ^ 2)

/-- The real symmetric matrix on p. 55, with β specifying the branch. -/
noncomputable def bluhmC6 (θ β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let α := bluhmC6Alpha β
  let topLeft := (-Real.cos θ + 2 * α + 1) / 2
  let offDiagonal := (-Real.sin θ + 2 * α * β + 2 / Real.sqrt 3 - 1) / 2
  let bottomRight := (Real.cos θ + 2 * α * β ^ 2 - 1) / 2
  Matrix.of ![![topLeft, offDiagonal], ![offDiagonal, bottomRight]]

/-- Bluhm, Evert, Klep, Magron and Nechita, Remark A.2, second observation. -/
def wishpool_target_prop : Prop :=
  ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
    (bluhmC6 θ (bluhmC6BetaMinus θ)).det * (bluhmC6 θ (bluhmC6BetaPlus θ)).det ≤ 0
