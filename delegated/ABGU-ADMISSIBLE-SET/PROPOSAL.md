# Proposal: ABGU-ADMISSIBLE-SET

All in `Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet`, namespace
`RankingMFPChallenge.Existence`. `W hT q := RectW1p0 hT zero_lt_one q`, `q : ℝ≥0∞` with `[Fact (1 ≤ q)]`.

1. `admissibleSet` (admissible_sets, l. 991-996): `M₀⁺ = {w ∈ W | w_x + φ⁰_x ≥ 0 a.e.}`.
   `def admissibleSet (T : ℝ) (hT : 0 < T) (q : ℝ≥0∞) [Fact (1 ≤ q)] (m₀ mT : ℝ → ℝ) : Set (W hT q)`
2. `admissibleSet_nonempty` (Prop. 3.10): `(hT : 0 < T) (q) [Fact (1 ≤ q)] (hdata : HypothesisData m₀ mT) : (admissibleSet T hT q m₀ mT).Nonempty`
3. `isClosed_admissibleSet`: same hypotheses, `IsClosed (admissibleSet T hT q m₀ mT)`.
4. `convex_admissibleSet`: `Convex ℝ (admissibleSet T hT q m₀ mT)` (no `hdata`).
5. `SPlus T m₀ mT : Set (SpaceTime → ℝ)`: `C¹` on `closedRect T`, `0` on `boundaryRect T`,
   `0 < partialX T w + partialX T φ⁰` on `closedRect T`.
6. `isTestPotential_iff_sub_phi0_mem_SPlus (hT) (hdata) (η) : IsTestPotential T m₀ mT η ↔ η - phi0 T m₀ mT ∈ SPlus T m₀ mT`.
7. `SPlus.toW hT q (hw : w ∈ SPlus T m₀ mT) : W hT q`; `SPlus.toW_mem_admissibleSet : SPlus.toW hT q hw ∈ admissibleSet T hT q m₀ mT`.
