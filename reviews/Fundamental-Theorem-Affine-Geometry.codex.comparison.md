# Fidelity comparison: Fundamental-Theorem-Affine-Geometry

## Source reconstruction — recorded before reading Lean

Source: `literature/books/Tran2021/appendix-L-characterization.tex:301–308`, cited as `tranHamiltonJacobiEquationsTheory2021`. The source text was read in the main checkout because this worktree has no literature directory.

Lemma C.9: for every integer m≥2 and every injective G:Rᵐ→Rᵐ that sends each entire straight line onto a straight line, there exists an invertible real m×m matrix B with G(x)=G(0)+Bx for every x. B depends on G and m, not x. No continuity or surjectivity assumption on G is stated. The dimension lower bound is essential: in dimension one an arbitrary nonlinear bijection preserves the unique line.

Verdict: PASS

All three targets express the full affine-geometry theorem. The abstract finite-dimensional formulation transports exactly to coordinates and introduces no additional regularity or surjectivity assumption.

## Source against note; note against Lean

The note distinguishes the abstract result from its matrix specialization and spells out “maps lines to lines” as equality of the entire image with a nondegenerate line. This is the source's reading, not mere containment. Injectivity and dimension at least two are retained. The matrix conclusion has one invertible B working for all x; the translation is G(0), not an independently x-dependent witness.

Compared the three signatures in `lean/AnalysisBase/Convex/AffineCollineation.lean:509`, `:571`, `:590` with `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean:72`, `:86`, `:103`. They agree. `IsUnit B.det` over ℝ is precisely nonzero determinant. `EuclideanSpace.equiv` transports coordinates; it does not change the Euclidean points or introduce an assumed theorem. `AffineEquiv` contains an affine map and inverse laws in the conclusion, not as an assumption on G.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| `V : Type*` in the abstract theorem | ruled (plan.md, section 14, reusable vector-space setting) |
| `[AddCommGroup V]` | typing |
| `[Module ℝ V]` | typing |
| `[FiniteDimensional ℝ V]` | source |
| `hdim : 2 ≤ Module.finrank ℝ V` | source |
| `m : ℕ` in both Euclidean theorems | source |
| `hm : 2 ≤ m` | source |
| `G : V → V` or Euclidean endomap | source |
| `hG_inj : Function.Injective G` | source |
| `hG_line`, equality of each line image with a line | source |
| `x` in the line-image hypothesis | source |
| `y` in the line-image hypothesis | source |
| `x ≠ y`, nondegenerate source line | source |
| Existential endpoint `a` of image line | source |
| Existential endpoint `b` of image line | source |
| `a ≠ b`, nondegenerate image line | source |
| Existential `A : V ≃ᵃ[ℝ] V` in affine-equivalence conclusions | source |
| Existential real matrix `B` and `IsUnit B.det` in matrix conclusion | source |
| Universal `x` in the conclusion | source |


There are no project-defined structures in these statement closures. The group and module typeclasses state the ordinary vector-space laws; finite dimensionality is explicit, so `finrank` cannot silently use its infinite-dimensional fallback.

## Independent proof sketch and permitted generality

For the abstract version choose a real basis and identify V linearly with ℝᵐ. Conjugation transports injectivity and line-image equality. The coordinate theorem gives an affine bijection, which transports back. This justifies the section 14 classification and its identified use in the parameter-space proof of the Legendre characterization.

For the underlying affine-geometry claim, subtract G(0). Images of planes are planes: build the plane from unions of lines through points of two independent axes; injectivity prevents their images collapsing into a line. Disjoint parallel coplanar lines remain disjoint coplanar lines and hence parallel. Parallelograms then give additivity for independent vectors, and an auxiliary independent vector gives it for dependent vectors. On each line through zero the map is scalar-semilinear; comparing independent directions gives one scalar map σ, and additivity plus composition of scalar multiplication makes σ a unital field endomorphism of ℝ. Positive reals are nonzero squares, so σ preserves order; it fixes rationals, and density forces σ=id. The resulting real-linear endomorphism is injective and therefore bijective in finite dimension. This proves the abstract claim without assuming continuity.

## Vacuity, witnesses, definitions and traps

The identity and every affine bijection satisfy the premises. The nonlinear bijection t↦t³ in dimension one confirms why the lower bound is needed. A and B depend on G and the space/basis, never on x. Neither a derivative nor an integral nor a conditionally complete real extremum occurs. Lines mean affine spans of distinct points, not bounded segments. No representative, arbitrary-choice value, compact-support assertion, scalar L∞ duality, or weak L¹ compactness is involved. The targets are readable and retain invertibility, so none is merely an intermediate collinearity lemma.

## Mechanical checks

`mfg.py coherence` emitted no statement warnings, including no argument-free `Prop` warning. It reported an out-of-date `docs/ledger.csv` (1445 notes, one problem) and an aggregate upstream-note count; no records were rewritten. This audit checks source fidelity, not a fresh build. No other auditor's comparison was read. The form is checked with `mfg.py audit-form`.
