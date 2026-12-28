# Fidelity audit: Effective-Hamiltonian-Flat-Part

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex:1207–1211, 1253–1306` (Tran2021, author source).

For every continuous periodic V on the torus with minimum zero, H(y,p)=|p|²/2−V(y). If its zero set in the closed unit cell is compactly contained in the open cell, Hbar has a flat minimum zero. The proof gives r>0 depending on V and dimension such that Hbar(p)=0 for every |p|≤r. The characterization of a minimum level by all global minimizers is an auxiliary elementary equivalence.

## Binder and hypothesis inventory

Rows shared by several listed targets apply to every occurrence; target-specific rows are identified.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | source |
| equivalence: f : ℝⁿ → ℝ | ruled (plan.md section 14) |
| equivalence: p₀ : ℝⁿ | source |
| equivalence: hmin : IsMinOn f univ p₀ | source |
| equivalence: all q in the global minimum inequality | source |
| mechanical targets: V : ℝⁿ → ℝ | source |
| hV : Continuous V | source |
| hVnn : ∀ y, 0 ≤ V y | source |
| y₀ : ℝⁿ | source |
| hy₀ : V y₀ = 0 | source |
| htrap : zeros in the closed cell lie in the open cell | source |
| htrap: y : ℝⁿ | source |
| htrap: every i : Fin n lies in [0,1] coordinatewise | source |
| htrap: V y = 0 | source |
| htrap conclusion: every i : Fin n lies in (0,1) | source |
| conclusion r : ℝ and 0 < r, chosen before p | source |
| conclusion p : ℝⁿ and ‖p‖ < r | source |
| hH : IsPeriodicCoerciveHamiltonian for the indicated Hamiltonian | standing |
| hH.continuous : joint continuity | standing |
| hH.periodic : all integer shifts k, positions y and momenta p | standing |
| hH.coercive : ∀ M, ∃ R, ∀ y,p, R≤‖p‖ → M≤H(y,p) | standing |
| effectiveHamiltonian: chosen cell constant c | source |
| IsCellConstant: witness v : ℝⁿ → ℝ | source |
| IsCellConstant: Continuous v | source |
| IsCellConstant: IsPeriodic v | source |
| IsPeriodic: every integer shift k and position y | standing |
| IsCellConstant: IsCellSolution at the specified momentum and level | source |
| IsCellSolution: static subsolution inequality for every y and supergradient q | source |
| IsCellSolution: static supersolution inequality for every y and subgradient q | source |
| Fréchet differential tests: every positive error η and sufficiently close point z | source |
| HasFlatPartAtMin: all comparison points q for each candidate minimizer p | source |
| HasFlatPartAtMin: nonempty interior of the global minimizer set | source |

## Source against note; note against Lean

The six-target challenge separates the three declarations audited here from the splitting example. The signatures at `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianFlatParts.lean:26`, `:35`, and `:47` match their production statements at `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianFlatParts.lean:131`, `:152`, and `:338`. I inspected the source signatures and the minimum-set equivalence proof. No added proof-only condition is hidden in the targets.

Continuity makes the zero set in the closed cell compact. Containment of that compact set in the open cube is exactly the book's compact containment. Periodicity of V follows by applying hH.periodic at momentum zero, and the separate hV is redundant with hH.continuous, not a restriction. Nonnegativity plus an attained zero is exactly min V=0. The ball in the target is open, whereas the proof in the book provides a closed small ball; shrinking the radius recovers that formulation, so no endpoint content is lost.

For the auxiliary equivalence and its section-14 generalization: any global minimizer p and p₀ have equal values by the two inequalities. Conversely f(p)=f(p₀) transfers the minimum inequality at p₀ to p. The minimum sets agree pointwise for arbitrary f, so their interiors agree. This is a direct unpacking of Definition 4.22, not a substitute for Theorem 4.23.

## Constants, definitions, and traps

The radius r may depend on n,V,hH (proof arguments have no mathematical variability), and is chosen before every momentum p. It does not depend on p. The separate flatness theorem actually concludes interior of the global minimizer set, not mere constancy at an unspecified level; mechanical-minimum theory gives Hbar≥Hbar(0)=0.

The effective Hamiltonian in `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:74` uses Classical.epsilon, but hH puts it in the existence-and-uniqueness regime, witnessed by `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485`–`:504`. It is not a default value. Cell solutions use both Fréchet differential inequalities, with continuity and periodicity explicitly present in the cell-constant predicate. There is no unguarded gradient or integral in these statements. HasFlatPartAtMin uses actual global minimizers, not an infimum fallback. The cutoff argument does require support strictly inside the open cell; that is supplied by the trapping condition and compact containment, not confused with restricted-measure support.

Satisfiability: V(y)=Σᵢ(1+cos(2πyᵢ)) has precisely the cell-centre zeros for positive n, is nonnegative and periodic. In n=0, the sole potential with a zero is zero, the coordinate conditions are empty, and the effective Hamiltonian is zero on a singleton, whose interior is itself. Thus the extra dimension is harmless. All hypotheses have standard mathematical meanings; scalar duality, infinite-dimensional vector targets and L¹ weak compactness do not enter.

Verdict: PASS

Mechanical warnings: `mfg.py coherence` reported 1421 notes, 0 problems, plus the informational 349 upstream declarations without notes. No zero-argument Prop warning was printed. The inspected closure has no fixed theorem assumed as a Prop field. Final form verification is `mfg.py audit-form`; no new build or proof audit is claimed.
