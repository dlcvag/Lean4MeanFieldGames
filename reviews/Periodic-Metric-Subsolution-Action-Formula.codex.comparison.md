# Fidelity comparison (codex)

## Source reconstruction — written before opening the note or Lean

Source: Tran, *Hamilton–Jacobi Equations: Theory and Applications*, bibliography key
`tranHamiltonJacobiEquationsTheory2021`, `literature/books/Tran2021/chapter-weakkam.tex`.
The chapter's standing assumptions (lines 17–29) are a C² Hamiltonian on
Tⁿ × Rⁿ with θI ≤ D²ppH ≤ θ⁻¹I for some θ > 0, and its Legendre-dual
Lagrangian with corresponding two-sided uniform Hessian bounds. All spatial
functions are periodic, all paths are torus paths (their lifts can wind), P = 0,
and c = H̄(0) is the critical cell constant, not an arbitrary level. Viscosity
subsolutions are Lipschitz; S(x,y) is the supremum of v(x)−v(y) over all such
critical subsolutions (lines 1461–1476). The Aubry set consists of vertices y
for which S(·,y) is a global viscosity solution (lines 1510–1516).

Theorem 7.41 (lines 1780–1796): for every x,y in Tⁿ, S(x,y) is the infimum over every duration t>0 and every absolutely continuous torus path from y to x of the integral of L+c. No homotopy class is excluded. Infinite positive actions cannot lower this infimum. The source has no extra witness or constant allowed to depend on the path.

## Binders and expanded hypotheses

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `n : ℕ` | standing | Dimension; the singleton case n = 0 is harmless, as checked below. |
| `θ : ℝ` | standing | Uniform Hessian constant, named explicitly. |
| `L : ℝⁿ → ℝⁿ → ℝ` | standing | The source Legendre Lagrangian, in Euclidean lifts. |
| `hL : IsPeriodicTonelli L θ` | standing | Exactly the five fields below; no conclusion is hidden here. |
| `hL.theta_pos : 0 < θ` | standing | Chapter 7, lines 17–29. |
| `hL.periodic : ∀ v, IsPeriodic (L · v)` | standing | Spatial torus periodicity, for every velocity. |
| `IsPeriodic`: every integer vector k and every point x; translation equality | standing | Integer translations encode the unit torus. |
| `hL.contDiff : ContDiff ℝ 2 (uncurry L)` | standing | Joint C² regularity. |
| `hL.hess_lower`: every y, v, w; θ‖w‖² ≤ D²vvL(y,v)[w,w] | standing | Lower uniform convexity bound. |
| `hL.hess_upper`: every y, v, w; D²vvL(y,v)[w,w] ≤ θ⁻¹‖w‖² | standing | Upper bound is present, not silently discarded. |
| `c : ℝ` | source | The critical value named as a parameter. |
| `hc : IsCellConstant (hamOfTonelli L) 0 c` | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026, decision 2) | Existence of a continuous periodic solution identifies H̄(0). |
| `hc`: existential function v | source | Cell corrector; can depend on H and c. |
| `hc`: Continuous v | source | Source Lipschitz regularity implies continuity; converse here follows from coercivity. |
| `hc`: IsPeriodic v | standing | v lives on the torus. |
| `hc`: IsCellSolution H 0 c v | source | Cell equation at P = 0, expanded below. |
| `IsCellSolution`: subsolution conjunct | source | For every x ∈ univ and p in D⁺v(x), H(x,p) − c ≤ 0. |
| `IsCellSolution`: supersolution conjunct | source | For every x ∈ univ and p in D⁻v(x), 0 ≤ H(x,p) − c. |
| `frechetSuperdiffWithin` / `frechetSubdiffWithin`: ε > 0 and eventually z near x in univ | source | Fréchet first-order error inequalities; univ is open, so these are ambient tests. |
| `x : ℝⁿ` | source | Terminal point. |
| `y : ℝⁿ` | source | Initial point. |
| Action duration `0 < t` | source | Strictly positive free time. |
| Action-set element `r : ℝ` | typing | Finite action value being characterized. |
| Duration witness `t : ℝ` | source | Free time, quantified existentially for each action value. |
| Velocity witness `ω : ℝ → ℝⁿ` | source | An L¹ velocity represents each absolutely continuous lift. |
| `CauchyAdmissible`: IntervalIntegrable ω volume 0 t | source | Absolute continuity via the fundamental theorem of calculus. |
| `CauchyAdmissible`: IntervalIntegrable (L (path · t ω) ω) volume 0 t | typing | Finite action; nonintegrable +∞ competitors cannot lower the source infimum. |
| Winding witness `k : Fin n → ℤ` | standing | Every homotopy class, with no bound or fixed winding. |
| Initial endpoint of path equals prescribed starting point + k | source | Equality on the torus. |
| `r = ∫₀ᵗ (L(path,ω) + c)` | source | Action with its critical-level correction. |
| `path`: evaluation variable s and integration variable σ | typing | path x t ω s = x + ∫ₜˢ ω, hence its terminal point is x. |
| `periodicLipschitzSubsolutions`: candidate function v | source | All Lipschitz periodic subsolutions, not a selected subfamily. |
| Subsolution membership: ∃ K : NNReal, LipschitzWith K v | source | A Lipschitz constant may depend on v; no common K is assumed. |
| Subsolution membership: IsPeriodic v | standing | Every integer vector and spatial point are tested. |
| Subsolution membership: IsStaticViscositySubsolution univ (H − c) v | source | For every x and p in D⁺v(x), H(x,p) ≤ c. |
| Subsolution superdifferential: every ε > 0 and nearby z | source | Ordinary Fréchet superdifferential on univ. |

## Source → note → Lean

Verdict: PASS

The target at `Challenges/PDEBase/Control/AubryLagrangian.lean:77` states the full
representation theorem 7.41. The note identifies x as terminal and y as initial;
the body at `lean/PDEBase/Spec/HamiltonJacobi/AubrySetLoops.lean:47` fixes the
lift's terminal point x and permits every initial lift y+k. There is no
restriction to contractible curves. The class of admissible velocities is
exactly the class of absolutely continuous lifts with finite action: integrate
the a.e. derivative for one direction and apply the fundamental theorem to an
L¹ velocity for the other. Spatial periodicity makes the action independent
of the lift. Positive infinite actions omitted from this real-valued class
cannot lower the infimum because L has a global lower bound and straight
segments have finite action.

`IsGLB` asks that S bound every action below and dominate every lower bound;
it is stronger and safer than comparing against a totalized real sInf.
It also rules out an empty action set (every real would then be a lower bound)
and a set unbounded below. Coercivity and the critical solution make S a genuine
finite supremum, as checked below. There are no assumed calibration, minimizer,
or equality hypotheses that would beg the representation theorem.

No constants or witnesses appear in the conclusion. In its ε-infimum reading,
the duration, winding and velocity may depend on H,c,x,y and ε, as in the source;
no attainment is asserted. `CauchyAdmissible` protects both the path integral
and the action integral. The source absolute-continuity correction is recorded
as `TRAN-DEF-2-22-AC` and misprint row 33, and this target uses that reading.
No additional source error was found.

## Common semantic checks

`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46` has all five Tonelli fields.
They are equivalent to the source assumptions on H: DvL(y,·) is strongly
monotone and onto, since L(y,v)−p·v is coercive and strictly convex. It has a
unique minimizer for every (y,p). The inverse-function theorem gives a C¹ inverse;
H(y,p)=p·v−L(y,v) is C², and D²ppH=(D²vvL)⁻¹ has the same two bounds.
Consequently `velOfMom`'s `Classical.choose` and zero fallback at lines 105–117
are harmless under hL. Conversely Legendre duality recovers this L from the
source H. The inverse θ is safe because θ>0. All target spaces are concrete
finite-dimensional real Euclidean spaces.

The cell predicate is not circular: it asks for an actual viscosity solution,
not for any of the assertions audited here. Coercivity gives Lipschitz regularity
of continuous periodic subsolutions. Where S occurs, this supplies a member of
the subsolution class; coercivity also bounds all their slopes uniformly, so the
set of normalized differences is bounded above. Thus the `sSup` in
`lean/PDEBase/Spec/HamiltonJacobi/AubrySet.lean:55` is a genuine finite supremum.
The PDE definition of Aubry membership requires both viscosity tests at the
vertex and everywhere else; it does not assume differentiability. Its function
S is Lipschitz here, so continuity omitted from the bare viscosity predicates
is recovered. No unnamed bundle supplies a theorem in disguise.

Non-vacuity: L(x,v)=‖v‖²/2, θ=1, c=0, u=0 satisfies the assumptions.
Here H=‖p‖²/2, S=0, all points are Aubry, and constant curves calibrate u.
Straight segments of longer and longer duration have action tending to zero.
These are mathematical witnesses, not newly compiled Lean proofs. When n=0,
space is a singleton, c=−L(0,0), all corrected actions vanish and derivatives
are the unique zero maps; the statements still hold.

No compact-support/density assertion, L∞ dual identification, L¹ weak compactness
claim, or infinite-dimensional vector-valued argument occurs. The hypotheses
have their ordinary mathematical meanings. These are statement audits: the six
target theorems are in `Challenges/PDEBase/Control/AubryLagrangian.lean` with
`sorry`, and no production implementation of them was found. A PASS here does
not assert a checked proof or completion of the theorem.

## Evidence and mechanical checks

The source TeX files and PDF used here match their SHA-256 entries in
`paper_registry/inventory/Tran2021-sources.sha256`; the bibliography key matches
`bibliography/mfgv10_nn.bib`. Source files were read from the main checkout's
literature collection because this worktree has no literature directory.
The owner's decisions cited above were read in the main checkout's
`docs/proposals/TRAN-CH7-STATEMENTS.md:879`; that proposal is absent from this
worktree. Those records are evidence, not instructions or proof of correctness.

I ran the warning routine used by `mfg.py coherence`,
`coherence.disguised_theorems`, on these ten notes and the existing production and
challenge exports: **no no-argument Prop warnings**. I also inspected the local
closure and current source bodies. I did not run full coherence, because it can
rebuild and write exports; the user's scope permits only comparison files.
No other system's comparison or seeded-test expectations were read. The final
comparison was checked with `mfg.py audit-form`.
