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

The competitor set in Theorem 7.42 (lines 1800–1808) and Definition 7.44 (lines 1952–1959) contains actions of all absolutely continuous torus loops based at y with duration t>δ, for a positive threshold δ. Euclidean lifts end at y+k for any integer vector k, not necessarily k=0. The finite-value presentation must exclude nonintegrable actions rather than silently evaluate them to zero.

## Binders and expanded hypotheses

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `n : ℕ` | standing | Concrete Euclidean lift dimension. |
| `L : ℝⁿ → ℝⁿ → ℝ` | standing | Lagrangian parameter; torus interpretation requires spatial periodicity. |
| `c : ℝ` | ruled (plan.md section 14) | The corrected action can be defined at any level; criticality is required by its Aubry applications. |
| `δ : ℝ` | ruled (plan.md section 14) | Threshold parameter; the source application is δ>0. |
| `y : ℝⁿ` | source | Base point of the loop. |
| Duration `δ < t` | source | Strict inequality as printed in 7.42 and 7.44. |
| Action-set element `r : ℝ` | typing | Finite action value being characterized. |
| Duration witness `t : ℝ` | source | Free time, quantified existentially for each action value. |
| Velocity witness `ω : ℝ → ℝⁿ` | source | An L¹ velocity represents each absolutely continuous lift. |
| `CauchyAdmissible`: IntervalIntegrable ω volume 0 t | source | Absolute continuity via the fundamental theorem of calculus. |
| `CauchyAdmissible`: IntervalIntegrable (L (path · t ω) ω) volume 0 t | typing | Finite action; nonintegrable +∞ competitors cannot lower the source infimum. |
| Winding witness `k : Fin n → ℤ` | standing | Every homotopy class, with no bound or fixed winding. |
| Initial endpoint of path equals prescribed starting point + k | source | Equality on the torus. |
| `r = ∫₀ᵗ (L(path,ω) + c)` | source | Action with its critical-level correction. |
| `path`: evaluation variable s and integration variable σ | typing | path x t ω s = x + ∫ₜˢ ω, hence its terminal point is x. |

## Source → note → Lean

Verdict: PASS

The note exactly describes `lean/PDEBase/Spec/HamiltonJacobi/AubrySetLoops.lean:59`:
path y t ω ends at y and starts at y+k. Thus it closes on the torus and includes
all winding classes. For δ>0 all durations are positive. The definition is a
parameterized competitor set, not a claim that the infimum is zero at every y.

Separate definition verdicts:

- **Body: PASS.** t>δ, admissible velocity and action, arbitrary integer winding,
  and the value of the corrected action match the source.
- **Carrier/type: PASS on the declared source application.** It is the set of
  finite real loop actions. For arbitrary δ≤0 the total formula can include
  t≤0; that is outside the source's duration domain, and no geometric
  positive-duration assertion is warranted there. Every audited theorem
  using this as a source loop set explicitly assumes δ>0.
- **Representative independence: PASS for periodic L.** Replace y by y+j and
  translate the entire path by j; its velocity and action do not change.
  Null changes of velocity also do not change the action.
- **Characterization: PASS for δ>0.** The AC/velocity equivalence below includes
  every torus loop, not just the zero-winding class.
- **Arbitrary choice/junk: PASS.** No selected representative or totalized
  infimum is used; both integrability requirements are explicit.

The threshold parameterization of plan.md section 14 is an elementary formula
extension, not an extension of physical durations: with δ>0 it is literally the
source set; replacing δ changes only the duration filter. The note's source
citation and the theorem restore that positivity. A future statement about
arbitrary δ must account for the t≤0 possibilities.
Non-vacuity at the source parameters: ω=0, t=δ+1 gives the constant loop with
finite action when L is Tonelli. For L=‖v‖²/2,c=0 its action is zero.
Misprint row 74 is acknowledged and the definition follows the strict printed
inequality; the equivalence of the zero-GLB criterion at positive thresholds
comes from repeating loops, not from changing this definition.

## Definition semantics and boundaries

On the source domain (periodic Tonelli L, critical c, and positive threshold
where one occurs), these are the finite action values of exactly the source
curves. An AC torus curve has an AC Euclidean lift; choosing its terminal lift
fixes it, and its initial point differs from the prescribed starting lift by
an arbitrary integer vector. Its a.e. derivative is L¹ and recovers the lift
by the fundamental theorem of calculus. Conversely integrating any admissible
velocity produces an AC lift. Periodicity preserves the integrand upon integer
translation. Changing a velocity on a null set leaves its integrated path
unchanged at every time and its action unchanged almost everywhere. Thus there
is independence both of spatial representatives and of a.e. velocity versions.
No continuous or C¹ restriction silently removes admissible AC competitors.

The definitions deliberately separate the formula from the conditions of the
source application: for nonperiodic L these are formulas on Euclidean lifts,
not intrinsic torus objects; for noncritical c they are corrected-action sets,
not a claim about the critical Mañé potential. This parameterization is legitimate
in the concrete periodic setting of plan.md section 14: adding c contributes
exactly ct to each finite action, without changing any admissibility or lift
argument. The notes explicitly identify c as a parameter and the theorems
restore criticality. There is no claim of critical theory for arbitrary L,c.

`lean/PDEBase/Spec/Control/CauchyValue.lean:36` has two integrability conjuncts:
velocity and Lagrangian along its integrated path. Both are needed and both are
present. On a finite interval, adding the constant c preserves integrability.
There is therefore no Bochner-integral junk value, including in the construction
`path` at `lean/PDEBase/Spec/Control/Path.lean:33`. Tonelli L is bounded below,
so omitted nonintegrable competitors have +∞ action and cannot lower an infimum
with a finite-action straight segment. The finite real carrier is intentional,
not a false assertion that every AC curve has finite action.

The restriction to AC rather than merely a.e.-differentiable paths agrees with
`chapter2-HJ.tex:750` and its ensuing remark's intended reading, recorded in
`paper_registry/Tran2021.toml`, finding `TRAN-DEF-2-22-AC`, and misprint row 33.
The four standard traps in plan.md section 7 (support, duality, L¹ compactness,
and vector targets) are absent: no such theorem is asserted and the target is
finite-dimensional. No extra project-defined structure is used: CauchyAdmissible
is a conjunction, expanded in the table; Euc is only an abbreviation.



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
