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

The competitor set in Theorem 7.41 (lines 1780–1796) contains the action integrals over all absolutely continuous paths on Tⁿ from y to x, for every t>0. The endpoints are ordered y then x. All winding classes are included. Finite real values can omit +∞ actions without altering the infimum, but cannot substitute zero for them.

## Binders and expanded hypotheses

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `n : ℕ` | standing | Concrete Euclidean lift dimension. |
| `L : ℝⁿ → ℝⁿ → ℝ` | standing | Lagrangian parameter; torus interpretation requires spatial periodicity. |
| `c : ℝ` | ruled (plan.md section 14) | The corrected action can be defined at any level; criticality is required by its Aubry applications. |
| `x : ℝⁿ` | source | Terminal point. |
| `y : ℝⁿ` | source | Initial point. |
| Duration `0 < t` | source | The source free-time constraint. |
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

The note's set of finite values is exactly the body at
`lean/PDEBase/Spec/HamiltonJacobi/AubrySetLoops.lean:47`, with the correct
endpoint order and unrestricted winding witness. It is the real-valued
competitor set in Theorem 7.41, not a minimizer-existence theorem.

Separate definition verdicts:

- **Body: PASS.** Existential duration and velocity, positive time, admissibility,
  translated initial endpoint, and equality to the action are all present.
- **Carrier/type: PASS.** Set ℝ contains the finite actions; +∞ actions are
  excluded explicitly and cannot alter the source infimum.
- **Representative independence: PASS on the source domain.** Translating x by
  an integer shifts the whole path and changes the allowed initial winding;
  translating y merely relabels that winding. Periodicity preserves action.
  Nonperiodic L has only the lifted formula meaning described below.
- **Characterization: PASS.** Every finite-action AC source curve supplies an
  admissible velocity and conversely, as proved below.
- **Arbitrary choice/junk: PASS.** The body uses existential quantification, not
  Classical.choose or an infimum. Both integrals are guarded.

Non-vacuity: for L=‖v‖²/2,c=0, a straight path of duration t>0 from y+k to x
has action ‖x−y−k‖²/(2t). These witnesses exist for every x,y. The definition
is not silently constant zero: for x=y its set contains positive actions from
nonconstant loops as well as zero. No new source misprint was found.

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
