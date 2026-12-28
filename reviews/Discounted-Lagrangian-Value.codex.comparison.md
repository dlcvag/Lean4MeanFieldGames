# Fidelity audit: Discounted-Lagrangian-Value

Auditor: codex. Date: 2026-12-15.

## Source premises reconstructed before reading Lean

Source checked: Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`literature/books/Tran2021/chapter2-HJ.tex`, Chapter 2 opening and lines
647–685 (Theorem 2.18 and Remark 2.19). The source files are available in
the shared literature checkout; this worktree has no literature directory.
For arbitrary finite Euclidean dimension n, fix a real discount λ > 0.
The Hamiltonian H : Rⁿ × Rⁿ → R is C² jointly; for EVERY R > 0 it is
bounded and uniformly continuous on Rⁿ × B(0,R); for EVERY x its momentum
section is convex; and H(x,p)/|p| tends to +∞ as |p| tends to infinity,
UNIFORMLY in x. L(x,v) = sup_p (p·v − H(x,p)) is the Legendre transform
(Section 2.3, lines 474–540). For EVERY x the proposed value is the infimum
of ∫₀∞ exp(−λs)L(γ(s),−γ′(s)) ds over paths starting at x whose velocity is
integrable on EVERY finite positive interval. The ODE convention at lines
67–74 and Remark 2.19 identify these as locally absolutely continuous paths,
γ(s)=x+∫₀ˢω, with unrestricted velocities in Rⁿ. Mere existence of an a.e.
derivative is insufficient (the Cantor function); the recorded correction is
`paper_registry/misprints/Tran2021.md`, row 87, finding TRAN-DEF-2-22-AC.
The source's integral admits +∞ costs, which cannot lower the infimum when
finite competitors exist; no minimizer is required. The conclusion of
Theorem 2.18 is that this u is a viscosity solution of λu+H(x,Du)=0 on ALL
of Rⁿ, with both test inequalities. It does not assert uniqueness in this
theorem or introduce a chosen optimal path.

The definition must characterize precisely this infimum, including the minus
sign on velocity. A real-valued encoding needs justification of nonemptiness,
a finite lower bound, and omission only of infinite-cost competitors.


## Binder and hypothesis inventory

Repeated binders with the same role are listed once, with their scope stated.
There is no project-defined structure hiding additional assumptions; the
admissibility predicate has the two conjuncts expanded below.

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension, shared by all declarations; the harmless zero-dimensional case is checked below. |
| L : Rⁿ → Rⁿ → ℝ | ruled (plan.md section 14, setting and generality) | An arbitrary real running cost; specialization to the source is L=H*. General L is used by the bounds and DPP lemmas. |
| lam : ℝ | ruled (plan.md section 14, setting and generality) | Total definition at any real discount; source interpretation is asserted only with positive discount and the stated cost conditions. |
| x : EuclideanSpace ℝ (Fin n) | source | Arbitrary starting point, not a chosen point; universal wherever it occurs. |
| ω : ℝ → Rⁿ | source | Universal argument of admissibility/action, existential competitor for the value; whole-line extension is immaterial. |
| EuclideanSpace, Fin n and real norm/inner-product/volume instances | typing | Concrete finite-dimensional Euclidean geometry and Lebesgue integration; no variable Banach target. |
| path.x | source | Initial position; same x as the action. |
| path.t | standing | Initial time, instantiated to 0 throughout. |
| path.ω | source | Velocity generating the absolutely continuous path. |
| path.s | source | Time at which the primitive is evaluated. |
| path integration variable σ | typing | Bound dummy variable of the velocity integral. |
| DiscountedLagrangianAdmissible.T : ℝ | source | Every finite time horizon, universally quantified. |
| DiscountedLagrangianAdmissible: 0 ≤ T | standing | Nonnegative time; T=0 adds an automatic zero-length integral. |
| DiscountedLagrangianAdmissible first conjunct: IntervalIntegrable ω volume 0 T | standing | Locally absolutely continuous trajectory convention, source ODE integral formula and Remark 2.19; recorded reading in misprints row 87. |
| DiscountedLagrangianAdmissible second conjunct: IntegrableOn discounted cost (Ioi 0) | ruled (plan.md section 14, setting and generality) | Finite-cost encoding of the extended infimum; equivalence under the source assumptions is justified below. |
| Cost integration variable s : ℝ | typing | Lebesgue integral over positive times; not a time-dependent discount. |
| Value set-comprehension variable r : ℝ | typing | A real action value, used only with r = J(x,ω). |
| Value existential velocity ω : ℝ → Rⁿ | source | All admissible velocities, not a selected optimal trajectory. |
| Value membership: admissibility and r = J(x,ω) | source | Exactly the finite admissible action set, with the finite-cost convention above. |

## Source against note; note against Lean

The note accurately records both deviations needing care: the absolutely
continuous reading of the source's derivative condition, and finite-cost
admissibility. It does not silently declare every excluded velocity to have
infinite cost for arbitrary L. Its nonmeasurable-indicator example correctly
explains why that assertion needs measurability. The source's setting supplies
it: H has strip BUC, and its finite Legendre transform L is continuous.

`lean/PDEBase/Spec/Control/DiscountedLagrangianValue.lean:45`, `:55`, and `:63`
are respectively the two-conjunct admissibility predicate, the discounted
integral, and the real `sInf` of the existential action set. `path` unfolds at
`lean/PDEBase/Spec/Control/Path.lean:36` to x plus the velocity integral.
The sign is −ω, the discount is exp(−λs), and the interval is Ioi 0.
Omitting time zero changes no integral. These bodies match the Statement.
There is no challenge for this definition and no theorem is assumed in a bundle.

## Separate definition verdicts

- Body — PASS for each of admissibility, action and value. They have precisely
  the locally integrable velocities, integral, and action infimum stated.
- Carrier/type — PASS. Velocities are functions rather than L¹ equivalence
  classes, the predicate is Prop, and action/value are real. The note explicitly
  distinguishes these total real functions from unrestricted extended costs.
- Independence of representatives — PASS. Equality of velocities a.e. on
  positive time makes their primitives equal at every nonnegative time. The
  compositions with L then agree a.e., even without regularity of L.
- Characterization — PASS in the source regime. If λ>0 and L≥m, zero velocity
  has finite cost L(x,0)/λ. Every measurable cost has negative part bounded by
  max(−m,0)exp(−λs), which is integrable. Therefore a nonfinite measurable cost
  is +∞, and removing it leaves the infimum unchanged. Every locally absolutely
  continuous source curve is represented by its locally L¹ a.e. derivative;
  conversely each such velocity generates such a curve. Thus this is equality
  with the source value, not just a consistent candidate satisfying a PDE.
- Arbitrary choice/junk — PASS with the explicitly documented domain limits.
  Nonintegrable raw actions are zero in Lean; they cannot enter the infimum.
  Empty or unbounded-below real action sets also have the specified fallback
  zero. The note states this, and downstream source theorems exclude it.
  For example L=1, λ=0 gives no admissible velocity and value zero, whereas the
  extended infimum is +∞. This is a documented out-of-regime example, not an
  assertion of equality with the source there.

The extension to arbitrary L and λ serves the independent bounds and splitting
lemmas. Its meaningful specialization is proved by the preceding finite-cost
argument (plan.md section 14). It does not add an unmentioned source hypothesis.

## Vacuity, endpoints and readability

For L=0 and any λ every locally integrable velocity is admissible and u=0.
For any L and λ>0 the zero velocity is admissible without global measurability
of L: it samples only the fixed number L(x,0). If L≥m, u lies between m/λ and
L(x,0)/λ. In dimension zero the only path is the constant path and, for positive
λ, the formula is exactly L(0,0)/λ. T=0 is redundant, and the empty negative
time half-line is never queried. All hypotheses have standard mathematical
meanings. The source representation is preserved; no weak-target replacement
or chosen minimizer occurs.

Known traps: no compact-support density assertion, scalar L∞ duality,
weak compactness of an L¹-bounded sequence, or unspecified vector target occurs.
The path target is explicitly finite-dimensional Euclidean space. No arbitrary
`Classical.choose` or optimizer is part of the value definition. All functions
are pointwise representatives: changing a velocity on a Lebesgue-null set of
nonnegative times leaves every primitive unchanged, the cost unchanged a.e.,
and thus admissibility and action unchanged. Negative-time values are unused.

## Mechanical checks and scope of this audit

`mfg.py coherence` was run without a write option. It reported one problem:
`book/PDEBase/Control/Discounted-Lagrangian-Value.tex` does not match its note.
It also reported the project-wide backlog of 371 upstream declarations without
notes. It printed no argument-free-Prop warning for these statements. Inspection
of the local definitions likewise found no fixed proposition substituted for a
hypothesis or conclusion. The book synchronization problem is recorded here;
no generated file was changed, and this is not a claim that coherence passes.

The source hashes for `chapter1-HJ.tex` and `chapter2-HJ.tex` match
`paper_registry/inventory/Tran2021-sources.sha256`. No other auditor's comparison
was read. This is a source/statement audit, not a new build or kernel replay.
Only the five requested comparison files were edited. The final read-only
`mfg.py audit-form` check passed for this comparison.

Verdict: PASS
The definitions match the note and characterize the source value under its
hypotheses, with the totalization and measurable finite-cost restrictions
explicitly disclosed and justified.
