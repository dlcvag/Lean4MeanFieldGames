# Fidelity audit: Discounted-Lagrangian-Value-Bounds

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

There is no separately printed bounds theorem here. The finite-value argument
should use a uniform lower bound m ≤ L(x,v), a zero-velocity competitor of
cost L(x,0)/λ, and positivity of λ. Any lower bound m is universally quantified;
there is no requirement to attain the infimum or to have a uniform upper bound
on all velocities. These are supporting project facts to be checked directly.


## Binder and hypothesis inventory

Repeated binders with the same role are listed once, with their scope stated.
There is no project-defined structure hiding additional assumptions; the
admissibility predicate has the two conjuncts expanded below.

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension, shared by all declarations; the harmless zero-dimensional case is checked below. |
| L : Rⁿ → Rⁿ → ℝ | ruled (plan.md section 7, project lemmas) | Arbitrary real cost in all five supporting lemmas; no printed theorem is claimed. |
| lam : ℝ | source | Discount in every lemma. |
| hlam : 0 < lam | source | Positive discount, needed for exponential integrability and division. |
| cL : ℝ | ruled (plan.md section 7, project lemmas) | Arbitrary global lower bound in action_ge, bddBelow, le_action and bounds. |
| hL_lb : ∀ z v, cL ≤ L z v | ruled (plan.md section 7, project lemmas) | Pointwise lower bound in precisely those four lemmas. |
| z : Rⁿ in hL_lb | ruled (plan.md section 7, project lemmas) | Universally quantified position. |
| v : Rⁿ in hL_lb | ruled (plan.md section 7, project lemmas) | Universally quantified velocity; not restricted to a compact set. |
| M : ℝ | ruled (plan.md section 7, project lemmas) | Any zero-velocity upper bound in bounds only. |
| hL0 : ∀ z, L z 0 ≤ M | ruled (plan.md section 7, project lemmas) | Uniform upper bound only at velocity zero, not on all L. |
| z : Rⁿ in hL0 | ruled (plan.md section 7, project lemmas) | Every position. |
| x : EuclideanSpace ℝ (Fin n) | source | Arbitrary starting point, not a chosen point; universal wherever it occurs. |
| ω : ℝ → Rⁿ | source | Arbitrary tested velocity in action_ge and le_action. |
| hω : DiscountedLagrangianAdmissible L lam x ω | ruled (plan.md section 7, project lemmas) | Finite admissible action in action_ge and le_action; its two conjuncts are expanded below. |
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
| BddBelow witness b : ℝ | typing | Existential order bound on the action set; constructed as cL/lam. |
| r in BddBelow and its membership hypothesis | typing | Universal real element of the action set to be bounded. |

## Comparison and independent proof sketch

The note explicitly labels these as project lemmas, with no printed statement,
so the broader L hypotheses are justified under plan.md section 7. They match
all five Lean declarations at `lean/PDEBase/Control/DiscountedLagrangianValue.lean:330`,
`:341`, `:362`, `:374`, and `:384`. Their challenge declarations are at
`Challenges/PDEBase/Control/DiscountedLagrangianValue.lean:33`, `:41`, `:52`,
`:62`, and `:72`. Textual comparison, ignoring whitespace, found identical
signatures for all five. No assertion of a full-source theorem is made here.

For zero velocity γ(s)=x, so its cost is exp(−λs)L(x,0), an integrable scalar
multiple of an exponential even if L is entirely discontinuous elsewhere.
Its action is L(x,0)/λ. For each admissible ω, compare its integrable discounted
cost with cL exp(−λs). Both are integrable, and integration yields J≥cL/λ.
Thus the action set is nonempty and bounded below by cL/λ; the real infimum
lies below every action and above that lower bound. Using the zero velocity
and L(x,0)≤M yields u≤M/λ. This proves every conclusion independently and
requires no C², convexity, or global measurability of arbitrary L.

## Constants, definition checks, and failure probes

The constants cL and M are supplied before x and velocity and bound all
positions; neither may be selected separately for each tested position in
the uniform-bounds theorem. The produced order-bound witness is cL/λ,
independent of ω and x. No optimal path or positive sign for cL or M is required.

Definitions pass their body/type/representation/characterization/choice checks
in this regime: the cost is integrable by hω, the zero competitor is admissible,
and the real infimum is nonempty and bounded below. For arbitrary nonmeasurable
L, this remains the infimum of admissible actions only; it does not claim that
all excluded curves have infinite cost. The derivative primitive has locally
L¹ input. There is no derivative evaluation or hidden fderiv default here.
The denominator λ is strictly positive. A useful nonzero test is constant L=c,
where every action is c/λ and every bound is sharp if cL=M=c, including c<0.
L=0, cL=M=0 supplies a simultaneous satisfiable example. Dimension zero obeys
the same constant-path computation. No endpoint is improperly removed: λ=0
with L=1 would destroy the zero-velocity admissibility assertion.

The statements are readable elementary infimum estimates, with exactly the
advertised supporting scope. They are not offered as the DPP or viscosity theorem.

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
All five project statements match their notes and challenges, with a direct
proof and explicit protection against junk integrals, empty infima and zero division.
