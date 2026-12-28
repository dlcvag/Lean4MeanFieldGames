# Fidelity audit: Discounted-Lagrangian-Value-DPP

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

The printed DPP, Theorem 2.6 (lines 222–301), quantifies EVERY x and t>0
and states u(x)=inf_v[∫₀ᵗ exp(−λs)f(y(s),v(s))ds+exp(−λt)u(y(t))].
Its Section 2.1 assumptions are compact metric V, measurable controls,
continuous bounded b,f, and uniform Lipschitz dependence on x. The proof
uses time shift and concatenation, followed by epsilon-optimal continuation.
Remark 2.19 instead has V=Rⁿ, b(x,v)=v, f(x,v)=L(x,−v). This is NOT a
literal instance of Theorem 2.6; an extension needs a direct proof with
finite costs, adequate measurability, and lower bounds. The split formula
is the equality for each admissible trajectory before infima are taken.


## Binder and hypothesis inventory

Repeated binders with the same role are listed once, with their scope stated.
There is no project-defined structure hiding additional assumptions; the
admissibility predicate has the two conjuncts expanded below.

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension, shared by all declarations; the harmless zero-dimensional case is checked below. |
| L : Rⁿ → Rⁿ → ℝ | ruled (plan.md section 7, project lemmas) | Arbitrary real cost; DPP is a project extension, not a compact-control specialization. |
| lam : ℝ | ruled (plan.md section 7, project lemmas) | Any real discount for split; positive discount for the other two results. |
| hlam : 0 < lam | source | Present in le_segment and dpp only. |
| cL : ℝ | ruled (plan.md section 7, project lemmas) | Any uniform lower bound, absent from split. |
| hL_lb : ∀ z v, cL ≤ L z v | ruled (plan.md section 7, project lemmas) | Present only in le_segment and dpp. |
| z : Rⁿ in hL_lb | ruled (plan.md section 7, project lemmas) | All positions. |
| v : Rⁿ in hL_lb | ruled (plan.md section 7, project lemmas) | All velocities. |
| x : EuclideanSpace ℝ (Fin n) | source | Arbitrary starting point, not a chosen point; universal wherever it occurs. |
| t : ℝ | source | Every splitting time. |
| ht : 0 ≤ t | ruled (plan.md section 7, project lemmas) | Includes the immediate identity at t=0 in addition to the printed t>0 case. |
| ω : ℝ → Rⁿ | source | Arbitrary whole admissible velocity in split; existential in dpp. |
| hω : DiscountedLagrangianAdmissible L lam x ω | ruled (plan.md section 7, project lemmas) | Finite-cost admissibility in split, with the two conjuncts below. |
| ω₁ : ℝ → Rⁿ | ruled (plan.md section 7, project lemmas) | Arbitrary finite segment in le_segment; no condition on its later values. |
| hω₁_int : IntervalIntegrable ω₁ volume 0 t | standing | Absolutely continuous finite segment. |
| hL₁_int : IntervalIntegrable discounted segment cost volume 0 t | ruled (plan.md section 7, project lemmas) | Finite measurable segment cost, required for this real-valued formulation. |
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
| Shifted-velocity binder s : ℝ | source | ω(s+t) from endpoint γ(t); no reversal of time or velocity sign. |
| DPP set membership r = segment cost + exp(−lam*t)u(γ(t)) | source | Terminal value at the actual path endpoint, with the same discount and cost as the source formula. |

## Source against note; note against Lean

The note openly distinguishes this Lagrangian project lemma from Tran's
compact-control Theorem 2.6. Its integrability qualification handles arbitrary
nonmeasurable L correctly. It states three distinct results, and correctly
allows arbitrary λ in splitting alone. All three Lean signatures at
`lean/PDEBase/Control/DiscountedLagrangianValue.lean:415`, `:476`, and `:515`
match their counterparts in `Challenges/PDEBase/Control/DiscountedLagrangianValue.lean:86`,
`:101`, and `:118`, ignoring whitespace. The split conclusion includes shifted
admissibility, not just an equality of potentially junk integrals.

## Independent proof of the project extension

For t,s≥0, interval additivity gives
path(γ(t),0,ω(·+t),s)=γ(t+s). Translation of Lebesgue measure and
exp(−λ(t+s))=exp(−λt)exp(−λs) therefore give splitting, and tail integrability
implies admissibility of the shifted velocity. This uses no positivity of λ:
exp(−λt) is always nonzero, and integrability of the full cost was supplied.
Endpoints are null sets, so assigning either velocity at the splice is harmless.

For a finite segment of cost A ending at y, choose an admissible continuation
with J(y,ω₂)<u(y)+ε. Such a continuation exists because the action set is
nonempty and bounded below; no minimizer or measurable selection over all y
is needed. Glue ω₁ until t to ω₂(·−t) afterwards. Its local velocity integrals
and its discounted cost are integrable, with action A+exp(−λt)J(y,ω₂).
Hence u(x)≤A+exp(−λt)u(y)+exp(−λt)ε. Let ε decrease to zero.

For DPP, the right-hand set is nonempty (zero velocity). Each element is at
least cL(1−exp(−λt))/λ+exp(−λt)cL/λ=cL/λ, so its infimum is genuine.
The finite-segment inequality gives u(x)≤that infimum. Splitting any full
admissible trajectory and bounding its tail action below by u(γ(t)) gives
the reverse inequality after taking the infimum of full actions. This proves
the exact equality, rather than only one half.

Restriction to full admissible velocities loses no finite-cost segment in
this DPP: append the zero velocity, whose tail has finite cost for λ>0. Under
source measurability, all remaining infinite-cost segments can be discarded.
For arbitrary L, the theorem deliberately compares only the specified
integrable segments and admissible full curves, as the note says.

## Dependencies, endpoints and definition checks

There is no output constant. Epsilon-optimal continuations may depend on L,
λ, the endpoint y and ε; they are local proof witnesses, not a uniform chosen
control. cL is a uniform input, independent of x and t. At t=0 the segment
integral is zero, γ(0)=x, and every DPP expression is u(x); the action set is
nonempty. In dimension zero the same calculation is scalar and valid.
L=0 supplies nonvacuity for all three statements, even with λ≤0 in split.
For λ>0, constant L=c gives J=u=c/λ and exactly verifies the exponential
factor. Dropping the lower bound could make the real infimum's default relevant;
it is not dropped from either theorem that uses u.

Body, type, representative independence, characterization and arbitrary-choice
checks for the used definitions all pass: path is the L¹ primitive, action is
integrable on all invoked domains, and both infima are nonempty and bounded
below. No optimizer is chosen in the statement, and no regularity theorem is
assumed in the admissibility predicate. No differentiability default occurs.
The extension has a direct shift/glue proof, not an unproved compactness premise.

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
The exact DPP and its two supporting statements match the note and challenges.
The noncompact-control extension and endpoint are justified directly.
