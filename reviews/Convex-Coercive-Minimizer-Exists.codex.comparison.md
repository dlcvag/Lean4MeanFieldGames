# Independent codex fidelity comparison: Convex-Coercive-Minimizer-Exists

## Source-first reconstruction

Written on 2026-11-23 before opening the note, its Fidelity section, any relevant Lean or challenge, or any previous comparison. Source: `literature/books/foundations/Brezis2011.pdf`, canonical key `brezisFunctionalAnalysisSobolev2010`, Corollary 3.23, printed p. 71 / PDF p. 86. The printed page was also rendered and inspected to confirm the not-identically-positive-infinity condition, which text extraction can lose.

Let E be a reflexive real Banach space. Let A be a nonempty closed convex subset of E. Let phi:A->(-infinity,+infinity] be convex and lower semicontinuous in the relative norm topology, with phi not identically +infinity, and assume phi(x)->+infinity as x in A has ||x||->infinity. Equivalently, for every real level b there is an R such that x in A and ||x||>=R imply phi(x)>=b; there is no coercivity requirement when A is bounded, since the condition is then automatic. The function may take +infinity, but never -infinity, and it has at least one finite value.

Then there exists x0 in A such that phi(x0)<=phi(x) for every x in A. The minimizer may depend on E,A,phi and is not asserted unique. The minimum is finite because phi has a finite value and no negative-infinite values. The source proof chooses a finite point a, observes that the sublevel {x in A:phi(x)<=phi(a)} is nonempty, closed, convex, bounded, hence weakly compact, and uses weak lower semicontinuity. The theorem does not assume a compact sublevel or a minimizer as extra data: these are conclusions of the stated hypotheses. Extended-valued objectives and arbitrary nonempty closed convex A are part of the source's scope.


## Source against note

PASS. The note retains the reflexive real Banach space, closed convex set, proper extended-valued objective, lower semicontinuity, convexity, coercivity, and attainment on the whole set. A is not separately assumed nonempty because the finite-point hypothesis explicitly supplies a in A. The map is written on E rather than the subtype A, with no conditions on its values off A. Every source function extends to such a map (for example by +infinity off A), and restriction recovers the original source function. Allowing EReal as the ambient codomain does not allow negative infinity on A: hφ_bot excludes it pointwise.

Epigraph convexity with finite real heights is equivalent to the source's convexity for functions A->(-infinity,+infinity]. For finite endpoint values, apply epigraph convexity and let the real majorants decrease to those values. For an endpoint value +infinity and an interior convex weight the source inequality is automatic; weights 0 and 1 reduce to identity inequalities. Conversely the convex inequality implies epigraph convexity. The separate convexity of A is retained, so no endpoint involving points outside the effective domain changes the source's domain assumption.

The source explicitly makes no coercivity demand for bounded A. The filter formulation has exactly that behavior; it does not silently require A to be unbounded or the filter to be nontrivial. The note's Statement explains this filter in ordinary norm-at-infinity terms. There is no restriction to everywhere finite, continuous, strictly convex, or finite-dimensional objectives.

## Note against Lean and challenge

PASS. Read `lean/AnalysisBase/FunctionalAnalysis/Kakutani.lean:199` and `Challenges/AnalysisBase/FunctionalAnalysis/Kakutani.lean:47`. Their signatures agree. `hE` is surjectivity of the canonical evaluation map into the continuous bidual, not surjectivity of some arbitrary isomorphism. `LowerSemicontinuousOn φ A` uses the relative norm topology. The conclusion includes both membership `x₀ ∈ A` and `IsMinOn φ A x₀`; membership is not incorrectly assumed to be supplied by `IsMinOn` itself.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of E | typing | Carrier size only. |
| `{E : Type*}` | source | Carrier of the arbitrary real Banach space, with no dimension restriction. |
| `[NormedAddCommGroup E]` | source | The normed additive structure of E. |
| `[NormedSpace ℝ E]` | source | The real normed-vector-space structure. |
| `[CompleteSpace E]` | source | E is Banach. |
| `hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)` | source | Exactly reflexivity: surjectivity of canonical evaluation into the continuous bidual. |
| `{A : Set E}` | source | The arbitrary constraint set in the source. |
| `hA_closed : IsClosed A` | source | Norm-closedness of A. |
| `hA_conv : Convex ℝ A` | source | Convexity of A, including points where the objective is infinite. |
| `{φ : E → EReal}` | source | The source objective encoded by an arbitrary ambient extension; hφ_bot recovers its source codomain on A. |
| `hφ_conv` | source | Convexity of the epigraph over A, equivalent to the source's extended-valued convexity. |
| Epigraph variable `p : E × ℝ` | typing | A point and a real height, expressing the usual epigraph. |
| Epigraph membership condition `p.1 ∈ A` | source | The source objective's domain is A. |
| Epigraph condition `φ p.1 <= (p.2 : EReal)` | source | Ordinary finite-height epigraph inequality. |
| `hφ_lsc : LowerSemicontinuousOn φ A` | source | Relative lower semicontinuity assumed in Corollary 3.23. |
| `hφ_bot : ∀ x ∈ A, φ x ≠ ⊥` | source | Encodes the exclusion of negative infinity in the printed codomain. |
| Universal `x : E` inside hφ_bot | source | The source codomain restriction applies at every domain point. |
| Membership premise `x ∈ A` inside hφ_bot | source | No source condition applies to an ambient extension off A. |
| `hφ_proper : ∃ a ∈ A, φ a ≠ ⊤` | source | Nonempty A and not-identically-positive-infinity objective. |
| Existential `a : E` inside hφ_proper | source | A finite-value domain point used in the source proof. |
| Membership `a ∈ A` inside hφ_proper | source | The properness witness lies in the constraint set. |
| `φ a ≠ ⊤` inside hφ_proper | source | Together with hφ_bot, guarantees a finite real value. |
| `hφ_coerc : Tendsto φ (principal A ⊓ cobounded E) (nhds ⊤)` | source | The printed limit along A at norm infinity; automatic when A is bounded. |
| Existential `x₀ : E` | source | The attained minimizing point. |
| Conclusion `x₀ ∈ A` | source | The minimizer is feasible. |
| `IsMinOn φ A x₀` | source | The source minimum inequality against every point in A. |
| Universal `x : E` in the unfolded minimum inequality | source | Tests all potential competitors. |
| Premise `x ∈ A` in the unfolded minimum inequality | source | Every domain point is a competitor, not just points in a chosen sublevel. |

No project-defined bundle or structure occurs in the theorem's signature, and none supplies a compact sublevel, weak lower semicontinuity, or a minimizer as a hidden field. All such facts are derived in the proof. The ordinary upstream norm and dual structures carry no additional project assumptions.

## Definitions, witnesses, and adversarial checks

Definition body: PASS. `NormedSpace.inclusionInDoubleDual` in `Mathlib/Analysis/Normed/Module/DoubleDual.lean` is `ContinuousLinearMap.apply`, and its defining equation is J(x)(f)=f(x). Thus the stated surjectivity is the conventional reflexivity property. `EReal` in `Mathlib/Data/EReal/Basic.lean` is `WithBot (WithTop ℝ)` with its ordinary complete linear order; the real coercion embeds finite values. `LowerSemicontinuousOn` in `Mathlib/Topology/Semicontinuity/Defs.lean` quantifies relative neighborhoods within A, and the sublevel characterization in `.../Basic.lean` shows relative closedness. `IsMinOn` in `Mathlib/Order/Filter/Extr.lean` unfolds to φ(x0)<=φ(x) for all x in A.

Carrier, characterization, and representative independence: PASS. The norm topology and standard continuous dual are the source objects. The finite-height epigraph, closedness, properness, and coercivity characterize the source hypotheses; they do not merely provide unrelated sufficient conditions. There is no quotient or arbitrary representative. Changing the ambient extension of φ outside A changes neither any premise nor the minimum claim, since the epigraph and lower semicontinuity are restricted to A and the coercivity filter contains A.

Coercivity and the bounded-set boundary: PASS. In a normed space, membership in `cobounded E` means containment of the complement of some bounded set. The neighborhood basis at +infinity in EReal gives, for every real b, eventually φ(x)>b on A outside a bounded set, equivalently outside a sufficiently large norm ball. Replacing strict level inequalities by non-strict ones changes nothing because levels are arbitrary. If A is bounded, its complement is cobounded and `principal A ⊓ cobounded E = bottom`; all such limits hold, precisely as the source's parenthetical exception requires. This is an intended vacuity of the infinity condition, not vacuity of the theorem's remaining assumptions or its conclusion.

Choice and witness dependence: PASS. The witness x0 may depend on E,A,φ, with no uniqueness or uniform selection asserted. The finite point a supplied by properness is used only to choose a sublevel; the result minimizes over all A. The proof establishes boundedness of that sublevel from hφ_coerc, weak compactness from reflexivity, and weak lower semicontinuity from norm-closed convex sublevels, then extends its minimum to all A. It does not assume the hard compactness/minimization conclusion as data.

Vacuity and tests: PASS. E=R, A=R, φ(x)=x^2 satisfies the hypotheses and has minimizer 0. Bounded sets are genuinely included: on A=[0,1], the extended-valued objective equal to 0 at 0 and +infinity elsewhere is proper, convex, and lower semicontinuous, is automatically coercive on A, and attains its minimum at 0. This tests both the bounded-A branch and the +infinity values that a real-valued-only replacement would lose. A empty is excluded by hφ_proper. On the zero-dimensional space, any proper objective on its nonempty constraint set is covered. The theorem allows infinite-dimensional reflexive spaces; it imposes no finite-rank surrogate.

Full conclusion and junk values: PASS. Since x0 lies in A, hφ_bot forbids φ(x0)=-infinity; the minimum inequality compared with the properness point forbids φ(x0)=+infinity. Thus the source's finite attained minimum follows even though the Lean conclusion does not repeat finiteness. The signature contains no `fderiv`, integrals, division, `tsum`, or `finrank`. It performs no undefined extended-real arithmetic: convexity is expressed in E x R with finite heights, and the objective is only compared in the extended order. No missing norm-integrability hypothesis or zero fallback can make attainment spurious.

Known traps and readability: PASS. There is no L1 bounded-subsequence claim, scalar-duality endpoint claim, compact-support claim, or unqualified vector-valued duality. The abstract reflexive Banach setting is exactly the source's, within plan.md section 14, and the note explains the only less familiar encoding (the coercivity filter).

Verdict: PASS


## Independence and mechanical scope

The note records `authored_by: ["antigravity"]`; this comparison is by codex. No earlier comparison or audit verdict was read. Only this comparison file was changed for this note. No build, audit/approve/review/object command, review-record update, commit, or push was performed.

The coordinating auditor supplied the result of a read-only coherence run: no warning specific to the requested notes and no zero-argument `Prop` warning. The global command exited 1 because of a stale generated book edition. It also reported three unrelated GPSM task-status warnings and an aggregate 331 upstream declarations missing notes. Those global findings do not certify these statements and are not silently treated as a clean global gate. This comparison independently inspected the mathematical statements and relevant definitions; it does not claim a fresh compilation or kernel replay. Existing generated “proof checked” labels were treated as status data, not as evidence of source fidelity.

Read-only `mfg.py fingerprint` result for this inspection: `c3c00bcd62c46e4bf593754ad5fae0b5d3113488be043f21c68dbf613955af16`. No record was made against it. Read-only form validation returned one PASS verdict line and no binder-table problems.
