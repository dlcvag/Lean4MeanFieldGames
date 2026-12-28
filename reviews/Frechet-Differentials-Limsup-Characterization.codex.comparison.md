# Codex fidelity comparison — Frechet-Differentials-Limsup-Characterization

Audit date: 2026-12-04. Auditor: codex; not a statement author.

## Source premises and quantifiers

Process disclosure: the initial citation/Fidelity lookup accidentally also displayed the note's generated Lean signature. The following source reconstruction was written before opening the actual Lean implementation or challenge, but the requested completely blind premises-first ordering was therefore not fully achieved. No other auditor's comparison or seeded-test fixture was read.

Source checked directly: `literature/books/Tran2021/chapter1-HJ.tex`, Definition 1.7 (lines 392–399) and Proposition 1.10 (491–555). The standing setting is an open set Ω ⊆ ℝⁿ, a real-valued function f on Ω, and an arbitrary x ∈ Ω. The vector p ranges over ℝⁿ. D⁺ and D⁻ use the upper and lower limits of (f(y) − f(x) − p·(y−x))/|y−x| as y → x through y ≠ x in Ω. These are extended limits, with no boundedness assumption. No continuity of f is assumed for (a), (b), or (c); continuity appears explicitly only in (d). The open-domain condition makes these local, unrestricted limits at every x under discussion.

Definition 1.7: for every f,x,p, membership in D⁺ is equivalent to upper limit ≤0; membership in D⁻ is equivalent to lower limit ≥0. The intended limits allow ±∞. The denominator is nonzero on the punctured domain. No differentiability, continuity, or local boundedness is assumed. These are characterizations, not one-way necessary conditions.

Verdict: PASS

The ε predicates are characterized by the correct punctured extended-real limits, in both directions and with both signs. No boundedness or nontrivial-space premise has been added.

## Source → note → Lean

Read the two final targets in `Challenges/AnalysisBase/Convex/FrechetDifferentials.lean` and `lean/AnalysisBase/Convex/FrechetDifferentials.lean:235` and `:288`. Both cast the REAL quotient into EReal before Filter.limsup/liminf and use 𝓝[≠] x. The signs are upper ≤0 and lower ≥0. The note and formal types agree. Definition 1.7's open-domain restriction is locally equivalent to arbitrary extension outside the open set. The real inner-product generalization is explicitly disclosed in Fidelity. The checked prose source is precise; the empty source metadata omits the existing Tran key.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Meaning / justification |
|---|---|---|
| Universe level u_1 | typing | Universe bookkeeping, no mathematical restriction. |
| E : Type* | ruled (plan.md section 14, The setting) | Real inner product ambient space; generalization justified below. |
| [NormedAddCommGroup E] | ruled (plan.md section 14, The setting) | Norm and additive structure of that ambient space. |
| [InnerProductSpace ℝ E] | ruled (plan.md section 14, The setting) | Real scalar product; no completeness or finite-dimensional assumption hidden here. |
| u : E → ℝ | source | Arbitrary real-valued function; total-domain representation is local at x. |
| x : E | source | Arbitrary point of the domain. |
| p : E (both targets) | source | Arbitrary candidate vector. |
| y : E in the quotient (both targets) | standing | Punctured approach variable. |
| y ≠ x, encoded by 𝓝[≠] x | standing | Implicit source convention for its nonzero denominator. |
| ℝ → EReal coercion of the quotient | standing | Extended-real limits allow unbounded remainders. |
| ε : ℝ in IsSupergradient / IsSubgradient | standing | Arbitrary error tolerance in the ε formulation of the source limit. |
| 0 < ε | standing | Positive tolerances; no uniform neighborhood in ε required. |
| h : E, eventually in 𝓝 0 | standing | All sufficiently small increments, with the neighborhood depending on the preceding data. |

## Independent proof and generality

For a supergradient, translate h to y−x and divide by its positive norm on y≠x. The quotient is eventually ≤ε for every ε>0, so its extended upper limit is ≤0. Conversely an upper limit ≤0 is strictly below each positive real ε; the quotient is eventually <ε. Multiplying by the positive norm gives the desired bound off x, and the h=0 case is equality. Negating the function and vector reverses upper/lower limits and proves the second equivalence. These steps use only the norm topology and inner product, not finite dimension or completeness. This supplies the proof required by plan.md section 14 for the reusable inner-product formulation used by the shared differential/gradient API.

No existential constant is concluded. The neighborhood in each ε condition may depend on u,x,p,ε, exactly as a limit condition allows. There is no single radius uniform in ε, and no hidden local boundedness hypothesis.

Vacuity, junk, and endpoints: for u(y)=sqrt(abs y), x=p=0 on ℝ, the quotient tends to +∞, so the supergradient condition is false; casting to EReal prevents a spurious real-valued supremum default. For its negative the quotient tends to −∞, and the supergradient condition is true. For u≡0,p=0 it is zero and both predicates hold. In a zero-dimensional space the punctured filter is bottom: limsup is −∞ and liminf is +∞, matching the automatically satisfied ε inequalities at the only increment. Mathlib's `Order/LiminfLimsup.lean` defines limsup as the infimum of eventual upper bounds and has limsup_bot/liminf_bot with these values. This is the intended complete-lattice endpoint behavior, not a spurious numerical zero. At y=x the real division does have Lean's default zero, but that value is excluded from the filter and cannot change either limit.

Definition audit of the quotient/limits: body PASS (correct normalized remainder and embedding); carrier PASS (EReal, not ℝ); representatives PASS (pointwise function); characterization PASS by the two-way argument; choice PASS (canonical infimum/supremum, no Classical.choose). The statements express the full definition equivalence and read as standard first-order analysis.

## Definition audit

Inspected `lean/AnalysisBase/Spec/Convex/FrechetDifferentials.lean` (lines 35–64). There are no project-defined structures or bundles, hence no hidden structure fields. The full local definitions are the predicates IsSupergradient and IsSubgradient, and the sets selecting their satisfying vectors.

Body: PASS. Supergradients require, for every real ε>0, eventually as h→0, u(x+h)≤u(x)+⟨p,h⟩+ε‖h‖; subgradients reverse the remainder bound with −ε‖h‖. Both differential sets are exactly their membership predicates. The sign and order of arguments are correct.

Carrier/type: PASS for the declared inner product setting. The sets consist of vectors representing linear functionals by the scalar product. They are local Fréchet differentials, not the global subdifferential of convex analysis. No convexity of u is built in.

Representatives: PASS. These are pointwise functions and vectors, not equivalence classes or quotient representatives. For a source function defined only on an open Ω, extend it arbitrarily outside Ω. At every x∈Ω, a ball lies in Ω, so the predicates, differentiability, and punctured limits are unchanged. Thus using a total function loses no source case.

Characterization: PASS. For h≠0 divide the remainder bound by ‖h‖>0; the condition for every positive ε is precisely the extended upper/lower-limit condition in Definition 1.7. Conversely multiply the eventual quotient bound; at h=0 the inequality is equality. No continuity or boundedness is smuggled into these definitions.

Choice: PASS. The definitions contain no Classical.choose, arbitrary extension selected by the formal theorem, derivative fallback, integral, supremum, or division. Neighborhoods may depend on ε,u,x,p, exactly as the source limits require.

## Mechanical warnings and validation limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for any declaration in this comparison, including no argument-free Prop warning. It exited 1 for an unrelated stale built book edition. It also warned about five unrelated open tasks (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters) and reported 421 upstream declarations without notes. These are not evidence of a defect in this statement; the whole-project coherence run is not claimed to have passed. No build, audit recording, approval, review command, or git write was performed.

The compact-support/restricted-measure, L∞-duality, and weak-L¹-compactness traps do not arise: there is no measure, integral, Sobolev density, or dual-space identification of that kind here. Scalar-valued functions are explicit. Space assumptions, derivative defaults, empty sets and dimension zero are checked specifically above. No other comparison was consulted.

## Form check

`python3 tools/mfg.py audit-form` accepted this comparison together with the other eight requested comparisons on 2026-12-04. The command reads comparison files only. Its acceptance checks form, not the mathematical verdict.
