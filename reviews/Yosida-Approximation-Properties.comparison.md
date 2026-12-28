# Fidelity comparison: Yosida-Approximation-Properties

Auditor: codex. Date: 2026-11-29.

## Source premises and quantifiers — recorded before reading Lean

Brezis, literature/books/foundations/Brezis2011.pdf, §7.1, printed pp. 181–183 (PDF 196–198), Proposition 7.2. H real Hilbert, A:D(A)⊂H→H linear maximal monotone, possibly unbounded. For every λ>0: (a1) A_λv=A(J_λv) for every v∈H; (a2) A_λv=J_λAv for every v∈D(A); (b) |A_λv|≤|Av| for every domain vector; (c) J_λv→v for every v∈H as λ↓0; (d) A_λv→Av for every domain vector; (e) (A_λv,v)≥0 for every v∈H; (f) |A_λv|≤λ^{-1}|v| for every v∈H. Constants are explicitly one and λ^{-1}, independent of A and v. No boundedness or full-domain assumption on A is printed.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| H : Type* | typing | Carrier and universe. |
| [NormedAddCommGroup H] | standing | Additive normed structure of the source Hilbert space. |
| [InnerProductSpace ℝ H] | standing | Real inner product, as in Brezis §7.1. |
| A : H →ₗ.[ℝ] H | source | Unbounded linear operator on a subspace, not a bounded everywhere-defined map. |
| A.domain : Submodule ℝ H | source | D(A) is a linear subspace, with no boundedness/closedness premise. |
| A.toFun : A.domain →ₗ[ℝ] H | source | Linearity on the domain; continuity of A is not assumed. |
| [CompleteSpace H] | standing | H is Hilbert, not merely an inner product space. |
| hA : IsMaximalMonotoneLinear A | source | Exactly Brezis’s two-part definition. |
| hA.1 : IsMonotoneLinear A | source | Monotonicity part. |
| v : A.domain in IsMonotoneLinear | source | Every domain vector. |
| 0≤inner(A(v),v) in IsMonotoneLinear | source | Source monotonicity inequality. |
| hA.2 : surjectivity of I+A | source | Maximality part. |
| f : H in hA.2 | source | Every target vector. |
| u : A.domain in hA.2 | source | A preimage for each f. |
| u+A(u)=f in hA.2 | source | Required preimage identity. |
| v : H in clause (1) | source | Every vector in the whole space. |
| lam : ℝ in clause (1) | source | Every resolvent parameter. |
| 0<lam in clause (1) | source | Positive source parameter. |
| hv : J_lam v∈A.domain in clause (1) | source | Domain-membership witness needed to evaluate A(J_lam v). |
| v : A.domain in clause (2) | source | Domain vector for the commutation formula. |
| lam : ℝ in clause (2) | source | Every parameter. |
| 0<lam in clause (2) | source | Positive parameter. |
| v : A.domain in clause (3) | source | Domain vector for the norm bound. |
| lam : ℝ in clause (3) | source | Every parameter. |
| 0<lam in clause (3) | source | Positive parameter. |
| v : H in clause (4) | source | Resolvent convergence for every vector in H. |
| lam in the limit of clause (4) | typing | Variable of the positive right-hand neighborhood filter. |
| v : A.domain in clause (5) | source | Yosida convergence only on the domain. |
| lam in the limit of clause (5) | typing | Variable of the same positive right-hand filter. |
| v : H in clause (6) | source | Monotonicity bound for every vector. |
| lam : ℝ in clause (6) | source | Every parameter. |
| 0<lam in clause (6) | source | Positive parameter. |
| v : H in clause (7) | source | Operator bound for every vector. |
| lam : ℝ in clause (7) | source | Every parameter. |
| 0<lam in clause (7) | source | Positive parameter. |
| J in monotoneResolvent’s existence test | source | Candidate bounded linear inverse, as in Brezis Proposition 7.1. |
| 0<lam in that test | source | Positive resolvent parameter. |
| u : A.domain in its left-inverse clause | source | Every domain vector. |
| J(u+lam*A(u))=u | source | Left inverse identity. |
| f : H in its right-inverse clause | source | Every target vector. |
| u : A.domain in its right-inverse clause | source | Existence of a domain preimage for that target. |
| J(f)=u | source | Inverse value equals the preimage. |
| u+lam*A(u)=f | source | Right inverse identity. |

## Source against note; note against Lean

Read `IsMaximalMonotoneLinear.yosidaApprox_properties` at `lean/AnalysisBase/Monotone/MaximalMonotoneLinear.lean:288` and all four relevant definitions in `lean/AnalysisBase/Spec/Monotone/Linear.lean`. Its seven conjuncts match the note and Brezis Proposition 7.2(a₁),(a₂),(b),(c),(d),(e),(f). The first conjunct additionally exposes the domain-membership proof required for the source expression A(J_λv) to make sense. Items (2),(3),(5) quantify v in A.domain; items (1),(4),(6),(7) quantify all v∈H. The limits are in the norm topology along 𝓝[>]0, exactly λ↓0; they are not two-sided limits of the totalized formula. There is no hidden boundedness/full-domain hypothesis on A.

`IsMaximalMonotoneLinear` is a conjunction, not an opaque bundle: its monotonicity and surjectivity clauses and their binders are fully inventoried above. The output maps are bounded, but that does not make A bounded. The lack of an attached challenge is as requested; the note’s historical explanation that its definitions live outside Spec is now stale because they have moved to `Spec/Monotone/Linear.lean` (logged in docs/SPEC_CHANGES.md). That administrative sentence does not change any mathematical premise or conclusion.

## Independent mathematical check

For λ>0, maximal monotonicity on a Hilbert space gives a unique bounded inverse J_λ, with norm at most one and range in D(A). From v=J_λv+λA(J_λv), the definition yields A_λv=A(J_λv). For v∈D(A), let u=J_λv. Then A_λv=Av−λA(A_λv), using linearity and A_λv=(v−u)/λ∈D(A). Applying the inverse proves A_λv=J_λAv and hence the norm bound in (3).

For v∈D(A), norm(v−J_λv)=λ norm(A_λv)≤λ norm(Av)→0. The dense domain supplied by Proposition 7.1 and uniform contraction bound extend this to all H. Applying that convergence to Av and using commutation gives (5). Finally, inner(A_λv,v)=λ norm(A_λv)²+inner(A(J_λv),J_λv)≥λ norm(A_λv)². This proves (6); Cauchy–Schwarz yields λ norm(A_λv)≤norm(v), including the zero-norm case, which is exactly (7). The proof checks the full source result, not merely a weaker approximation claim.

## Witness dependence, vacuity and junk values

The membership witness hv may depend on A,λ,v; its mathematical content is simply J_λv∈D(A), and proof irrelevance prevents dependence of A’s value on the chosen proof. The universal constants are exactly one in (3) and 1/λ in (7), independent of A,v and dimension. Pointwise convergence is asserted, not operator-norm convergence or a uniform rate.

All pointwise clauses assume λ>0; the limit filter is nontrivial and supported on λ>0. Completeness plus maximality force the inverse-existence branch for every such λ. Thus neither fallback J=0 nor λ=0 division is used, including in the convergence clauses. `Classical.choose` does not change the inverse because the two-sided inverse is unique. A=0 on the whole of H is a witness to all hypotheses, giving J_λ=I and A_λ=0; A=I gives a second nonzero example, A_λ=(1+λ)⁻¹I.

All definitions have the intended mathematical meaning in this regime. There are no integrals, derivatives, quotient representatives, compact-support assumptions, L∞ dual identifications or weak-L¹ compactness claims. The Hilbert vector-space assumptions are explicit and appropriate.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` reported no warning for this statement, including no argument-free `Prop` warning. Its exit 1 came from the unrelated missing notes `Box-C1-Poincare-Wirtinger-Top` and `Interval-C1-Poincare-Top`; it also printed five unrelated paper/task status warnings and an aggregate notice of 388 upstream declarations without notes. No other comparison or seeded fixture was read, no build was claimed, and no audit or git write command was run.
