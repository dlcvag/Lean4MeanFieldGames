# Fidelity comparison — Maximal-Monotone-Symmetric-Is-Self-Adjoint

Auditor: codex (OpenAI). Date: 2026-11-28.

## Source premises recorded before Lean inspection

Brezis2011.pdf, printed p. 193, §7.4 Proposition 7.6: H is a real Hilbert space, A:D(A)⊂H→H an unbounded linear operator with dense domain. Symmetry means (Au,v)=(u,Av) for all u,v in D(A). Maximal monotonicity gives surjectivity of I+A and monotonicity. Conclusion: D(A*)=D(A) and A*=A there. The conclusion is equality of operators including domains, not merely symmetry. No constants or choices.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| H : Type* | standing | Real Hilbert-space carrier in chapter 7 |
| NormedAddCommGroup H | standing | Hilbert norm and additive structure |
| InnerProductSpace ℝ H | standing | Real inner product inducing the norm |
| CompleteSpace H | standing | Hilbert completeness |
| A : H →ₗ.[ℝ] H | source | Unbounded linear operator |
| A.domain : Submodule ℝ H | source | Linear domain D(A), not assumed to equal H |
| A.toFun : A.domain →ₗ[ℝ] H | source | Linearity on the domain |
| hA : IsMaximalMonotoneLinear A | source | Proposition 7.6 premise |
| hA.1 : IsMonotoneLinear A | source | Section 7.1 definition, printed p. 181 |
| hA.1: every v : A.domain, 0 ≤ ⟪A v,v⟫ | source | Expanded monotonicity clause |
| hA.2: every f : H | source | Surjectivity onto all H |
| hA.2: exists u : A.domain with u + A u = f | source | Expanded range(I+A)=H clause |
| hsym : A.IsFormalAdjoint A | source | Symmetry premise |
| hsym: every u : A.domain | source | First domain vector |
| hsym: every v : A.domain and ⟪A u,v⟫=⟪u,A v⟫ | source | Second domain vector and inner-product identity |

## Comparison and adversarial checks

The note and `lean/AnalysisBase/Monotone/MaximalMonotoneAdjoint.lean:32` correctly state Proposition 7.6, including equality of domains. There is no challenge to compare. I also checked the source’s definition on printed p. 181: its term “maximal monotone” is precisely positivity of ⟨Av,v⟩ and surjectivity of I+A. Thus the project predicate in `lean/AnalysisBase/Spec/Monotone/Linear.lean` does not silently assume more than Brezis. It contains exactly the two expanded clauses above. No resolvent or Yosida approximation is part of the theorem’s statement closure.

The source’s dense-domain standing assumption is a consequence here, not omitted unjustifiably: if z is orthogonal to D(A), solve u+Au=z. Then 0=⟨z,u⟩=||u||²+⟨Au,u⟩≥||u||², so u=0 and z=0. In a Hilbert space this proves density. Hence the actual Mathlib `LinearPMap.adjoint` selects its dense-domain branch rather than its zero-valued `toFun` branch. I inspected that definition in Mathlib’s `Analysis/InnerProductSpace/LinearPMap.lean:151`; the adjoint’s domain itself is the continuity domain. `IsSelfAdjoint A` unfolds to equality with this partial operator, including its domain.

Independent proof: symmetry gives A⊆A*. For y∈D(A*), solve u+Au=y+A*y. For any v∈D(A), the adjoint and symmetry identities imply ⟨y-u,v+Av⟩=0. Surjectivity lets v+Av=y-u, giving ||y-u||²=0. Thus y=u∈D(A), and the two operators agree. This establishes exactly the source conclusion, not just formal symmetry.

Definition sub-verdicts for the project predicates: body PASS (correct quadratic monotonicity and onto condition); carrier/type PASS (partially defined linear maps); representative independence PASS (no quotient-dependent values); characterization PASS (Brezis’s exact definition); arbitrary-choice independence PASS (the predicates contain only quantified equations and inequalities). The adjoint’s Riesz construction is uniquely determined on a dense domain; no arbitrary choice influences the conclusion. A=0 with full domain, and A=identity, are genuine examples; a zero operator on a proper domain fails surjectivity, so cannot exploit the junk branch. There are no conclusion constants or witnesses. Real Hilbert geometry supplies the needed vector-target hypotheses. No support, L∞ duality or L¹ compactness claim is made.

Minor metadata discrepancy: the note says the predicate lives outside Spec/; it now lives in the cited Spec module. This does not change the mathematical verdict.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 986 notes and 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a fixed-Prop warning. No warning for this statement was printed. No argument-free project Prop occurs in its statement closure. This was a fidelity inspection, not a rebuild or a new proof-check certification. No other system’s comparison was read.
