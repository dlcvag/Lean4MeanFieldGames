# Fidelity comparison: Monotone-Resolvent

Auditor: codex (OpenAI). Date: 2026-11-29. Independent source-first review; no other comparison consulted.

## Source reconstruction (recorded first)

Source premises reconstructed before opening the Lean or challenge: `literature/books/foundations/Brezis2011.pdf`, Chapter 7, section 7.1, printed pp.181–182. H is a real Hilbert space throughout the chapter. A is linear on a linear subspace D(A) of H, not necessarily everywhere defined or bounded. Monotonicity means (Av,v) >= 0 for every v in D(A); no density or closedness is part of this definition. Maximal monotonicity adds: for every f in H there is u in D(A) with u+Au=f. Proposition 7.1 proves density, closedness, and, for every real lambda > 0, bijectivity of I+lambda A and a bounded inverse of norm at most one. Only after this, the source defines J_lambda=(I+lambda A)^(-1). The source has no arbitrary zero branch. The value J_lambda f depends on A, lambda, f and is the unique u solving u+lambda Au=f.

## Comparison and verdict

Verdict: PASS

The note explicitly describes a totalized inverse, including its zero fallback, rather than claiming every partially defined linear operator has a resolvent. In the source regime (complete H, maximal monotone A, lambda>0), Proposition 7.1(c) ensures the nonzero-branch predicate holds. The source's resolvent is consequently reproduced on its entire domain of definition. Away from that domain the note accurately specifies the extra convention; it is not used as evidence of existence.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| H : Type* | standing | Real inner product space underlying the source Hilbert space. |
| [NormedAddCommGroup H] | typing | Norm/addition structure used by the real inner product space. |
| [InnerProductSpace ℝ H] | ruled | plan.md section 14 permits inner product spaces when completeness is unused; proof sketch below. |
| A : H →ₗ.[ℝ] H | source | Linear operator on a linear-subspace domain, with its linearity bundled in upstream LinearPMap. |
| lam : ℝ | source | Source positive parameter, extended to all reals with the explicitly stated fallback. |
| 0 < lam (branch test) | source | Exactly the source parameter regime. |
| J : H →L[ℝ] H (existential branch witness) | source | Bounded linear inverse guaranteed in the source by Proposition 7.1(c). |
| u : A.domain (left inverse clause) | source | Every domain element satisfies J(u+lam Au)=u. |
| f : H (right inverse clause) | source | Every target vector must have a preimage in the domain. |
| u : A.domain (right inverse witness) | source | For each f, both Jf=u and u+lam Au=f; domain membership is not omitted. |

Definition sub-verdicts: body PASS; carrier/type PASS; representative independence PASS; characterization PASS on the branch where the source defines it, with the off-domain convention explicitly stated; arbitrary-choice check PASS on the meaningful branch. In detail, for any two candidate inverses J and K and any f, the right-inverse clause for J supplies u with f=u+lam Au and Jf=u. The left-inverse clause for K gives Kf=u, hence J=K extensionally. Thus `h.2.choose` cannot alter any value. This reasoning also works without completeness, justifying that part of the extension under plan.md section 14. The off-domain zero value is a deliberate, visible convention, not a characterization of an inverse there.

J depends only on A and lam; Jf additionally depends on f. For A=0 with full domain and lam>0, J=id, so existence is not a vacuous assumption. For A=id, Jf=f/(1+lam). For a zero operator with domain {0} in a nontrivial H there is no right inverse, and the definition gives zero: this is expressly outside the source's maximal-monotone domain, not a counterexample to the reviewed definition. In particular the construction is not based merely on a right inverse with arbitrary kernel components. There are no integrals or derivatives. Limits at zero must use the positive filter and existence hypotheses, as the note says; evaluating at lam=0 yields zero rather than id.

The current source implementation is `lean/AnalysisBase/Spec/Monotone/Linear.lean`; no project-defined structure fields are hidden. The two-sided property is readable standard mathematics. `mfg.py coherence` printed no warning for this declaration or nullary Prop; it failed only on the stale ledger, with unrelated task warnings and an aggregate upstream-note count. No theorem about all uses of the definition was inferred merely from its name.
