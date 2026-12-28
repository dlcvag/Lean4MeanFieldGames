# Fidelity comparison: Sesquilinear-Lax-Milgram

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Friedman1982.pdf, pp. 201,207–208 (PDF 104,107,108), Theorem 6.2.7.

H is a complex Hilbert space, also real by the p.201 convention. B is linear in x and conjugate-linear in y, bounded by C||x||||y|| with C>0, and |B(x,x)|≥c||x||² for some fixed c>0 and every x. For every bounded linear functional f there is a unique z with f(x)=B(x,z) for every x. The solution depends on B and f; no symmetry or positive-real-part coercivity is assumed.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels on the carrier types | typing | Universe polymorphism adds no mathematical hypothesis. |
| 𝕜 : Type* | typing | Scalar carrier. |
| [RCLike 𝕜] | standing | Both scalar conventions are explicitly allowed by Friedman p.201. |
| H : Type* | standing | Ambient space, universally quantified. |
| [NormedAddCommGroup H] | standing | Normed additive vector-space structure. |
| [InnerProductSpace 𝕜 H] | standing | Real/complex scalar structure and, where stated, Hilbert inner product. |
| [CompleteSpace H] | standing | Completeness in the source’s Banach/Hilbert convention. |
| B : H →L[𝕜] H →L⋆[𝕜] 𝕜 | source | Bundles first-variable linearity, second-variable conjugate linearity and a uniform product norm bound. |
| c : ℝ | source | Explicit source data or assumption. |
| hc : 0<c | source | Explicit source data or assumption. |
| hcoer : ∀ x, c‖x‖²≤‖B x x‖ | source | Explicit source data or assumption. |
| x : H inside hcoer | source | Explicit source data or assumption. |
| f : StrongDual 𝕜 H | source | An arbitrary continuous scalar-linear functional, not conjugate-linear. |
| z : H, unique existential conclusion | source | Explicit source data or assumption. |
| x : H, universal inside representation equality | source | Explicit source data or assumption. |
| Alternative z′ in the uniqueness quantifier | source | Uniqueness among all solutions of the same representation. |

## Comparison and adversarial checks

Source → note: Friedman pp.207–208 explicitly requires modulus coercivity, not Re B(x,x)>0, and is linear in the first argument. The note retains exactly that orientation. The positive boundedness constant C is encoded by continuity of the curried sesquilinear map: ||B x y||≤||B||||x||||y||; a positive C can always be obtained by increasing ||B||. Conversely a product bound gives continuity of the curried map, so the bundle imposes no hidden regularity assumption.

Note → Lean: implementation line 215 and challenge line 39 agree. In the conclusion it is f(x)=B(x,z), not B(z,x); swapping those positions would be wrong over ℂ. StrongDual denotes the ordinary continuous linear dual, compatible with the first-variable linearity. The coercivity constant is quantified BEFORE x and f, uniformly over H.

Independent modulus-coercivity proof: Riesz represents B(x,y)=⟨Ty,x⟩ in Mathlib’s conjugate-first convention, producing a bounded linear T. Coercivity implies ||Ty||≥c||y||, hence injectivity and closed range. If v is orthogonal to the range, B(v,v)=0 and coercivity forces v=0; the range is dense and therefore all H. Represent f by its Riesz vector and invert T. This verifies that no symmetry or real-part coercivity was smuggled in. The unique z depends on B and f; c is a certificate, not additional solution data. Source and Lean make no extra uniform estimate claim.

Vacuity example B(x,y)=x·conj(y) on ℂ, c=1; for f(x)=a x the unique z is conj(a). This also tests conjugation orientation. On the zero Hilbert space the conclusion remains genuinely true. No junk derivative/integral/division or project-defined structure enters; the known L∞ and weak-L¹ traps are absent.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.

