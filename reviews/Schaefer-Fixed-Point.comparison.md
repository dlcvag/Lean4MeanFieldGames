# Fidelity comparison: Schaefer-Fixed-Point

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Evans2010.pdf, §9.2.2, pp. 538–540, Theorem 4.

X is a real Banach space throughout the subsection. For every continuous compact A:X→X, if {u: u=λA(u) for some λ∈[0,1]} is bounded, there exists u with A(u)=u. Compact means every bounded sequence has an image subsequence converging in X. The fixed point may depend on A and X.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels on the carrier types | typing | Universe polymorphism adds no mathematical hypothesis. |
| X : Type* | standing | Ambient space, universally quantified. |
| [NormedAddCommGroup X] | standing | Normed additive vector-space structure. |
| [NormedSpace ℝ X] | standing | Real/complex scalar structure and, where stated, Hilbert inner product. |
| [CompleteSpace X] | standing | Completeness in the source’s Banach/Hilbert convention. |
| A : X → X | source | Explicit source data or assumption. |
| hA_cont : Continuous A | source | Explicit source data or assumption. |
| hA_compact : ∀ s, IsBounded s → IsCompact (closure (A image s)) | source | Explicit source data or assumption. |
| s : Set X, universally quantified inside hA_compact | source | Explicit source data or assumption. |
| IsBounded s, the antecedent inside hA_compact | source | Explicit source data or assumption. |
| h_bdd : IsBounded {u : ∃ t∈[0,1], u=t•A u} | source | Explicit source data or assumption. |
| u : X in the homotopy set | source | Explicit source data or assumption. |
| t : ℝ, existentially quantified per u; 0≤t≤1; u=t•A u | source | Explicit source data or assumption. |
| u : X, existential conclusion | source | Explicit source data or assumption. |

## Comparison and adversarial checks

Source → note: Evans’s printed Theorem 4 has the CLOSED interval 0≤λ≤1 (verified on the rendered p.539; OCR confuses these signs). The note retains it and the real Banach setting. In metric spaces, compact closure of every bounded-set image is equivalent to Evans’s convergent-image-subsequence requirement: apply sequential compactness in one direction; in the other, approximate points of the closure by image points, using total boundedness and completeness/relative compactness. This premise does not assert compactness of the whole range.

Note → Lean: the declarations at `FixedPoints/Schaefer.lean:193` and challenge line 28 agree binder for binder. In particular A is an arbitrary nonlinear function. The statement uses bounded-set image compactness, not the neighborhood-of-zero predicate `IsCompactOperator`, which would be insufficient for a general nonlinear A.

Independent argument: choose M strictly above the homotopy norms, radially truncate A to radius M, and take the closed convex hull of its relatively compact image of the closed ball. In a Banach space that hull is compact. Schauder gives a truncated fixed point. If truncation is active, its norm is M and it solves u=tA(u), 0<t<1, contradicting the strict bound. Thus it is a fixed point of A. M may depend on A and its homotopy bound; the conclusion claims only one u, dependent on A and X, not a uniform selection or uniqueness.

Vacuity: A=0 satisfies every premise with homotopy set {0}, even in infinite dimension. All predicates are standard and no custom bundle hides an axiom. No integrals, derivatives, inverse-zero or arbitrary-choice value enters the conclusion. This is the full cited theorem, readable in conventional terms; the four listed density/duality/weak-compactness traps are absent.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.

