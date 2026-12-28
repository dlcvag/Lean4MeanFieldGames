# Independent fidelity comparison: Lipschitz-Extension-Into-Euclidean-Space

## Source reconstruction recorded before project statement inspection

Audit system: codex. Source-only reconstruction, 23 November 2026. I read AGENTS.md and plan.md section 7 and section 14, then Evans–Gariepy (2015), Definition 3.1 and Theorem 3.1, printed pp. 101–102, through the supplied local PDF extraction. I have not read this note, its metadata, its Lean/challenge, or any earlier comparison in this audit.

The source quantifies over dimensions n,m, a completely arbitrary subset A of Euclidean R^n, and a map f:A→R^m which is Lipschitz. Both norms/distances are Euclidean. Definition 3.1 calls f Lipschitz when a finite constant C bounds |f(x)-f(y)| by C|x-y| for every x,y∈A; Lip(f) is the least such nonnegative constant (equivalently the supremum of difference quotients). No closure, compactness, measurability, boundedness or nonemptiness of A is imposed in the theorem. The conclusion is existence of a globally Lipschitz extension F:R^n→R^m, pointwise equal to f on A, with Lip(F)≤sqrt(m)Lip(f). The witness F may depend on A and the entire map f, and its bound depends only on m and the given Lipschitz bound. The proof extends each scalar coordinate by the McShane infimum and sums squares; the empty domain can be treated separately with the zero map. The following remark mentions Kirszbraun's stronger constant-preserving Euclidean extension but is not the theorem's displayed conclusion.


## Inspected project material and independence

After recording the source reconstruction above, I read `vault/AnalysisBase/Lp/Lipschitz-Extension-Into-Euclidean-Space.md`, `lean/AnalysisBase/Lp/LipschitzExtension.lean`, and `Challenges/AnalysisBase/Lp/LipschitzExtension.lean`. I inspected the actual definitions of `LipschitzWith` and `LipschitzOnWith` in Mathlib's `Topology/EMetricSpace/Lipschitz.lean`, and `EuclideanSpace` in `Analysis/InnerProductSpace/PiL2.lean`. The note's statement authors are Antigravity, not Codex. No previous comparison or seeded fixture was read. `docs/SPEC_CHANGES.md` contains no special ruling for this target. The generalization is assessed under plan.md section 14.

## Binder table

The target uses no project-defined predicate, structure, bundle, or hidden field. Standard upstream predicates are unfolded below rather than treated as opaque assumptions. Existential and nested quantifiers are included for completeness.

| Binder or hypothesis | Classification |
|---|---|
| Universe level of `α` | typing |
| `α : Type*`, replacing the source's Euclidean domain; plan.md section 14, proof sketch below | ruled |
| `[PseudoMetricSpace α]`; plan.md section 14, proof sketch below | ruled |
| `m : ℕ`, target dimension | source |
| `f : α → EuclideanSpace ℝ (Fin m)`, total presentation of a map on A | typing |
| `A : Set α`, unrestricted domain subset | source |
| `K : ℝ≥0`, a finite nonnegative Lipschitz bound as in Definition 3.1 | source |
| `hf : LipschitzOnWith K f A` | source |
| `x : α` quantified in `hf` | source |
| `x ∈ A` in `hf` | source |
| `y : α` quantified in `hf` | source |
| `y ∈ A` in `hf` | source |
| Inequality `dist (f x) (f y) ≤ K * dist x y` in `hf` | source |
| Existential `g : α → EuclideanSpace ℝ (Fin m)` | source |
| `LipschitzWith (NNReal.sqrt m * K) g` | source |
| Universal `x : α` in the global Lipschitz conclusion | source |
| Universal `y : α` in the global Lipschitz conclusion | source |
| `Set.EqOn g f A` | source |
| Universal `x : α` in `EqOn` | source |
| Membership hypothesis `x ∈ A` in `EqOn` | source |

## Source, note, and Lean comparison

The Statement explicitly says pseudometric domain, Euclidean target, arbitrary subset, and arbitrary bound K. Its Fidelity section accurately contrasts the Euclidean source and the least source constant. The named implementation and challenge have the same parameters and conclusion. This is the extension theorem itself, with the quantitative sqrt(m) bound and pointwise agreement, not a lemma that merely assumes an extension.

Independent proof of the generalization allowed by plan.md section 14: for nonempty A, fix a₀∈A and put G_i(x)=inf_{a∈A}(f_i(a)+K d(x,a)). This infimum is finite: evaluation at a₀ bounds it above and the Lipschitz inequality plus the triangle inequality bounds it below by f_i(a₀)-K d(x,a₀). The same inequalities prove G_i=f_i on A and |G_i(x)-G_i(y)|≤K d(x,y), using no separation property of the domain. Squaring and summing the m coordinate inequalities gives the Euclidean sqrt(m)K bound. For A empty use g=0; for m=0 the target is a singleton. Thus the generality does not require additional algebra or geometry and provides one reusable extension theorem including the source's Euclidean application, the use named in the note. Zero-distance domain points automatically receive equal values in every Lipschitz map.

An arbitrary given map on the subtype A can be extended by zero as a *total input function*, without claiming that this temporary totalization is Lipschitz outside A. `LipschitzOnWith` ignores those outside values. Conversely the conclusion restricts exactly to the original map. Taking K to be the finite least Lipschitz constant recovers the source bound, since that constant itself satisfies the non-strict Lipschitz inequalities; there is no epsilon loss. The extension may depend on all of α,A,f,K,m, with its advertised bound depending only on m,K. No uniform choice across different f is promised.

## Definitions, edge cases, and known traps

`EuclideanSpace ℝ (Fin m)` unfolds to `PiLp 2`, so the codomain norm is Euclidean, not the sup norm on a function space. `NNReal.sqrt` is the nonnegative square root; its product with K is exactly sqrt(m)K. The edistance predicates reduce to ordinary real-distance inequalities because the ambient pseudometric distances are finite. These bodies, carriers, and interpretations are correct. There are no representatives or quotient choices in the target. Noncomputable coordinate choices in a proof merely select an existential extension and do not change the claim.

The hypotheses are satisfiable: the constant zero f, any A, and K=0 work on every pseudometric space. Empty A, empty α, m=0, singleton sets, and K=0 cause no missing hypotheses. No integral, derivative, infinite series, or division is used in the target; hence no junk-value path exists. No endpoint exponent is present. The target-space restriction is appropriate for the stated sqrt(m) coordinate argument. Compact support on restricted measures, scalar duality, and weak compactness in L¹ do not occur.

The source, Statement, and target are readable in standard metric-space language, and the stated generalization has its own proof above. No target-specific/nullary-Prop coherence warning was reported by the parent run; the unrelated stale-book and project-wide upstream-note warnings do not create an assumption in this declaration. No build or audit-record mutation was performed in this review.

The generalization is true, disclosed, and authorized by plan.md section 14; no source hypothesis or conclusion is silently lost.

Verdict: PASS
