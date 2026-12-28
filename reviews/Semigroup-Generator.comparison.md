# Fidelity comparison: Semigroup-Generator

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

Evans, literature/books/foundations/Evans2010.pdf, §7.4.1, pp. 434–435, (4)–(9): X is a real Banach space. A family S(t), t ≥ 0, consists of bounded linear endomorphisms, S(0)=I, S(t+s)=S(t)S(s), and every orbit is continuous on [0,∞). The standing assumption before (8) is contraction, ‖S(t)‖≤1. D(A) comprises precisely those u∈X for which the right limit of (S(t)u−u)/t exists in X; Au is that limit. Thus for every u,v, graph membership means exactly that right limit is v. No value outside D(A) is prescribed.

Verdict: PASS — The partial operator and its graph describe exactly the right-limit construction, including the explicitly broadened normed-space/operator-family setting.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| X : Type* | typing | Carrier of the normed space |
| [NormedAddCommGroup X] | ruled | plan.md section 14; justified by the independent proof sketch below; completeness is unnecessary for an existing limit |
| [NormedSpace ℝ X] | standing | Real scalar convention of Evans §7.4.1 |
| S : ℝ → X →L[ℝ] X | ruled | plan.md section 14; justified by the independent proof sketch below; note explicitly omits semigroup axioms |
| u : X (graph theorem) | source | Arbitrary point in the ambient space |
| v : X (graph theorem) | source | Arbitrary candidate generator value |
| domain limit witness v | source | Existence in Evans (8) |
| limit parameter t→0⁺ | source | Right limit in (8)–(9) |

## Source → note → Lean

Read `lean/AnalysisBase/Spec/TimeSpaces/Semigroup.lean:69` and `lean/AnalysisBase/TimeSpaces/ContractionSemigroup.lean:39`. The note states a real normed space and an arbitrary bounded-linear operator family, rather than silently retaining Evans's Banach/contraction assumptions. The source construction is unchanged on Evans's setting. Extending S to negative times is harmless: the right filter never inspects them. There is no challenge to compare.

Independent generalization proof: each difference quotient is linear in u. Limits preserve addition and scalar multiplication, so their convergence domain is a linear subspace. On that domain the limit is unique because X is Hausdorff and the right-neighborhood filter is nontrivial. These facts require neither completeness nor semigroup laws. This supports the reusable normed-space definition under section 14.

## Separate definition verdicts

- Body: PASS. `domain.carrier` is exactly existence of a right limit; `toFun` returns that limit.
- Carrier/type: PASS. `X →ₗ.[ℝ] X` has a submodule domain and a linear map defined on its subtype, not a total map with a fabricated outside-domain value.
- Independence of representatives: PASS. There is no quotient; domain proof witnesses do not change the value, by uniqueness of limits.
- Characterization: PASS. `mem_semigroupGenerator_graph_iff` is an iff for every u,v, not merely one inclusion or consistency with the source.
- Arbitrary choice: PASS. `u.2.choose` selects the unique limit and cannot affect the mathematical operator.

Vacuity witness: S(t)=I has D(A)=X and A=0. For S(t)=0, the construction may have only the zero vector in its domain; that is a legitimate arbitrary-family case, not evidence that all families are semigroups. Although t⁻¹ is totalized at 0, the punctured right limit excludes 0. No derivative or integral fallback is used. The graph theorem has no unspecified constants; v is universally quantified. The statement is readable and provides the full definition, not a weak target.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No statement-specific warning was printed. I also inspected the project definitions used here; none assumes a fixed zero-argument proposition. This is a fidelity audit, not a fresh compilation or kernel replay. No audit/approval command was run; no other comparison was read.
