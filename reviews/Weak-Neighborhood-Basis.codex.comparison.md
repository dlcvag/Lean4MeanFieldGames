# Fidelity comparison: Weak-Neighborhood-Basis

Audit system: codex. Date: 2026-11-23. Source reconstructed before reading the note body, Lean statement, or challenge. Only citation metadata was consulted first. Source: `literature/books/foundations/Brezis2011.pdf`, checked against bibliography key `brezisFunctionalAnalysisSobolev2010` (the bibliography correctly records publication year 2011 despite the key suffix). No other comparison was read.

## Source premises and quantifiers (recorded first)

Brezis §3.2, Proposition 3.4, printed p.57. The standing setting is a real Banach space E, its continuous real dual E′, and the weak topology σ(E,E′), defined as the initial topology of all evaluations x ↦ f(x). For every x₀∈E, every finite family f₁,…,f_k∈E′ and every real ε>0, V={x∈E : |f_i(x−x₀)|<ε for all i} is a neighborhood of x₀. As the family and ε vary these sets form a neighborhood basis: every neighborhood of x₀ contains one such V. No completeness enters this initial-topology argument. ε may depend on the neighborhood and finite family, not on the variable x. The proof uses the minimum of finitely many positive interval radii. An empty finite family gives E and causes no problem.

## Source against note; note against Lean

The Statement reproduces all of Proposition 3.4, with the explicit and valid removal of completeness in Fidelity. The finite-list/finite-set distinction loses nothing: duplicate tests have no effect. The production declaration in `lean/AnalysisBase/FunctionalAnalysis/WeakNeighborhoods.lean:47` and challenge declaration have identical parameters, positivity condition, and set formula. The center is an arbitrary `x₀ : E`; the basis is on its weak-space image, and the inverse type-synonym map returns each varying `y` to E before subtraction. No test functional is assumed weakly continuous by an extra hypothesis: this is the defining topology.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe level needed to represent the source space in Lean. |
| `E : Type u_1` | source | The arbitrary underlying vector space E of the source. |
| `[NormedAddCommGroup E]` | ruled | Normed rather than Banach: plan.md section 14, “Functional analysis” and “Target spaces”; proof below removes completeness. |
| `[NormedSpace ℝ E]` | standing | Real vector-space and norm compatibility in Brezis §3.2. |
| `x₀ : E` | source | Arbitrary center in Proposition 3.4. |
| `p : Finset (StrongDual ℝ E) × ℝ` in the basis predicate | source | Arbitrary finite family and common real radius. |
| `0 < p.2` | source | Strictly positive radius. |
| `p` in the basis-set function | source | The same indexing pair determines each neighborhood. |
| `y : WeakSpace ℝ E` | source | Arbitrary point tested for membership in V. |
| `f : StrongDual ℝ E` in `∀ f ∈ p.1` | source | Every continuous linear functional in the finite family. |
| `f ∈ p.1` | source | Only the finitely selected tests constrain V. |
| `t : Set (WeakSpace ℝ E)` in `HasBasis.mem_iff'` | source | Every candidate neighborhood; the basis property is not limited to a sequence. |
| `i` in `∃ i, 0 < i.2 ∧ V(i) ⊆ t` after unfolding `HasBasis` | source | Some finite test family and radius refine each neighborhood. |
| `0 < i.2` after unfolding `HasBasis` | source | The refining neighborhood has a strictly positive radius. |

## Independent proof and witness dependence

For any real normed E, each test evaluation is continuous for the initial weak topology. Thus a finite intersection of the indicated open strips is open and contains x₀. Conversely, every neighborhood contains a finite intersection of evaluation preimages of real neighborhoods. For finitely many such open sets, choose one positive ε below all their radii about the evaluated center. Its strip intersection is contained in the original neighborhood. This proves the generalized statement without completeness and serves the identified use of explicit weak neighborhoods in the functional-analysis library (plan.md section 14).

The finite family and ε may depend on E, x₀, and the neighborhood being refined; neither depends on the varying y. The theorem claims the entire neighborhood filter via `HasBasis.mem_iff'`, not merely that some sets are neighborhoods.
## Definitions and semantic checks

`StrongDual ℝ E` is the upstream abbreviation `E →L[ℝ] ℝ`, not the algebraic dual. `WeakBilin` retains its carrier and equips it with the topology induced by the evaluation map into a product of real lines. `WeakSpace ℝ E` uses the flipped dual pairing, and `WeakDual ℝ E` uses the dual pairing itself. The conversion maps are identity linear equivalences, not chosen representatives. These definitions were inspected in Mathlib's `ContinuousLinearMap/Basic.lean` and `Spaces/WeakDual.lean`, `Spaces/WeakBilin.lean`.

Definition-body check: correct evaluation pairing. Carrier/type check: the correct primal or continuous-dual carrier with only the topology changed. Representative-independence check: no quotient representatives occur. Characterization check: the initial topology is exactly the source topology. Arbitrary-choice check: there is no fallback value or `Classical.choose` in the objects determining this statement. There is no project-defined structure or bundle whose fields hide further assumptions.

Vacuity and endpoints: E=ℝ, x₀=0, the singleton identity functional and ε=1 give (−1,1). Every center belongs to every permitted V; the empty finite set gives all E. ε=0 is intentionally excluded, exactly as in the source, not an omitted exponent endpoint. No integral, derivative, division, extended-real conversion, or dimension fallback is present. The compact-support, L∞-duality, vector-target, and L¹-subsequence traps do not apply. Standard real normed-space language and finite tests are readable; this is the full basis theorem.

## Mechanical warnings

The centrally run `python3 tools/mfg.py coherence` completed with exit 1 because the built book edition is out of date. Its only named warnings concerned unrelated open tasks `GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, and `GPSM16-Lemma-Parameters`; its global informational inventory lists 331 upstream declarations without notes. It printed no warning for this statement and no zero-argument `Prop` warning. The target files import Mathlib directly and introduce no project-defined statement bundle or fixed `Prop` assumption. No build, audit-record command, or git write was run.

Verdict: PASS
The source, note, production statement, and challenge agree; the removal of completeness has the independent proof above, and no excess assumption or weakened conclusion occurs.
