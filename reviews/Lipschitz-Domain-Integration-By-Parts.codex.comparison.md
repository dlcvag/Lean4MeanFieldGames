# Fidelity comparison (codex, 6 December 2026)

## Source reconstruction, written before reading the note body or Lean

Source files checked in `literature/books/foundations/`: `Evans2010.pdf` and `EvansGariepy2015.pdf`. Bibliography keys and editions match. Only citation-bearing lines of the notes were extracted to locate these passages; the statements and Lean were not opened before this reconstruction. No other comparison was read.

Evans Appendix C.2 Theorem 2 p. 712: bounded open U with C¹ boundary (standing convention), every u,v∈C¹(closure U), each coordinate i, integral_U (partial_i u)v = −integral_U u(partial_i v)+integral_boundary uv nu_i. Evans–Gariepy §4.3 Theorem 4.6(ii), p. 156: bounded open Lipschitz U, 1≤p<∞, every f∈W^(1,p)(U), and every globally C¹ vector field phi, with trace Tf and unit outer normal, satisfy the divergence identity. Neither printed theorem states the two-Sobolev-function conjugate-exponent version. That extension needs its own product/approximation argument: for 1/p+1/q=1, Holder controls both volume products and the product of L^p and L^q traces. The endpoint pairs (1,∞) and (∞,1) also make sense, but cannot be justified by norm density of smooth functions in W^(1,∞). A bounded Lipschitz extension and mollification supply uniformly bounded endpoint approximants and a.e. convergence; dominated convergence paired with L¹ handles the endpoints. Trace and weak derivative are equivalence classes, so the formula must be independent of their representatives.

## Source → note → Lean

Verdict: PASS

The note explicitly identifies this as a project lemma and distinguishes both printed smooth-factor formulas from the two-Sobolev-factor consequence. Its Statement includes all conjugate exponent pairs, including (1,∞) and (∞,1), and concludes all three integrands are integrable. This meets the section 7 rule for a project lemma rather than attributing an unprinted formula verbatim to a source.

The theorem at line 391 of `lean/AnalysisBase/Sobolev/LipschitzGreen.lean`, including the section parameters hb, hΩ and hν, matches its challenge. The left and right volume derivatives are `TauCeti.W1p.gradient`, i.e. weak gradients; they are not `fderiv` of an arbitrary representative. The boundary factors are traces T u and S v, not ambient representatives restricted naively to the frontier. The surface measure is already restricted to that frontier. Sign, coordinate, factor ordering and all three integrability conjuncts match the prose.

## Binder and bundle inventory

The ruled rows for the two-function extension use the explicit project-lemma permission in section 7; the independent argument follows the table. Source trace requirements and the usual Sobolev definitions are expanded separately. Repeated rows apply at both exponents.

| Binder or hypothesis | Classification | Reason / expanded content |
|---|---|---|
| `n : ℕ` | standing | Ambient dimension d=n+1≥1; n=0 is the one-dimensional domain case. |
| `Ω : Opens (Ambient (n+1))`, carrier field | source | An arbitrary domain subset of the stated Euclidean space. |
| `Ω.isOpen` (Opens proof field) | standing | The source works on open sets. |
| `hb` | source | Ω is bounded. |
| `hΩ : HasLipschitzBoundary Ω` | source | Every boundary point admits a local Lipschitz epigraph chart. |
| `HasLipschitzBoundary`: point `x` | source | Universally quantified ambient point. |
| `HasLipschitzBoundary`: `x ∈ frontier Ω` | source | The local-chart requirement is on boundary points. |
| `HasLipschitzBoundary`: existential chart `c` and `c.Fits Ω x` | source | The chart may depend on the boundary point; it does not assert the conclusion of Gauss–Green. |
| `ν` | source | Arbitrary normal representative. |
| `hν` | source | The outward-normal condition. |
| `p` | ruled (plan.md section 7, Restricted statements and project lemmas) | First exponent in the two-Sobolev-factor consequence, including ∞. |
| `q` | ruled (plan.md section 7, Restricted statements and project lemmas) | Second exponent, conjugate to p. |
| `Fact (1 ≤ p)` | standing | Sobolev Banach exponent range; Fact merely packages the inequality. |
| `Fact (1 ≤ q)` | standing | Same range for the second factor. |
| `p.HolderConjugate q`, field `inv_add_inv_eq_inv` | ruled (plan.md section 7, Restricted statements and project lemmas) | Exactly p⁻¹+q⁻¹=1 in ENNReal; includes the two endpoint pairs. |
| `T` | source | Continuous linear trace map at p; the endpoint extension is justified below. |
| `T` linear-map laws and continuity | source | Bounded linearity of the trace theorem, encoded by a continuous linear map. |
| `hT : IsBoundaryTrace Ω p T` | source | Agreement with continuous boundary values, expanded below. |
| `S` | source | Continuous linear trace map at q. |
| `S` linear-map laws and continuity | source | Same bounded-linearity property at q. |
| `hS : IsBoundaryTrace Ω q S` | source | Same trace agreement property at q. |
| `u : W1p volume Ω p` | ruled (plan.md section 7, Restricted statements and project lemmas) | Every first Sobolev factor in the asserted extension. |
| `v : W1p volume Ω q` | ruled (plan.md section 7, Restricted statements and project lemmas) | Every second Sobolev factor, without additional boundedness except that supplied by q=∞. |
| `i : Fin (n+1)` | source | Every coordinate. |
| Volume and boundary integration variables `x` | typing | Dummy variables, with their respective measures. |
| `W1p` interface parameters: `E`, measurable/normed/inner-product/finite-dimensional/Borel instances | typing | All fixed here to the standard Euclidean space; no extra abstract target premise. |
| `W1p` interface parameters: measure `mu`, Haar instance | standing | Fixed to Euclidean Lebesgue volume. |
| `W1p` interface parameters: open set `Omega`, exponent and Fact lower bound | standing | The same Ω and p or q already listed, not new variables. |
| Sobolev jet value component | standing | L^p scalar equivalence class on Ω (L^q for v). |
| Sobolev jet gradient component | standing | L^p Euclidean-vector equivalence class on Ω (L^q for v). |
| Sobolev submodule membership / weak-derivative condition | standing | For every smooth compactly supported interior test ψ and direction w, integral of Dψ(w)u+ψ⟨Du,w⟩ is zero. |
| Weak-derivative test `ψ`, its smoothness and support compactly contained in Ω | standing | The distributional definition uses genuine interior test functions. |
| Weak-derivative direction `w` | standing | Every Euclidean direction. |
| Lp component measurability and finite p-norm (or finite essential sup) | standing | Usual Lp membership; no bare nonintegrable weak-derivative equations. |
| `IsBoundaryTrace`: parameters Ω, exponent, lower-bound instance, operator | typing | Reuse of already listed data. |
| `IsBoundaryTrace`: universally quantified Sobolev element `u` | source | Trace agreement required for each Sobolev element having a continuous representative. |
| `IsBoundaryTrace`: universally quantified representative `f` | source | Real function on the ambient Euclidean space. |
| `IsBoundaryTrace`: `ContinuousOn f (closure Ω)` | source | Continuous boundary values in EG Theorem 4.6(i). |
| `IsBoundaryTrace`: a.e. equality of the value with f in Ω | source | f represents the Sobolev element; the trace then agrees a.e. with f on the boundary. |
| `IsBoundaryTrace`: point in the concluding boundary-a.e. equality | source | Equality modulo surface-null sets, not of arbitrary representatives pointwise. |
| `LipschitzChart.motion` | source | Rigid coordinate change; the inverse, affine and isometry laws encode that change. |
| `LipschitzChart.graph` | source | Real graph function on the tangential Euclidean space. |
| `LipschitzChart.lip` | source | A finite nonnegative Lipschitz constant; no bound uniform over all domains is imposed. |
| `LipschitzChart.radius` | source | Radius of the local coordinate neighborhood. |
| `LipschitzChart.lipschitz` | source | The graph satisfies the Lipschitz inequality with that constant. |
| `LipschitzChart.radius_pos` | source | The coordinate neighborhood has strictly positive radius. |
| `Fits`: chart `c`, set `Ω`, center `x₀` | source | Local equality of Ω with the strict epigraph inside the open chart ball, after the motion. |
| `graphRegion`: carrier `E` | typing | In these statements instantiated to Euclidean tangential space. |
| `graphRegion`: function `φ` and point `x` | source | Membership means φ(x.snd) < x.fst; the strict sign makes Ω lie above the graph. |
| `Ambient n`, `ChartSpace n`: dimension parameter | typing | EuclideanSpace with Fin coordinates and WithLp 2 give the Euclidean, not maximum, norm. |
| `IsOutwardNormal`: domain `Ω` | source | Domain whose boundary carries the normal. |
| `IsOutwardNormal`: field `ν` | source | A representative of the outer normal field. |
| `IsOutwardNormal`: `Measurable ν` | standing | Borel representative of an almost-everywhere geometric field; a Borel version can be chosen. |
| `IsOutwardNormal`: universal chart `c` | source | Normal is independent of every valid graph description. |
| `IsOutwardNormal`: universal center `x₀` | source | Center need not itself be on the boundary; only the boundary portion in the ball matters. |
| `IsOutwardNormal`: premise `c.Fits Ω x₀` | source | Only valid local epigraph descriptions constrain the field. |
| `IsOutwardNormal`: a.e. point `x` and premise `x ∈ ball x₀ c.radius` | source | Agreement with the rotated graph normal on this chart portion, using boundary measure. |
| `graphNormal`: graph `γ`, tangential point `y` | typing | Total formula for the geometric normal, with gradient zero where unavailable; geometrically used with Lipschitz graphs. |
| `LipschitzChart.outwardNormal`: chart `c`, ambient point `x` | source | Inverse linear isometry applied to the graph normal at the tangential coordinates. |
| `boundaryMeasure`: dimension `n`, set `Ω` | standing | Normalized H^n restricted to frontier Ω. |
| `surfaceHausdorff`: dimension `n` | standing | Coefficient volume(B_R^n(0,1))/2^n multiplying diameter-gauge Hausdorff measure. |

## Independent proof sketch, including endpoints

For finite conjugate p,q, extend Sobolev functions from the bounded Lipschitz domain and approximate by restrictions of globally smooth compactly supported functions. These restrictions are dense in W^(1,p)(Ω) and W^(1,q)(Ω); they are not required to vanish near ∂Ω. Apply scalar Gauss–Green to the product of two approximants. Holder controls the volume terms and, since T and S are bounded into the corresponding boundary Lp spaces and |ν_i|≤1 a.e., the boundary product. Passing to the limit gives the displayed formula.

For p=1,q=∞, fix v∈W^(1,∞)(Ω). Finite volume gives v∈W^(1,2)(Ω), with the same value and weak gradient a.e. Its Lipschitz extension/continuous representative on closure Ω identifies its L² trace and L∞ trace with the same boundary function. For a smooth u, apply the already established (2,2) formula to u and v viewed in W^(1,2). Then approximate only u in W^(1,1). Multiplication by v, Dv and its L∞ trace is bounded on the appropriate L¹ spaces, so every term passes to the limit. Exchange u and v and rearrange the identity for (∞,1). No norm-density claim in W^(1,∞) is needed. The inspected proof follows this second route through `green_one_top` and `green_symm`; it matches the independent source reconstruction's endpoint concern.

Trace existence for finite p is EG Theorem 4.6. At ∞ it follows from the bounded Lipschitz extension and Lipschitz representative; restricting that representative to the boundary is linear and bounded in the essential sup norm. Its sup on the closure is controlled by its essential sup inside Ω, since each relative neighborhood at a closure point meets the open domain in positive volume. Thus hT and hS are satisfiable also at the endpoints. Uniqueness at finite p follows by density; at ∞ every element has the continuous representative just used, and the defining trace property determines its trace. The formula consequently holds for any T and S satisfying their definitions, not merely a favorable pair of choices.

## Definitions, junk values and known traps

The interface `W1p` is an abbreviation of TauCeti's closed subspace of value/gradient Lp jets. Reading `mem_w1pSubmodule_iff` in the pinned TauCeti `W1p/Basic.lean` verifies the distributional identity and genuine interior tests. The candidate weak derivative is the inner product with the gradient component. These are not arbitrary jets or classical derivative fallbacks. Lp coercions choose measurable representatives, but a.e. changes do not change any product integral: there are only finitely many factors, and each equality is taken with respect to the correct volume or boundary measure. The definition of a trace uses equality a.e. in Ω followed by continuous boundary values, preventing boundary values of an arbitrary volume representative from entering the formula.

Holder and |ν_i|≤1 establish all three integrability statements, including the L¹×L∞ endpoints. Consequently none of the Bochner integrals can exploit the nonintegrable-zero convention. The scalar trace factors and finite-dimensional Euclidean weak gradient have the necessary completeness and measurability. No argument identifies (L∞)* with L¹, and no weakly convergent subsequence is inferred from L¹ boundedness.

Nonvacuity: on Ω=(0,1), take u(x)=x and v(x)=1. They belong to all the exponents in question, the endpoint traces are evaluation at 0 and 1, the normals are −1 and +1, and the formula is 1=0+1. This tests the sign and a nonzero boundary term. Higher-dimensional balls and smooth restrictions give further examples. Empty Ω is harmless but not the sole instance.

There is no existential constant or witness in the conclusion. Domain-dependent trace norms and extension constants are used only to justify continuity; they are not asserted uniform over domains or exponents. The final equality is universal in u,v,i,ν,T,S for the chosen Ω,p,q. Every hypothesis has a standard Sobolev or geometric interpretation. The statement is the full two-factor Green formula described by the note, with all conjugate endpoints retained.

## Mechanical check and scope

Ran `python3 'tools/mfg.py' coherence` in this worktree: 1069 notes, 0 problems. It printed five unrelated proved-note/open-task warnings (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters), and an aggregate notice of 426 upstream declarations without notes. It printed no warning for this statement or its closure, in particular no argument-free Prop warning. Inspection of the relevant local definitions found no fixed unproved claim disguised as a hypothesis. This is a fidelity audit of source and statement text, not a new build or kernel replay. No other system's comparison or seeded-test fixture was read.
