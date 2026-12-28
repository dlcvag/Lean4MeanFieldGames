# Convex duality: coverage and statement plan

Prepared 3 November 2026 for delegated task `CONVEX-PLAN`. **Planning only:** nothing below
is a proved project result, an approved definition, or an approved challenge. The code at the
end contains intentional `sorry` placeholders and was compiled only in a temporary directory.

## Scope and evidence

The requested chain is Hahn–Banach → separation → local support/subgradients → conjugates
and Fenchel–Young → Fenchel–Moreau → Fenchel equality → Fenchel–Rockafellar with its
continuity qualification → sum/composition rule and distance duality. The stationary paper
also motivates the two infimal-convolution follow-ups below.

The source inventory has 35 entries. The companion
[`ConvexDualityLecture-classified.csv`](../paper_registry/inventory/ConvexDualityLecture-classified.csv)
preserves its original five columns and adds the four requested classification columns.
It records **5 Mathlib, 11 partly Mathlib, 19 missing, and 0 project** entries. These are coverage
categories, not formal proof or fidelity-approval counts. `mathlib` means the result is available
at the pin up to ordinary specialization/assembly; `partly-mathlib` means a stated clause,
setting, or interface remains missing. Semicolons in `where` separate exact declaration names.
A missing row has an empty `where`, because inventing a declaration would misstate coverage.
`checked` means a source statement was compared with the lecture; `name-only` on a missing
row means there was no existing declaration to compare, not that absence has been proved.

The authoritative inputs are local sources, not online Mathlib documentation:

| Input | Version / SHA-256 |
|---|---|
| This clone before work | Git `a642567c647dd909309c0ec2a430cb05db06592a` |
| Lean | `leanprover/lean4:v4.35.0` |
| Mathlib | `.lake/packages/mathlib`, Git `56a005855ea17e0b0958f73ec801ae140b0a1679` (manifest pin v4.35.0) |
| Lecture | `literature/notes/ConvexDuality/convex_duality_lecture.tex`, SHA-256 `582d2a6ab841d9cad876e51de8d1a7d6571b2cc88b873709faf752038af3ec93` |
| Gomes–Ricciardi | `literature/papers/GomesRicciardi2026/final_version.tex`, SHA-256 `5d1479733b76680bd2354ad31c2a21e0c0503564368cdde5d8942eb0ce7fdba3` |
| Ferreira–Gomes–Üçer | `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293` |

The three literature paths were read under
``; line references below refer to those
files, at these hashes. No bibliography keys were added or changed.

## What can be reused

* **Hahn–Banach and separation:** `exists_extension_of_le_sublinear`,
  `exists_extension_norm_eq`, `exists_dual_vector`, `geometric_hahn_banach_open`, and
  `geometric_hahn_banach_closed_point`. The lecture's local-upper-bound continuity argument
  and quantitative separation gap still need thin corollaries. Existing files include
  `Mathlib/Analysis/Normed/Module/HahnBanach.lean` and
  `Mathlib/Analysis/LocallyConvex/Separation.lean`.
* **Gauge:** `gauge`, `gauge_nonneg`, `gauge_add_le`, `gauge_smul_of_nonneg`,
  `continuous_gauge`, and `setOfPred_gauge_lt_one_eq_self_of_isOpen` cover Lemma 3.1;
  the open neighborhood of zero supplies absorption. Do not introduce another Minkowski gauge.
* **Baire:** `BaireSpace.of_completelyPseudoMetrizable`, `dense_iInter_of_isOpen`, and
  `interior_iUnion_of_isClosed` cover Theorem 4.4. Nonemptiness matters for the assertion that
  a closed cover has a member with nonempty interior. There is no reason to prove Baire again.
* **Real convex functions:** `ConvexOn.isBoundedUnder_abs`,
  `ConvexOn.exists_lipschitzOnWith_of_isBounded`, and `ConvexOn.continuousOn_tfae` supply
  useful normed-space local estimates. `ConvexOn.locallyLipschitzOn_interior` has a
  finite-dimensional assumption: it is not the lecture's Banach/Baire theorem.
* **Affine approximation:** `ConvexOn.exists_affine_le_of_lt`,
  `ConvexOn.real_sSup_affine_eq`, and `ConvexOn.real_univ_sSup_affine_eq`, in
  `Mathlib/Analysis/Convex/Approximation.lean`, concern real-valued functions (the domain
  version has closed-domain assumptions). They are substantial proof ingredients, but do
  not give the extended-valued affine-envelope theorem or Fenchel–Moreau as stated here.
* **Project:** `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient` and
  `AnalysisBase.Convex.contDiff_of_continuous_subgradient`, in
  [`lean/AnalysisBase/Convex/Subgradient.lean`](../lean/AnalysisBase/Convex/Subgradient.lean),
  already give differentiability from a continuous subgradient field on a real inner product
  space. They help the stationary application but are not the lecture's Banach subgradient
  existence theorem or its differentiable-case converse.

Case-insensitive searches throughout pinned `Mathlib` for `fenchel`, `FenchelConjugate`,
`convexConjugate`, `convex_conjugate`, `convex conjugate`, `biconjugate`, `subgradient`,
`subdifferential`, and `infimal convolution` found no relevant API. This is a source-search
finding at this pin, not a claim about all versions of Mathlib. In particular, an unrelated
algebraic, complex, or Hölder conjugate must not be counted as Fenchel conjugacy. All 32
nonempty reference names in the CSV were also checked by Lean `#check` with `import Mathlib`.

Specific comparison limits retained in the CSV:

* The epigraph theorems `convexOn_iff_convex_epigraph` and
  `lowerSemicontinuous_iff_isClosed_epigraph` use the function's codomain for epigraph heights.
  The lecture uses real heights for an extended-valued function; two bridges are drafted below.
* `iInter_halfSpaces_eq` uses half-spaces expressed through an existential point of the set.
  Its individual sets need not equal support-supremum half-spaces when the supremum is
  unattained. The resulting intersections agree for closed convex sets; the exact support
  formulation is drafted and conservatively classified as partly Mathlib.
* The scalar derivative results cited for Lemma 4.8 and Proposition 4.10 are one-dimensional
  ingredients, not general Banach-space subgradient results.
* The gauge and analytic Hahn–Banach APIs accept the relevant subadditivity and homogeneity
  hypotheses. No new bundled sublinear-function definition is needed for this plan.

## Proposed definitions and representation choices

Only four new definitions are proposed: `IsProper`, `subdifferential`, `conjugate`, and the
later `infConvolution`. **Their meanings require the owner's review before implementation.**
This document does not grant that approval. The namespace `ConvexDualityPlan` isolates scratch
names; eventual definitions belong in `AnalysisBase/Spec/Convex`, with corresponding notes,
and results in the `Convex` or `FunctionalAnalysis` chapter. The local-domination continuity,
quantitative separation, and support-half-space proposals belong in `FunctionalAnalysis`;
the other new proposals belong in `Convex`. The companion CSV places the existing lecture
entries in the same two chapters from `book/structure.toml`.

`IsProper f` means that `f` never equals `⊥` and is finite at some point. The first clause
restores the lecture's codomain restriction when using `EReal`. `subdifferential f x` explicitly
requires `f x` to be finite and uses continuous real linear functionals. `conjugate f` is the
`EReal` supremum over the whole domain, so points where `f = ⊤` contribute `⊥`. Its definition
is total, but theorems state properness where needed. `infConvolution` is also total and may
have value `⊥`; no blanket properness claim is made for it.

The pin has no instance `SMul ℝ EReal`, as confirmed by an elaboration probe. Therefore
`ConvexOn ℝ Set.univ f` with `f : E → EReal` is not a usable signature. Instead, use existing
Mathlib `ConvexOn` on `{x | f x < ⊤}` with the real representative `(f x).toReal`. Together with
`IsProper`, this exactly expresses the finite-domain convexity in lecture Definition 1.1.
`ConvexOn` includes convexity of that domain. The first proposed theorem relates it to the
real-height epigraph. No new convexity predicate, scalar instance, domain wrapper, Gamma-zero
structure, dual type, adjoint definition, or biconjugate definition is introduced.

`StrongDual ℝ E` is Mathlib's continuous dual; the transpose applied to `q` is `q.comp A`.
Biconjugation on the original space is
`conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x)`.
This uses the actual bidual map and requires no reflexivity. `WeakDual` supplies the topology
for the weak-star lower-semicontinuity statement. Lower semicontinuity is topological, not
merely sequential. The indicator of a set is expressed with the existing `Set.indicator`
on its complement, with value `⊤`; support functions are written as `EReal` suprema.

Finiteness is always stated before a real representative is used analytically: `toReal` is
zero at both infinities. The local Lipschitz conclusions include a finite neighborhood, and
the differentiable-case theorem requires interior-domain membership and `HasFDerivAt`.
The FR qualification requires `f x₀ < ⊤`, `g (A x₀) < ⊤`, and ambient `ContinuousAt g (A x₀)`.
Relative continuity alone is insufficient. The sum rule has no lower-bound assumption on
the original primal problem: a supporting functional supplies a finite tilted minimum.

Behaviour checks to accompany definition review (mathematical examples, not proofs delivered
here): the constant zero function is proper and has conjugate zero at the zero functional
and `⊤` elsewhere; a singleton's convex indicator is proper with a linear conjugate; the
subdifferential is empty outside the finite domain; on ℝ, `f(x) = -x²` is proper with conjugate
identically `⊤`; infimal convolution of `-x²` with zero is identically `⊥`. These distinguish
properness of the input from properness of its conjugate or convolution.

Normed real spaces suffice for separation, affine representation, Fenchel–Moreau, and the
local-upper-bound support theorem. Completeness is required for the Baire interior theorem.
The public FR, sum-rule, and distance signatures retain the lecture's Banach setting; the
perturbation lemmas expose the weaker normed setting actually used. All choices follow
`plan.md` section 14 and have an identified paper or lecture use.

## Paper dependencies and remaining application work

| Source and lines | Exact need and limitation |
|---|---|
| Gomes–Ricciardi, 1132–1160 | The extended-valued indicator and functionals `f = F`, `g = G`, `A = D`; the perturbation uses `Dv − p`. |
| Gomes–Ricciardi, 1174–1188 | Convexity/l.s.c. and the explicit CQ witness `v(t,x) = u_T(x)`; invokes continuity-qualified Fenchel–Rockafellar. |
| Gomes–Ricciardi, 1190–1207 | Conjugate calculation and adjoint; its dual is `−F*(D* p*) − G*(−p*)`, matching this plan after `q = −p*`. |
| Gomes–Ricciardi, 1211–1264 | Concrete conjugates, measure representations, boundary constraints, and the continuity equation remain paper-specific work. |
| Gomes–Ricciardi, 1824 and 2111–2120 | Fenchel–Young and the equality case in later existence arguments. |
| Ferreira–Gomes–Üçer, 1619–1632 | Weak-growth regularization `Hε(p) = inf_q (H(p−q) + K(q)/ε)`; coercive attainment and strict-convex uniqueness are additional Euclidean obligations. |
| Ferreira–Gomes–Üçer, 1646–1659 | Continuity of the unique minimizer, beyond abstract duality. |
| Ferreira–Gomes–Üçer, 1663–1666 | Minimizer optimality, subgradient sum/scaling rules, and propagation to the infimal convolution. |
| Ferreira–Gomes–Üçer, 1668–1678 | Inverse subgradient relation and differentiability of the conjugate kernel give the minimizer formula. |
| Ferreira–Gomes–Üçer, 1688–1692 | Reuse the project's continuous-subgradient-field differentiability theorem. |

Before applying FR to Gomes–Ricciardi, prove the chosen concrete function spaces are Banach,
`D` is bounded linear, the two functionals are proper and have the stated convexity/l.s.c.,
the witness really gives ambient continuity, and the primal value is above `−∞`. The abstract
theorem cannot replace these checks. The paper writes the perturbation's codomain as ℝ at
line 1160 despite the indicator term; the formal interface must allow `⊤`.

For the stationary paper, fix the spatial parameter and use explicit Euclidean momentum
spaces. The shared theory supplies support, conjugacy, and optimality. Coercivity, strict
convexity, norm-power estimates, scaling, uniqueness/continuity of minimizers, and measurable
parameter dependence still need separate application results. No PDE theorem is claimed here.

Prior-code candidates were located in the read-only clone
`<sibling folders>/stationary MFG`, HEAD
`9cdc7dad5e84da878959fc382b2a0c852a93b874`, under
`StationaryMFG/Theorems/InfimalConvolution/`:

* `Kernel.lean`: `HasSubgradientAt` (225), `Khat` (866), `Khat_bddAbove` (874),
  `Khat_convex` (974), `Khat_lsc` (1021), `Khat_isMaxOn_exists` (1131), `DKhat_unique` (1242),
  `DKhat_continuous` (1413), and `Khat_hasFDerivAt` (1707).
* `Properties.lean`: `Khat_inversion_of_subdiff` (80), `qEpsilon_subdiff_inclusion_K` (309),
  `qEpsilon_eq_DKhat` (510), and `qEpsilon_subdiff_inclusion_Hepsilon` (538).
* `InfConv.lean`: `qStar_exists` (624), `qStar_continuous_of_unique` (1055).

These are file-local names/locations for port investigation, not compiled coverage declarations
in this project. They use paper-specific weak-growth assumptions and real-valued suprema
with boundedness proofs. Extract dependency closures and refactor against the shared API;
do not replace extended-real suprema by real suprema without the bounds. `Envelope.lean`
has already supplied the current project differentiability bridge. The external clone was
not built in this task.

## Deliverable order: small usable groups

Definitions and their examples are reviewed first; they are not counted as proved theorems.
Every theorem group below contains two to six results. Exact statement names and readable
versions follow. The code listing contains all 42 proposals, including thin adaptations.

| Group | Results | Dependencies and first useful output |
|---|---:|---|
| R0: reuse existing foundations | 6 | Analytic HB, norm-preserving extension, norming functionals, gauge, open separation, Baire. Record Mathlib-backed notes; no duplicate proofs. |
| G1: exact interfaces | 5 | Two epigraph bridges, local-domination continuity, quantitative separation, support half-spaces. Uses R0 and existing closed-point separation. |
| G2: basic support and equality | 5 | Zero-subgradient optimality, monotonicity, conjugate not-bottom, Fenchel–Young, Fenchel equality. Useful before any existence theorem; no convexity required. |
| G3: interior support | 6 | Upper bound → Lipschitz, interior Lipschitz, directional derivative, upper-bound support, interior support, differentiable-case singleton. Uses R0 and definitions. |
| G4: conjugate structure | 4 | Convexity, norm/weak-star l.s.c., order reversal, affine-minorant criterion. Uses the basic `EReal` supremum API. |
| G5: biconjugation | 6 | Affine minorant existence and representation, proper conjugate, Fenchel–Moreau, greatest minorant, inverse subgradient. Uses G1, G2, G4; delivers stationary inversion infrastructure. |
| G6: strong duality | 5 | Weak duality, CQ equivalence, perturbation properness/convexity/support, perturbation conjugate, FR with finite attainment. Uses G2–G4; does not need FM or the sum rule. Abstract blocker for Gomes–Ricciardi. |
| G7: optimality and sum rule | 5 | Zero gap, optimality certificate, dual partner, all optimum pairs, sum/composition. Uses G6 and Fenchel equality; sum rule follows duality to avoid circularity. |
| G8: distance | 4 | Indicator conjugate, norm conjugate, translation/linear perturbation, attained distance formula. Uses G6; no nearest-point hypothesis. |
| G9: infimal-convolution follow-up | 2 | Attained conjugacy of a sum and support at an attained convolution minimizer. Uses G7 for application calculus; the second identity itself follows directly from the definition. |

After G9, use separate groups of two to four concrete Euclidean results for stationary
minimizer attainment/uniqueness, scaling and kernel inversion, and continuity/differentiability.
These are an application roadmap, not additional exact targets claimed compiled here.

The inventory also contains epsilon-subgradients (Definition 7.4 and Proposition 7.5) and
all of Proposition 8.1's norm-subgradient/norm-power examples. They are classified but deferred
from this first main chain; only the norm-conjugate clause needed for distance is drafted.
Their later statements must be compiled and reviewed before being delegated. No full lecture
coverage is claimed. Corollary 6.4 is included because its affine-minorant hypothesis prevents
a common improper-biconjugate error.

## Readable statements corresponding to the exact drafts

In the following tables, `dom f = {x : f(x) < +∞}`, proper means no `−∞` and a nonempty finite
domain, and `Γ₀` means proper, convex, norm-l.s.c. Write `Jx` for the canonical bidual element,
`P = inf_x [f(x)+g(Ax)]`, `D(q) = −f*(−A*q)−g*(q)`, and
`CQ` for a finite `x₀ ∈ dom f` with `g` finite and ambient-continuous at `Ax₀`.
All spaces are real normed spaces unless the row says Banach. Hypotheses in the exact listing
are authoritative; the following table states their mathematical meaning.

| G1 draft | Mathematical statement |
|---|---|
| `convexOn_iff_convex_real_epigraph` | For proper `f`, finite-domain convexity is equivalent to convexity of `{(x,t) ∈ E×ℝ : f(x) ≤ t}`. |
| `lowerSemicontinuous_iff_closed_real_epigraph` | For proper `f`, norm-l.s.c. is equivalent to closedness of that real-height epigraph. |
| `continuous_of_dominated_local_upper_bound` | If a linear `G ≤ p` and `p ≤ K` on a positive-radius ball about zero, with `K ≥ 0`, then `G` is continuous. Sublinearity of `p` is unnecessary for this step. |
| `quantitative_strict_separation` | If nonempty closed convex `C` misses `B(x,r)`, `r>0`, some nonzero continuous `p` satisfies `sup_C p + r‖p‖ ≤ p(x)`. |
| `closed_convex_eq_support_halfspaces` | Nonempty closed convex `C` is the intersection, over all continuous `p`, of `{x : p(x) ≤ sup_C p}` with extended suprema. |

| G2 draft | Mathematical statement |
|---|---|
| `zero_mem_subdifferential_iff` | At a finite point of proper `f`, `0 ∈ ∂f(x)` iff `x` is a global minimizer. |
| `subdifferential_monotone` | If `p ∈ ∂f(x)` and `q ∈ ∂f(y)`, then `(p−q)(x−y) ≥ 0`; convexity is not needed. |
| `conjugate_ne_bot` | The conjugate of a proper function never takes `−∞`. |
| `fenchel_young` | For proper `f`, all `x,p` satisfy `p(x) ≤ f(x)+f*(p)`. |
| `fenchel_equality` | For proper `f`, all `x,p` satisfy `p ∈ ∂f(x)` iff `f(x)+f*(p)=p(x)`; the finite-domain guard is built into `∂`. |

| G3 draft | Mathematical statement |
|---|---|
| `local_lipschitz_of_upper_bound` | A proper convex `f ≤ M` on `B(x,r)`, `r>0`, is finite there and its real representative is Lipschitz on `B(x,r/4)`. |
| `interior_locally_lipschitz` | On a Banach space, `f ∈ Γ₀` has a finite Lipschitz neighborhood at each point of `int dom f`. |
| `directional_derivative_exists` | For proper convex `f` finite and `L`-Lipschitz near `x`, all right directional derivatives exist; they form a continuous sublinear `p`, satisfy `abs(p(v)) ≤ L‖v‖`, and `p(y−x) ≤ f(y)−f(x)` for finite `y`. |
| `subdifferential_nonempty_of_upper_bound` | Proper convex `f` bounded above on a neighborhood of `x` has a continuous subgradient at `x`; neither completeness nor l.s.c. is required. |
| `subdifferential_nonempty_interior` | On a Banach space, `f ∈ Γ₀` has a subgradient at every point of `int dom f`. |
| `subdifferential_eq_singleton_of_hasFDerivAt` | At an interior-domain point where the real representative of proper convex `f` has Fréchet derivative `p`, `∂f(x) = {p}`. |

| G4 draft | Mathematical statement |
|---|---|
| `conjugate_convex` | The conjugate of proper `f` is convex on its finite domain, which may be empty. |
| `conjugate_lowerSemicontinuous` | The conjugate is norm-l.s.c. and weak-star-l.s.c. on the continuous dual. |
| `conjugate_antitone` | If proper `f ≤ g`, then `g* ≤ f*`. |
| `affine_minorant_iff_conjugate_le` | For proper `f`, continuous `p`, and real `c`, `p(x)−c ≤ f(x)` for all `x` iff `f*(p) ≤ c`. |

| G5 draft | Mathematical statement |
|---|---|
| `exists_affine_minorant` | Every `f ∈ Γ₀` on a normed space has a continuous real affine minorant. |
| `affine_minorant_representation` | Such `f(x)` is the extended supremum of the values of all its continuous affine minorants. Includes points outside `dom f` and vertical-separator cases. |
| `conjugate_proper` | For `f ∈ Γ₀`, `f*` is proper. |
| `fenchel_moreau` | For `f ∈ Γ₀`, `f**(Jx)=f(x)` for every `x`, without completeness or reflexivity. |
| `biconjugate_greatest_minorant` | If proper `f` has a continuous affine minorant, its restricted biconjugate is in `Γ₀`, lies below `f`, and dominates every `Γ₀` minorant of `f`. |
| `inverse_subgradient` | For `f ∈ Γ₀`, `p ∈ ∂f(x)` iff `Jx ∈ ∂f*(p)`. |

| G6 draft | Mathematical statement |
|---|---|
| `weak_duality` | For proper `f,g` and bounded linear `A`, every dual objective is below every primal objective and `sup_q D(q) ≤ P`. Convexity and feasibility are not needed with these extended-value conventions. |
| `continuity_qualification_iff` | For `g ∈ Γ₀` on a Banach space and proper `f`, CQ is equivalent to `A(dom f) ∩ int(dom g)` being nonempty. |
| `perturbation_proper_convex_supported` | For proper convex `f,g`, CQ, and `P>−∞`, `V(z)=inf_x[f(x)+g(Ax+z)]` is proper and convex and has a continuous subgradient at zero. No global l.s.c. of `V` is assumed. |
| `perturbation_conjugate` | For proper `f,g`, `V*(q)=f*(−A*q)+g*(q)`. No convexity or attainment of the infima is assumed; `V` itself can initially take `−∞`. |
| `fenchel_rockafellar` | On Banach spaces, for `f,g ∈ Γ₀`, CQ and `P>−∞` imply a real `P`, equality with the dual supremum, and a dual maximizer with both conjugates finite. No primal attainment assertion. |

| G7 draft | Mathematical statement |
|---|---|
| `zero_gap_iff_subgradients` | For a primal/dual feasible pair, its zero Fenchel gap is equivalent to `−A*q ∈ ∂f(x)` and `q ∈ ∂g(Ax)`. |
| `subgradients_certify_optima` | Those two subgradient conditions imply primal and dual optimality and equality of the optimal values, without CQ. |
| `primal_minimizer_has_dual_partner` | Under the FR regularity hypotheses and CQ, every finite primal minimizer has a dual partner satisfying both subgradient conditions. Its minimum itself supplies the finite lower bound. |
| `optima_satisfy_subgradients_of_strong_duality` | Whenever primal/dual values agree, every finite primal minimizer paired with any dual maximizer satisfies the subgradient conditions. FR supplies this value equality under CQ. |
| `sum_comp_subdifferential` | Under the FR regularity hypotheses and CQ, at every finite feasible `x`, `∂(f+g∘A)(x) = {u+A*q : u∈∂f(x), q∈∂g(Ax)}`. |

| G8–G9 draft | Mathematical statement |
|---|---|
| `conjugate_indicator` | For nonempty `C`, the convex indicator's conjugate is the support function `sup_C p`; convexity/closedness are unnecessary for this calculation. |
| `conjugate_norm` | The conjugate of the norm is zero on the closed dual unit ball and `+∞` outside it. |
| `conjugate_translate_add_linear` | If proper `K(x)=f(x−a)+b(x)+c`, then `K*(p)=f*(p−b)+(p−b)(a)−c`. |
| `distance_dual_max` | For nonempty closed convex `C` in a Banach space, `dist(x,C)=max_{‖p‖≤1}[p(x)−sup_C p]`, including dual attainment without any nearest-point assumption. |
| `conjugate_sum_attained` | For `f,g ∈ Γ₀` on a Banach space, finite ambient CQ, and `(f+g)*(p)<+∞`, `(f+g)*(p)=min_q[f*(p−q)+g*(q)]=(f* □ g*)(p)`. |
| `infConvolution_subgradient_at_minimizer` | For proper `f,g`, if a finite decomposition at `y` attains `(f □ g)(x)`, then `p∈∂(f □ g)(x)` iff `p∈∂f(y)` and `p∈∂g(x−y)`. No convexity is needed. |

## Source precision and open observations for the owner

The main chain's mathematical statements appear sound on this review, with the following
points to preserve or clarify. These are informal observations, not refutation records.

1. **A finiteness omission in the later sum-conjugacy exercise** (lecture 1695–1718).
   It asks only that `g` be continuous at `x₀ ∈ dom f`. Earlier, 1136–1139 explicitly
   interprets continuity in the extended-valued topology and separately requires a finite
   value. Under that convention, take `f = δ{0}`, `g = δ{1}` on ℝ and `x₀=0`. Both functions
   are proper convex l.s.c.; `g` is locally constant `+∞` near zero and therefore continuous
   there. Yet `f+g ≡ +∞`, so it is outside the lecture's proper-only conjugation domain.
   If conjugation is defined for all `EReal` functions, `(f+g)* ≡ −∞`, whereas the right-hand
   objective is `q`, whose infimum is `−∞` and is not attained. Add `g(x₀)<+∞`, or say
   “finite and continuous” as in Theorem 9.2. The compiled follow-up includes this condition.
2. **Sequential versus topological l.s.c.** Definition 1.1 (120–121) uses sequences, which
   is correct in the norm topology. Proposition 5.2 (711–733) claims weak-star l.s.c.; that
   must use closed sublevel sets in general. Its proof already gives this stronger,
   topological statement. Do not transfer only a sequential predicate to `WeakDual`.
3. **Differentiability of an extended-valued function** (653–662) means differentiability
   of its real representative on a finite open neighborhood. The compiled signature
   makes the interior-domain condition explicit and uses `HasFDerivAt`.
4. **Radius and supremum conventions:** the quantitative separation/local-Lipschitz proofs
   use `r>0`; this is explicit in the drafts. Suprema over unbounded sets are `EReal`
   suprema, avoiding the default real `sSup` value outside bounded cases.
5. **Existing safeguards are essential:** never-bottom properness (109–128), canonical
   bidual restriction without reflexivity (808–826), exclusion of bottom for the
   perturbation before applying subgradient existence (1153–1202), and ambient rather
   than relative CQ (1136–1144). The drafts retain all of these.

No source text encountered asked for actions outside this delegated task.

## Compilation record and reproducible exact statements

All **42 theorems and four definitions in the single Lean block below** were compiled together
with `import Mathlib`, `autoImplicit false`, and the pinned toolchain. The only diagnostics
were the expected 42 warnings that declarations use `sorry`. This verifies elaboration and
availability of the types/API; it proves none of the proposed theorems and is not a fidelity
approval. A separate agent reviewed the main mathematical signatures; this was an informal
review, not an `mfg.py audit` or an independent cross-family audit.

Scratch directory: `/private/tmp/convex-plan.JJy9uR`.

```text
lake env lean /private/tmp/convex-plan.JJy9uR/Statements.lean
# exit 0; 42 expected sorry warnings
lake env lean /private/tmp/convex-plan.JJy9uR/ReferenceChecks.lean
# exit 0; all 32 distinct CSV declaration names resolve
```

SHA-256 of `Statements.lean`:
`583d1e33307c4f133ea1a07cd70337081b9b80e1e514e6684ad5b70ddf6ad6d4`.
The exact code is embedded here so the result does not depend on temporary files surviving.
To reproduce, copy only the following Lean block to a fresh file outside the repository and
run `lake env lean /absolute/temporary/path/Statements.lean` from this clone. The code has no
project imports and no file-level universe-variable block. No production Lean, challenge,
Mathlib store, toolchain, registry record, generated ledger, or approval record was changed.

```lean
import Mathlib

set_option autoImplicit false
open scoped NNReal

namespace ConvexDualityPlan

/-- An extended-real function never takes bottom and is finite somewhere. -/
def IsProper {E : Type*} (f : E → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤

/-- Continuous supporting functionals at a finite point. -/
def subdifferential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  {p | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y}

/-- Fenchel conjugate for the continuous real dual. -/
noncomputable def conjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (p : StrongDual ℝ E) : EReal :=
  ⨆ x, (p x : EReal) - f x

-- A. Extended-value bridges and local regularity.
theorem convexOn_iff_convex_real_epigraph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal) ↔
      Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} := by sorry

theorem lowerSemicontinuous_iff_closed_real_epigraph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    LowerSemicontinuous f ↔ IsClosed {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} := by sorry

theorem local_lipschitz_of_upper_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (r M : ℝ) (hr : 0 < r)
    (hb : ∀ y ∈ Metric.ball x r, f y ≤ (M : EReal)) :
    (∀ y ∈ Metric.ball x r, f y ≠ ⊤) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x (r / 4)) := by
  sorry

theorem interior_locally_lipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) (hx : x ∈ interior {y | f y < ⊤}) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ {y | f y < ⊤} ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x r) := by
  sorry

theorem directional_derivative_exists {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (r : ℝ) (hr : 0 < r) (hfin : Metric.ball x r ⊆ {y | f y < ⊤})
    (L : ℝ≥0) (hL : LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x r)) :
    ∃ p : E → ℝ, Continuous p ∧
      (∀ v w, p (v + w) ≤ p v + p w) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ v, p (t • v) = t * p v) ∧
      (∀ v, |p v| ≤ (L : ℝ) * ‖v‖) ∧
      (∀ v, Filter.Tendsto
        (fun t : ℝ => ((f (x + t • v)).toReal - (f x).toReal) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (p v))) ∧
      (∀ y, f y < ⊤ → p (y - x) ≤ (f y).toReal - (f x).toReal) := by sorry

theorem subdifferential_nonempty_of_upper_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (r M : ℝ) (hr : 0 < r)
    (hb : ∀ y ∈ Metric.ball x r, f y ≤ (M : EReal)) :
    (subdifferential f x).Nonempty := by sorry

theorem subdifferential_nonempty_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) (hx : x ∈ interior {y | f y < ⊤}) :
    (subdifferential f x).Nonempty := by sorry

theorem zero_mem_subdifferential_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal)
    (hf : IsProper f) (x : E) (hx : f x < ⊤) :
    (0 : StrongDual ℝ E) ∈ subdifferential f x ↔ ∀ y, f x ≤ f y := by sorry

theorem subdifferential_monotone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal)
    (x y : E) (p q : StrongDual ℝ E)
    (hp : p ∈ subdifferential f x) (hq : q ∈ subdifferential f y) :
    0 ≤ (p - q) (x - y) := by sorry

theorem subdifferential_eq_singleton_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (hx : x ∈ interior {y | f y < ⊤}) (p : StrongDual ℝ E)
    (hd : HasFDerivAt (fun y => (f y).toReal) p x) :
    subdifferential f x = {p} := by sorry

-- B. Conjugacy and biconjugation.
theorem conjugate_ne_bot {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (p : StrongDual ℝ E) : conjugate f p ≠ ⊥ := by sorry

theorem conjugate_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    ConvexOn ℝ {p | conjugate f p < ⊤} (fun p => (conjugate f p).toReal) := by sorry

theorem conjugate_lowerSemicontinuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    LowerSemicontinuous (conjugate f) ∧
      LowerSemicontinuous (fun p : WeakDual ℝ E => conjugate f p.toStrongDual) := by sorry

theorem fenchel_young {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (x : E) (p : StrongDual ℝ E) :
    (p x : EReal) ≤ f x + conjugate f p := by sorry

theorem conjugate_antitone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E → EReal)
    (hf : IsProper f) (hg : IsProper g) (hfg : ∀ x, f x ≤ g x) (p : StrongDual ℝ E) :
    conjugate g p ≤ conjugate f p := by sorry

theorem affine_minorant_iff_conjugate_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (p : StrongDual ℝ E) (c : ℝ) :
    (∀ x, ((p x - c : ℝ) : EReal) ≤ f x) ↔ conjugate f p ≤ (c : EReal) := by sorry

theorem exists_affine_minorant {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) :
    ∃ p : StrongDual ℝ E, ∃ c : ℝ, ∀ x, ((p x - c : ℝ) : EReal) ≤ f x := by sorry

theorem affine_minorant_representation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) :
    f x = ⨆ (p : StrongDual ℝ E) (c : ℝ)
      (_ : ∀ y, ((p y - c : ℝ) : EReal) ≤ f y), ((p x - c : ℝ) : EReal) := by sorry

theorem conjugate_proper {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) : IsProper (conjugate f) := by sorry

theorem fenchel_moreau {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) :
    conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x) = f x := by sorry

theorem biconjugate_greatest_minorant {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (ha : ∃ p : StrongDual ℝ E, ∃ c : ℝ, ∀ x, ((p x - c : ℝ) : EReal) ≤ f x) :
    let b := fun x => conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x)
    IsProper b ∧ ConvexOn ℝ {x | b x < ⊤} (fun x => (b x).toReal) ∧
      LowerSemicontinuous b ∧ (∀ x, b x ≤ f x) ∧
      ∀ k : E → EReal, IsProper k →
        ConvexOn ℝ {x | k x < ⊤} (fun x => (k x).toReal) → LowerSemicontinuous k →
        (∀ x, k x ≤ f x) → ∀ x, k x ≤ b x := by sorry

theorem fenchel_equality {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (x : E) (p : StrongDual ℝ E) :
    p ∈ subdifferential f x ↔ f x + conjugate f p = (p x : EReal) := by sorry

theorem inverse_subgradient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) (p : StrongDual ℝ E) :
    p ∈ subdifferential f x ↔
      NormedSpace.inclusionInDoubleDual ℝ E x ∈ subdifferential (conjugate f) p := by sorry

-- C. Perturbation and Fenchel--Rockafellar.
theorem weak_duality {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) :
    (∀ x : E, ∀ q : StrongDual ℝ F,
      -conjugate f (-(q.comp A)) - conjugate g q ≤ f x + g (A x)) ∧
    (⨆ q : StrongDual ℝ F, -conjugate f (-(q.comp A)) - conjugate g q) ≤
      ⨅ x : E, f x + g (A x) := by sorry

theorem continuity_qualification_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hgconv : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hgl : LowerSemicontinuous g) (A : E →L[ℝ] F) :
    (∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x)) ↔
      ∃ x, f x < ⊤ ∧ A x ∈ interior {y | g y < ⊤} := by sorry

theorem perturbation_proper_convex_supported {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (hP : (⊥ : EReal) < ⨅ x, f x + g (A x)) :
    let V := fun z : F => ⨅ x : E, f x + g (A x + z)
    IsProper V ∧ ConvexOn ℝ {z | V z < ⊤} (fun z => (V z).toReal) ∧
      (subdifferential V 0).Nonempty := by sorry

theorem perturbation_conjugate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (q : StrongDual ℝ F) :
    conjugate (fun z : F => ⨅ x : E, f x + g (A x + z)) q =
      conjugate f (-(q.comp A)) + conjugate g q := by sorry

theorem fenchel_rockafellar {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (hP : (⊥ : EReal) < ⨅ x, f x + g (A x)) :
    ∃ (r : ℝ) (q : StrongDual ℝ F),
      (⨅ x, f x + g (A x)) = (r : EReal) ∧
      conjugate f (-(q.comp A)) < ⊤ ∧ conjugate g q < ⊤ ∧
      -conjugate f (-(q.comp A)) - conjugate g q = (r : EReal) ∧
      (∀ q' : StrongDual ℝ F,
        -conjugate f (-(q'.comp A)) - conjugate g q' ≤ (r : EReal)) ∧
      (⨆ q' : StrongDual ℝ F,
        -conjugate f (-(q'.comp A)) - conjugate g q') = (r : EReal) := by sorry

theorem zero_gap_iff_subgradients {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
    (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
    (hfp : conjugate f (-(q.comp A)) < ⊤) (hgp : conjugate g q < ⊤) :
    (f x + g (A x) + conjugate f (-(q.comp A)) + conjugate g q = 0) ↔
      (-(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x)) := by sorry

theorem subgradients_certify_optima {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
    (hfx : -(q.comp A) ∈ subdifferential f x) (hgx : q ∈ subdifferential g (A x)) :
    (∀ z, f x + g (A x) ≤ f z + g (A z)) ∧
      (∀ q', -conjugate f (-(q'.comp A)) - conjugate g q' ≤
        -conjugate f (-(q.comp A)) - conjugate g q) ∧
      (⨅ z, f z + g (A z)) =
        (⨆ q', -conjugate f (-(q'.comp A)) - conjugate g q') := by sorry

theorem primal_minimizer_has_dual_partner {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (x : E) (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
    (hmin : ∀ z, f x + g (A x) ≤ f z + g (A z)) :
    ∃ q : StrongDual ℝ F,
      -(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x) := by sorry

theorem optima_satisfy_subgradients_of_strong_duality {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
    (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
    (hmin : ∀ z, f x + g (A x) ≤ f z + g (A z))
    (hmax : ∀ q', -conjugate f (-(q'.comp A)) - conjugate g q' ≤
      -conjugate f (-(q.comp A)) - conjugate g q)
    (hstrong : (⨅ z, f z + g (A z)) =
      ⨆ q', -conjugate f (-(q'.comp A)) - conjugate g q') :
    -(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x) := by sorry

theorem sum_comp_subdifferential {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (x : E) (hfx : f x < ⊤) (hgx : g (A x) < ⊤) :
    subdifferential (fun z => f z + g (A z)) x =
      {p | ∃ u ∈ subdifferential f x, ∃ q ∈ subdifferential g (A x), p = u + q.comp A} := by
  sorry

-- D. Distance: conjugate calculations and attainment.
theorem conjugate_indicator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (hC : C.Nonempty)
    (p : StrongDual ℝ E) :
    conjugate ((Cᶜ).indicator (fun _ => (⊤ : EReal))) p =
      ⨆ x ∈ C, (p x : EReal) := by classical sorry

theorem conjugate_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : StrongDual ℝ E) :
    conjugate (fun x : E => (‖x‖ : EReal)) p =
      if ‖p‖ ≤ 1 then (0 : EReal) else ⊤ := by sorry

theorem conjugate_translate_add_linear {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (a : E) (b p : StrongDual ℝ E) (c : ℝ) :
    conjugate (fun x => f (x - a) + (b x : EReal) + (c : EReal)) p =
      conjugate f (p - b) + ((p - b) a : EReal) - (c : EReal) := by sorry

theorem distance_dual_max {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) (x : E) :
    ∃ p : StrongDual ℝ E, ‖p‖ ≤ 1 ∧
      (Metric.infDist x C : EReal) = (p x : EReal) - (⨆ z ∈ C, (p z : EReal)) ∧
      ∀ q : StrongDual ℝ E, ‖q‖ ≤ 1 →
        (q x : EReal) - (⨆ z ∈ C, (q z : EReal)) ≤ (Metric.infDist x C : EReal) := by sorry

-- E. Paper-facing infimal convolution, a follow-up to the main chain.
/-- Infimal convolution; its values may include bottom without additional assumptions. -/
noncomputable def infConvolution {E : Type*} [AddCommGroup E]
    (f g : E → EReal) (x : E) : EReal := ⨅ y, f y + g (x - y)

theorem conjugate_sum_attained {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f g : E → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {x | g x < ⊤} (fun x => (g x).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (hCQ : ∃ x, f x < ⊤ ∧ g x < ⊤ ∧ ContinuousAt g x)
    (p : StrongDual ℝ E) (hp : conjugate (fun x => f x + g x) p < ⊤) :
    ∃ q : StrongDual ℝ E,
      conjugate (fun x => f x + g x) p = conjugate f (p - q) + conjugate g q ∧
      conjugate (fun x => f x + g x) p = infConvolution (conjugate f) (conjugate g) p := by
  sorry

theorem infConvolution_subgradient_at_minimizer {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E → EReal)
    (hf : IsProper f) (hg : IsProper g) (x y : E) (p : StrongDual ℝ E)
    (hfy : f y < ⊤) (hgxy : g (x - y) < ⊤)
    (hmin : infConvolution f g x = f y + g (x - y)) :
    p ∈ subdifferential (infConvolution f g) x ↔
      p ∈ subdifferential f y ∧ p ∈ subdifferential g (x - y) := by sorry

-- F. Thin missing separation/continuity interfaces.
theorem continuous_of_dominated_local_upper_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → ℝ) (G : E →ₗ[ℝ] ℝ) (hG : ∀ x, G x ≤ p x)
    (r K : ℝ) (hr : 0 < r) (hK : 0 ≤ K)
    (hb : ∀ x ∈ Metric.ball (0 : E) r, p x ≤ K) :
    Continuous G := by sorry

theorem quantitative_strict_separation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C)
    (x : E) (r : ℝ) (hr : 0 < r) (hdis : Disjoint (Metric.ball x r) C) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧
      (⨆ y ∈ C, (p y : EReal)) + ((r * ‖p‖ : ℝ) : EReal) ≤ (p x : EReal) := by sorry

theorem closed_convex_eq_support_halfspaces {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) :
    C = ⋂ p : StrongDual ℝ E, {x | (p x : EReal) ≤ ⨆ y ∈ C, (p y : EReal)} := by sorry

end ConvexDualityPlan
```
