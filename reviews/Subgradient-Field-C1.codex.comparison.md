# Fidelity comparison: Subgradient-Field-C1

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises, recorded before reading Lean or the challenge

Ferreira–Gomes–Üçer, literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, Section 5, Lemma lem:inf-conv-props, proof (ii)–(iii), eq:inf-conv.diff-relation1 and eq:DpH-epsilon-formula: for almost every fixed spatial x and each m>0, ε>0, the momentum variable p runs over all R^d. The continuous vector field b(p)=D_pH(x,p−q^ε(x,p,m),m) belongs to ∂_pH^ε(x,p,m) for every p. Continuity makes H^ε differentiable with derivative b; continuity of b makes it C¹ in p. The paper's surrounding growth, convexity, uniqueness and Carathéodory hypotheses establish the subgradient field and its continuity. The reusable implication uses only f(y)≥f(x)+⟨b(x),y−x⟩ for all x,y and continuity of b. It does not assert higher smoothness or uniformity in ε. The same implication in a real inner product space needs an independent proof for any generalization beyond R^d.

The source reconstruction above was written before opening the full note, production target, or challenge. Citation metadata alone was used to locate sources. No other system’s comparison or audit fixture was read.

## Reviewed target

Note: `vault/AnalysisBase/Convex/Subgradient-Field-C1.md`. Production: `AnalysisBase.Convex.contDiff_of_continuous_subgradient` in `lean/AnalysisBase/Convex/Subgradient.lean`. Challenge: `Challenges.AnalysisBase.Convex.Subgradient`. The cached checker explicitly lists this declaration as passed; its production and challenge exported signatures are identical.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| E : Type u | ruled | plan.md section 14, functional analysis and the target-space rule: general inner-product setting justified by the norm proof below; identified use is the stationary-paper envelope step. |
| universe u | typing | No dimension restriction. |
| [NormedAddCommGroup E] | ruled | plan.md section 14: same normed inner-product generalization, verified below. |
| [InnerProductSpace ℝ E] | ruled | plan.md section 14: Cauchy–Schwarz suffices, with no completeness, finite dimension, or Riesz surjectivity. |
| f : E → ℝ | source | Real-valued function in the reusable implication of the source proof. |
| g : E → E | source | Specified vector field of supporting slopes. |
| hg : Continuous g | source | Norm continuity of the field used in Lemma lem:inf-conv-props (iii). |
| hsub : ∀ x y, f x + inner ℝ (g x) (y−x) ≤ f y | source | The source subgradient inclusion written as its defining global inequality. |
| x bound inside hsub | source | Every base point, not just the final differentiation point. |
| y bound inside hsub | source | Every competitor, allowing the reverse pair as well. |

The table expands every top-level input and each logical component of project predicates used by the target; variables local to those components have their full ranges written in the corresponding row. Source weights range over the closed interval, including both endpoints. Upstream typeclasses encode the stated normed or inner-product structure and are not project bundles.

Verdict: PASS

Source against note: the stationary paper's Lemma lem:inf-conv-props (iii), following eq:inf-conv.diff-relation1, uses continuity of a subgradient field to obtain the displayed momentum derivative and its continuity. The note isolates exactly that analytic implication. It is not claiming the whole regularized-Hamiltonian theorem, joint parameter regularity, or a priori estimates. The Fidelity sentence “A direct corollary” is sparse; the preceding proof-idea link and the source passage identify the corollary. The general inner-product setting is stated openly in the Statement and is authorized as reusable functional analysis by plan.md section 14, with the independent proof below. It does not silently claim that the paper itself has an infinite-dimensional momentum variable.

Note against Lean: `Continuous g` is global norm continuity and hsub is the supporting inequality for every ordered pair. The conclusion `ContDiff ℝ 1 f` is the ordinary C¹ assertion, not C∞ and not mere pointwise differentiability. In the pinned Mathlib, `contDiff_one_iff_hasFDerivAt` states exactly existence of a continuous derivative field with `HasFDerivAt` everywhere. No project definition or structure hides an extra hypothesis.

## Independent proof of the generalization and dependence

Fix x and let R(y)=f(y)−f(x)−⟨g(x),y−x⟩. Support at x gives R(y)≥0. Support at y, applied to x, gives R(y)≤⟨g(y)−g(x),y−x⟩. Cauchy–Schwarz therefore yields

0 ≤ R(y) ≤ ||g(y)−g(x)|| ||y−x||.

For each ε>0, continuity supplies a neighborhood of x with ||g(y)−g(x)||<ε. This is precisely a Fréchet little-o remainder estimate in an arbitrary real inner-product space; no compact unit sphere or complete target is used. The vector-to-functional map is continuous in operator norm, since ||⟨a−b,·⟩||≤||a−b||. Hence x↦⟨g(x),·⟩ is continuous and f is C¹. This proves both assertions independently of the production proof. For convexity, the support inequality at z=(1−t)x+ty, multiplied by the two weights and added, gives the Jensen inequality; thus omitting a separate convexity hypothesis is justified.

The derivative is specified by g(x), not freely chosen. The continuity radius in the argument may depend on x,ε,g; no uniform continuity, global Lipschitz constant, or regularization-parameter-uniform estimate is asserted. The C¹ statement packages the same specified derivative into an existence predicate, without adding a choice-dependent meaning.

## Vacuity, junk values, definitions and strength

Nonvacuity beyond a constant example: f(v)=||v||²/2 and g(v)=v on any real inner-product space satisfy hsub by ||y−x||²≥0 and have exactly the asserted derivative. They also work on an incomplete inner-product space such as finite-support sequences with the ℓ² norm. Dropping continuity would be false: f(t)=|t| and g(t)=sign(t), with g(0)=0, satisfy the support inequalities but f is not differentiable at zero. Thus the continuity premise is substantive rather than a disguised conclusion.

There are no project-defined bundles in the statement, no totalized integrals or `fderiv`, no extended-real projection, and no quotient representative. `innerSL` constructs the continuous functional from an already supplied vector; it does not use an inverse Riesz map or assume every functional has a vector representative. `HasFDerivAt` directly asserts the remainder estimate. This checks the vector-target trap without imposing completeness. No compact-support, L∞-dual or weak-L¹ subsequence claim appears. Both targets deliver the claimed regularity rather than a weaker directional result.

## Definition closure

There are no project-defined structures or predicates in this target's local statement closure. The carriers and operations are upstream Mathlib objects. The dual is the continuous real dual. There is no quotient representative, arbitrary selected functional, or hidden bundle of mathematical assumptions. The derivative functional is explicitly determined by g and the point, not selected arbitrarily.

## Mechanical evidence and scope

The current production and challenge exports were checked against the repository input hash before using them. Production and challenge signatures were compared, along with their JSON target configurations and the source declarations. `mfg.py coherence` was run without `--write`: it emitted no statement-specific warning or problem for this note, including no argument-free `Prop` in its local closure. The global run reported 986 notes and one problem: “the built book edition is out of date.” Its three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not these targets. There is also a backlog of 388 upstream declarations without notes. No argument-free-Prop warning was emitted for any of the twelve audited targets. This is therefore not a clean repository-wide coherence certification; these unrelated conditions do not add mathematical hypotheses to the target.

This is a fidelity audit, not a new kernel replay or rebuild. The current cached challenge evidence is distinguished from this written mathematical review. I wrote only the twelve requested comparison files in the repository. I did not change any audit/approval record, note, specification, challenge, proof, Git index, branch or commit. Concurrent work by other auditors was left untouched. No other auditor's comparison was consulted.

## Source copy and citation check

The source was read from `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, lines 1611–1694, including the full active proof of Lemma `lem:inf-conv-props`; commented-out alternative passages were not treated as active assertions. The canonical bibliography key is `ferreiraSolvingMeanFieldGames2025`; its entry gives the 2026 SIAM publication. The year in that established key is not a claim that the bibliography's publication year is 2025. The relevant source assumption is a field defined at every momentum p, after fixing the almost-everywhere spatial parameter and the positive m,ε; the abstract implication does not change those source quantifiers into an everywhere spatial assertion.
