# Almadeh–Bakaryan–Gomes–Üçer: inventory, proof graph and first assessment

Source-level analysis, written 19 November 2026 by an agent from the supplied `main.tex`. It is not
reviewed, and nothing here is a Lean proof. The only Lean compiled for this task is the draft statement
file `docs/drafts/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`.

- **Paper.** Ali Almadeh, Tigran Bakaryan, Diogo Gomes, Melih Üçer, *Ranking Mean-Field Planning Games*.
  Preprint; the archive holds a cover letter for a journal submission and no arXiv number.
- **Source.** `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, 1,538 lines, SHA-256
  `f4f0e3d5644523bf01a1f53d9fe09b9549c8be96e364680cc787483162b70000`. `main_arxiv.tex` (1,521 lines) is
  the earlier text: it lacks the remark after Assumption 2 and the examples, has the proof of
  `lem:limit_bv` in the body and an embedded bibliography. The statements of the results agree.
- **Numbers.** There is no PDF. Theorem numbers are computed from the counters of `main.tex`: one counter
  per section for theorems, lemmas, corollaries, propositions, definitions, remarks and examples;
  separate counters for assumptions and problems.
- **Edges.** `AlmadehBakaryanGomesUcer2026-graph.csv` has `from,to,kind,where,note`: an edge points from
  a prerequisite to the step that uses it, `where` is the place of use in `main.tex`, and every edge is
  `and`. 118 edges on 63 nodes, checked acyclic by script. Every label of the registry record is a node.
- **`SOURCE_GAP`** marks a step that is used without a precise statement or proof in the paper. It does
  not say the step is false; all four below are standard.

## 1. Inventory

Dispositions: `paper` (the paper's own), `library` (general, exists in `lean/`), `tauceti` (exists in the
pinned TauCeti), `mathlib`, `new-general` (general and missing: belongs in the library), `cited`
(quoted from a book, not proved in the paper).

| Node / label | Line | Number | Kind | Paraphrase | Disposition |
|---|---:|---|---|---|---|
| `Legendre trans` | 263 | (1.1) | definition | `L(x,v) = sup_p (−vp − H(x,p))` | paper; conjugate is `tauceti` / `library` |
| `main problem` | 282 | Problem 1 | problem | Ranking MFP system, planning and zero-flux conditions | paper |
| `defining phi^0` | 319 | — | definition | Reference potential interpolating the two CDFs | paper |
| `gen_pers_func` | 323 | — | definition | Perspective function `F`; `= mL(x,j/m)` for `m > 0` | paper; perspective is `new-general` |
| `associated problem` | 334 | Problem 2 | problem | Scalar equation for the potential, Dirichlet data `φ⁰` | paper |
| `uniq. assoc. prob.` | 358 | Theorem 1.2 | theorem | At most one classical potential with `φ_x > 0` | paper |
| `uniq. main prob.` | 362 | Corollary 1.3 | corollary | Uniqueness of classical `(u,m)`, `m > 0`, up to a constant in `u` | paper |
| `def:weak_solution` | 370 | Definition 1.4 | definition | BV weak solution in Minty's sense with relaxed lateral traces | paper |
| `Existence theorem` | 400 | Theorem 1.6 | theorem | A weak solution exists under Assumptions 1–4 | paper |
| `assump:H` | 412 | Assumption 1 | assumption | `H, D_pH ∈ C¹`, superlinear, `D_pp H > 0` | paper |
| `rem:Lagrangian` | 424 | Remark 2.1 | remark | Regularity and strict convexity of `L`; Legendre identities; `F_j`, `F_m`; convexity of `F` | `new-general` in one dimension, on `tauceti` |
| `lem:pers-mu` | 449 | Lemma 2.2 | lemma | `F_j j₀ + F_m m₀ ≤ F(x,j₀,m₀)` | paper (three lines from convexity) |
| `assump:positivity` | 465 | Assumption 2 | assumption | `m₀, m_T ∈ C¹`, positive, mass 1 | paper |
| `Linking Lemma` | 494 | Lemma 2.4 | lemma | Classical solutions of the two problems correspond | paper |
| `ex:smooth_construction` | 677 | Example 2.5 | example | Explicit smooth solutions for `H = p²/2 + W` | paper; only the stationary instance is in the paper's setting |
| `def:operator_properties` | 848 | Definition 3.1 | definition | Monotone, coercive, hemicontinuous | `library` |
| `coercivity_lemma` | 865 | Lemma 3.2 | lemma | Monotone + coercive monotone is coercive | `library` |
| `abstract existence theorem` | 886 | Theorem 3.3 | theorem | Variational inequality on a closed convex set | `library`; `cited` in the paper |
| `BV_functions` | 901 | Definition 3.4 | definition | `BV(U)` and its norm | `library` (definition); rectangle witnesses are paper |
| `thm:Gauss--Green-bv` | 910 | Theorem 3.5, Definition 3.6 | theorem | BV trace and Gauss–Green on Lipschitz domains | `cited`; `new-general` on the rectangle |
| `compactness` | 928 | Theorem 3.7 | theorem | BV compactness | `library` for `L¹` convergence on a box; weak-* of derivatives `new-general` |
| `lem:limit_bv` | 943 | Lemma 3.8 | lemma | Limit of `∫ φᵏ D_i f_k` with boundary correction | `new-general` |
| `assump:L-growth` | 959 | Assumption 3 | assumption | `|D_vL| ≤ c|v|^{l−1} + c` | paper |
| `upp_bnd_L` | 966 | Remark 3.9 | remark | `|L| ≤ c|v|^l + c` | paper |
| `assump:low_bnd_L` | 972 | Assumption 4 | assumption | `L ≥ |v|^κ/c − c` | paper |
| `admissible_sets` | 991 | (3.x) | definition | `q ≥ l+1`; the sets `S⁺`, `M₀⁺`, `B₀ᵗ` | paper, on `W^{1,q}_0` of the rectangle (`tauceti`) |
| `lines 1000 to 1019` | 1000 | Proposition 3.10 | proposition | `M₀⁺` nonempty, closed, convex | paper |
| `operator` | 1031 | Definition 3.11 | definition | `A` and its regularization `A_ε` | paper |
| `p and l` | 1080 | Proposition 3.13 | proposition | `A_ε` is well defined | paper |
| `Monotonicity theorem` | 1119 | Proposition 3.14 | proposition | `A_ε` is monotone | paper, on `library` |
| `Coercivity theorem` | 1155 | Proposition 3.15 | proposition | `A_ε` is coercive | paper, on `library` |
| `hemicontinuity` | 1173 | Proposition 3.16 | proposition | `A_ε` is hemicontinuous | paper, on `library` |
| `approx_existence` | 1185 | Corollary 3.17 | corollary | The regularized inequality has a solution | paper |
| `finite_energy` | 1198 | Remark 3.18 | remark | Reference energy bounded uniformly in the shift | paper |
| `Estimates` | 1206 | Proposition 3.19 | proposition | Uniform energy and `W^{1,1}` bounds | paper |
| `cor:compactness` | 1305 | Corollary 3.20 | corollary | BV limit `ψ` with `D_xψ + φ⁰_x ≥ 0` | paper |
| `lem:temporal_trace` | 1318 | Proposition 3.21 | proposition | Traces of the limit | paper; the hardest step |
| `existence of psi` | 1384 | Proposition 3.22 | proposition | Minty inequality for the limit | paper |

Boundary nodes (`ext:`) and gaps, with where each is found:

| Node | Used by | Status |
|---|---|---|
| `gap:legendre-regularity` | `rem:Lagrangian` | SOURCE_GAP. TauCeti `contDiff_fenchelConjugate_toReal_of_superlinear` (`Analysis/Convex/Superlinear.lean`) gives a `C¹` conjugate of a strictly convex superlinear function on a finite-dimensional space, with the gradient characterized through the subdifferential. Library `conjugate_optimizer` (`AnalysisBase/Convex/ConjugateOptimizer.lean`) gives strict convexity of the conjugate, under a power lower bound. Missing: joint `C¹` regularity in `(x,v)` of `L` and of `D_vL` (implicit function theorem with `D_pp H > 0`), and the sign change to the paper's `−vp`. |
| `ext:leibniz-rule`, `ext:ftc` | `Linking Lemma` | Mathlib: `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `intervalIntegral.integral_hasDerivAt_right`. TauCeti `hasDerivAt_intervalIntegral_of_contDiffOn` needs an open set containing the segment. |
| `ext:poincare-lemma-rectangle` | `Linking Lemma` (ii) | Nothing found in Mathlib, TauCeti or the library. On a rectangle it is an explicit formula, `φ(t,x) = ∫₀ˣ m(t,y) dy + ∫₀ᵗ (mD_pH)(s,0) ds`, proved with the two nodes above. Small; `new-general` if stated for a closed field on a rectangle. |
| `ext:integration-by-parts-rectangle` | `uniq. assoc. prob.` | Mathlib `MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le` and `integral2_divergence_prod_of_hasFDerivAt`: continuity on the closed rectangle and differentiability inside, which is what a `C¹(Ω̄)` field gives. Library `box_integration_by_parts_zero_boundary` needs `ContDiffAt` at boundary points, so a `C¹` extension. |
| `ext:zero-gradient-constant` | `uniq. assoc. prob.` | Mathlib `Convex.is_const_of_fderivWithin_eq_zero`. |
| `ext:nonneg-continuous-zero-integral` | `uniq. assoc. prob.` | Mathlib (continuous nonnegative with zero integral on an open set). |
| `ext:kinderlehrer-stampacchia` | `abstract existence theorem` | Library `AnalysisBase.Monotone.exists_strong_vi` (`Monotone/VariationalInequality.lean`, ledger `Strong-VI-Reflexive`): reflexive space, convex closed `K`, monotone, coercive, hemicontinuous, with exactly the paper's conclusion. Its operators are total maps restricted to `K`, and its coercivity is `(Av − Av₀)(v − v₀)/‖v‖ → ∞`, which differs from the paper's by a bounded term. |
| `coercivity_lemma` | — | Library `IsCoerciveOperator.add_monotone` (`Monotone/OperatorCalculus.lean`). |
| `ext:convex-gateaux-monotone` | `Monotonicity theorem` | Library `convexOn_iff_monotone_gateaux`, `convexOn_iff_tangent_le`, `strictConvexOn_iff_tangent_lt` (`Convex/GateauxConvexity.lean`). SOURCE_GAP for differentiability of the functional `J`. Joint convexity of the perspective function is proved nowhere; `MFG.Potential.perspective` exists as a definition with the sign `L(−w/m)`. |
| regularizing part of `operator` | `Monotonicity theorem`, `Coercivity theorem` | Library `dualityMap` on `L^p` with `isMonotoneOperator_dualityMap`, `isCoerciveOperator_dualityMap`, `isHemicontinuousOperator_dualityMap` (`Lp/DualityMap.lean`), and the torus `regularizer` built from it (`Sobolev/TorusRegularizer.lean`). The same construction on `W^{1,q}_0` of the rectangle is missing. |
| `ext:dominated-convergence`, `ext:young-holder`, `ext:lp-ae-subsequence`, `ext:uniform-continuity-compact`, `ext:c1-dense-in-c` | several | Mathlib. Library `tendsto_nemytskii` (`Lp/Nemytskii.lean`) may shorten `hemicontinuity`. |
| `ext:sobolev-w1q0-rectangle`, `ext:w1q0-reflexive`, `ext:w1q0-square-zero-trace`, `ext:poincare-w11-zero`, `ext:w11-zero-trace-ibp` | `admissible_sets`, `approx_existence`, `Estimates`, `cor:compactness`, `lem:limit_bv` | TauCeti has `W1p`, `w1p0Submodule`/`W1p0` (closure of test functions, complete) on open sets of a Euclidean space, and the Poincaré inequality on a slab, `W1p.norm_value_le_mul_norm_gradient_of_subset_slab`. **No reflexivity** in TauCeti; the library proves reflexivity for torus, cylinder and interval spaces, and has `FunctionalAnalysis.reflexive_of_isClosed`. So reflexivity of `W^{1,q}_0(Ω)` (a closed subspace of a product of `L^q` spaces) is `new-general`. `ext:poincare-w11-zero` is a SOURCE_GAP in `cor:compactness`. |
| `ext:evans-gariepy-trace`, `ext:bv-trace-pointwise` | `thm:Gauss--Green-bv`, `lem:temporal_trace` | **Missing everywhere**: no BV trace or Gauss–Green on a Lipschitz domain in Mathlib, TauCeti or the library. On a rectangle the traces can be built by slicing. `ext:bv-trace-pointwise` is a SOURCE_GAP. |
| `ext:afp-compactness` | `compactness` | Library `bv_box_compactness` (`BoundedVariation/BoxCompactness.lean`, ledger `BV-Box-Compactness`): `L¹` convergence on an open box and lower semicontinuity of the variation. It does not give weak-* convergence of the derivative measures. |
| `ext:weak-star-nonneg`, `ext:weak-star-bounded`, `ext:tv-lower-semicontinuous` | `cor:compactness`, `lem:limit_bv`, `lem:temporal_trace` | Library `variation_lowerSemicontinuous` covers the last. Weak-* convergence of signed or vector measures is missing; task `EG-RADON-WEAK-COMPACTNESS` is open at the statement stage. For this paper, convergence against `C¹` tests follows from `L¹` convergence by integration by parts, and the uniform bound extends it to continuous tests, which is what `lem:limit_bv` does; so the general theory may not be needed. |

## 2. Proof graph, by layers

```
Assumption 1 ──► Remark 2.1 (L, F_j, F_m) ──► Lemma 2.2
      │                 │
      │                 ├──► Lemma 2.4 (Linking) ──┐
      │                 └──► Theorem 1.2 ──────────┴──► Corollary 1.3
      │
      └─► Def 3.11 (A, A_ε) ─► Prop 3.13 ─► Prop 3.14, 3.15, 3.16 ─► Cor 3.17 (ψ^ε)
                                                                        │
Assumption 4, Lemma 2.2, Remark 3.18 ─────────────────────► Prop 3.19 (estimates)
                                                                        │
Theorem 3.7 (BV compactness) ─────────────────────────────► Cor 3.20 (ψ)
                                                                        │
Theorem 3.5 (traces) ─────────────────────────────────────► Prop 3.21 (traces of ψ)
                                                                        │
Lemma 3.8 ─────────────────────────────────────────────────► Prop 3.22 (Minty) ─► Theorem 1.6
```

Two cones, which share only Remark 2.1:

- **Classical cone** (Theorem 1.2, Corollary 1.3, Lemma 2.4, Example 2.5): Assumptions 1 and 2,
  Remark 2.1, and calculus on a rectangle. No Sobolev space, no BV, no functional analysis.
- **Existence cone** (Theorem 1.6): everything in section 3, on top of Remark 2.1 and Lemma 2.2.

## 3. First assessment

**What is general and belongs in the library** (search of Mathlib, the pinned TauCeti and `lean/`, by an
agent; the declarations named in the table above were checked to exist by `grep`, their statements were
not re-read in full):

1. *Legendre transform in one variable with a parameter.* `L` and `D_vL` of class `C¹` in `(x,v)`, the
   two Legendre identities, strict convexity. TauCeti's conjugate gives the `C¹` regularity in `v`;
   restate it through the interface layer and add the parameter dependence. New.
2. *Perspective function.* `F = mL(j/m)`, its derivatives, joint convexity, Euler's identity
   `F_j j + F_m m = F`, and Lemma 2.2. New; `MFG.Potential.perspective` is a definition only, with the
   other sign.
3. *Poincaré lemma on a rectangle.* New and small.
4. *`W^{1,q}_0` on a rectangle.* TauCeti's `W1p0` with its Poincaré inequality; reflexivity is new; the
   `q`-Laplacian regularizer on it is new, by the pattern of `TorusRegularizer.lean`.
5. *BV on a rectangle with traces.* Gauss–Green with traces, traces by slicing, convergence of the
   derivative measures, Lemma 3.8. New, and shared with Gomes–Üçer, whose package already has
   `IsBVCylinder` (`examples/GomesUcer2026/…/Spec/Definitions.lean`).
6. Already there: the variational-inequality theorem, the coercivity lemma, convexity and monotone
   Gâteaux derivatives, the `L^p` duality map, Nemytskii continuity, BV compactness on a box.

**What is the paper's own:** the two problems, the linking lemma, the uniqueness argument, the operators
`A` and `A_ε` and their three properties, the estimates of Proposition 3.19, the trace argument of
Proposition 3.21, the Minty limit and the final change of variables.

**What looks hard.**

- *Proposition 3.21, temporal traces.* It uses Gauss–Green on subrectangles `[t,T] × [0,x]` for almost
  every `t`, lower semicontinuity of the total variation of `D_tψ + φ⁰_t` on a strip, and the
  identification of a trace with almost-every slice. This needs the most BV theory, and is where the
  witness form of the definition must be shown to carry enough.
- *Lemma 3.8 and Proposition 3.22.* Passing to the limit against the derivative measures with the
  boundary correction; needs the traces of the limit.
- *Remark 2.1.* Stated as standard, but it carries the whole classical cone: joint `C¹` regularity of
  `D_vL` needs the implicit function theorem.
- *Proposition 3.13 and 3.16.* Integrability and dominated convergence for the compositions
  `F̃_j(t,x,w_t,w_x+ε)`; routine but long, as for the stationary paper.
- *`ContDiffOn` on a closed rectangle.* If the statements keep derivatives within the closed rectangle
  (question 2 of the design note), each calculus step is done with `fderivWithin`.

**Possible issues in the source**, recorded as open findings in the registry record:
`ABGU-HEMICONTINUITY-CITATION` (the cited theorem's hypothesis) and `ABGU-POSITIVITY-WHERE` (open or
closed rectangle). No step was found to be wrong. The four SOURCE_GAP steps are listed in the table.
The proof was read once, by an agent; this is not an audit.

**Size, as a rough estimate** from the stationary paper's proportions:

| Part | Lean lines |
|---|---:|
| Classical cone: Remark 2.1, Lemma 2.2, Lemma 2.4, Theorem 1.2, Corollary 1.3, example | 2,000–3,500 |
| Library: `W^{1,q}_0` on the rectangle, reflexivity, regularizer | 1,500–3,000 |
| Paper: operators, Propositions 3.10–3.16, Corollary 3.17 | 2,500–4,000 |
| Paper: Proposition 3.19, Corollary 3.20 | 1,000–2,000 |
| Library: BV on the rectangle, traces, Gauss–Green, convergence of derivatives, Lemma 3.8 | 4,000–8,000 |
| Paper: Propositions 3.21, 3.22 and Theorem 1.6 | 2,000–4,000 |

## 4. Proposed packets

Proofs wait for the owner's agreement to the statements. In the order they could be done:

| Packet | Content | Depends on | Where |
|---|---|---|---|
| `ABGU-SPEC` | The challenge file, `Spec/`, package, notes; after the statements are approved | owner's answers | `examples/AlmadehBakaryanGomesUcer2026/` |
| `ABGU-LEGENDRE` | Remark 2.1: `L`, `D_vL` of class `C¹`, Legendre identities, strict convexity | — | library (`AnalysisBase/Convex`), through TauCeti's conjugate |
| `ABGU-PERSPECTIVE` | `F_j`, `F_m` as derivatives, convexity, Euler's identity, Lemma 2.2 | `ABGU-LEGENDRE` | library (`MFG/Potential`) and paper |
| `ABGU-LINKING` | Lemma 2.4, both parts, with the Poincaré lemma on a rectangle | `ABGU-PERSPECTIVE` | paper; the Poincaré lemma in the library |
| `ABGU-UNIQUENESS` | Theorem 1.2 and Corollary 1.3 | `ABGU-LINKING` | paper |
| `ABGU-EXAMPLE` | Example 2.5, stationary instance | `ABGU-SPEC` | paper |
| `ABGU-W1Q0-RECT` | `W^{1,q}_0` of the rectangle: reflexivity, zero-trace identities, regularizer | — | library, through TauCeti's `W1p0` |
| `ABGU-OPERATOR` | Propositions 3.10, 3.13–3.16 and Corollary 3.17 | `ABGU-PERSPECTIVE`, `ABGU-W1Q0-RECT` | paper |
| `ABGU-ESTIMATES` | Remark 3.18, Proposition 3.19 | `ABGU-OPERATOR` | paper |
| `ABGU-BV-RECT` | BV on the rectangle: traces, Gauss–Green, convergence of derivatives, Lemma 3.8 | — | library (`AnalysisBase/BoundedVariation`), shared with Gomes–Üçer |
| `ABGU-TRACES` | Corollary 3.20 and Proposition 3.21 | `ABGU-ESTIMATES`, `ABGU-BV-RECT` | paper |
| `ABGU-MINTY` | Proposition 3.22 and Theorem 1.6 | `ABGU-TRACES` | paper |

The first six packets give a complete classical milestone (four of the six targets and the example)
without `W^{1,q}_0` or BV.
