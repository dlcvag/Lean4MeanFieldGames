# Plan: integrating external Lean repositories

> **Note, 17 November 2026.** EllipticPDE is no longer a source: the owner decided that the library uses nothing from it. Armstrong's repositories are adapted with attribution, not vendored. See `NOTICE.md` and section 14 of `plan.md`, which govern where this plan differs.

> **Superseded in part, 8 November 2026.** Section 14 of `plan.md`, "Dependencies and vendoring", now governs reuse: Mathlib and TauCeti are pinned Lake dependencies and are never ported, and EllipticPDE stays a pinned dependency. Where this plan says to port from TauCeti, or that Mathlib is the only Lean dependency, follow `plan.md` instead. The rest stands as the record of the survey and the approved order.

Written on 5 November 2026. The owner approved the order A′–F′ and the sources that day, and phase A′ has started. It extends [the EllipticPDE plan](ELLIPTICPDE_PORT_PLAN.md) to the 27 repositories on [Scott Armstrong's Lean page](https://www.scottnarmstrong.com/lean-repositories/) and its links. Two research agents surveyed them without building anything:

- [PDE and analysis](surveys/2026-11-05-armstrong-pde.md)
- [Probability and the rest](surveys/2026-11-05-armstrong-prob.md)

The Codex probe of EllipticPDE is in `docs/ELLIPTIC_PORT_PROBE.md`.

## Principles

These come from the owner's instructions of 5 November and section 14 of `plan.md`.

1. **General theorems first.** The goal is general theory: $L^p$, analysis, PDE and probability. The papers' particular results aren't the goal, and no paper result is ported for its own sake.
2. **Integration, not a dump.**
   - Each block is checked for suitability, then ported by dependency closure from a target.
   - It is simplified and refactored onto Mathlib and our library.
   - It is restated in our settings: $\Omega \subseteq \mathbb{R}^d$ as `EuclideanSpace ℝ (Fin d)`, the torus, cylinders, and general measures or Banach and Hilbert spaces where no geometry enters.
3. **The most general version prevails.** Where a result exists in several sources, including Mathlib and ours, we keep the weakest hypotheses and the strongest conclusion within our conventions. The other versions become corollaries or are dropped.
4. **Credits are kept.**
   - A ported file keeps every copyright line its source file has, and adds ours (see `AGENTS.md`).
   - Each port adds a row to `NOTICE.md`, with the repository, commit and authors.
   - Where source files have no header, the credit comes from the repository's README or `CITATION.cff`. This applies to EllipticRegularityLean, CoarseGraining, DeGiorgi, subdiffusive-process, GMCExplicitDelta, ASDExplicitGamma and BKARForestFormula.
   - Co-authors are credited as their sources name them: Kuusi, Loher, Vicol, Bou-Rabee, Kempe, Avelin and Turpeinen.

## Scott Armstrong's agreement

Scott Armstrong agreed that his repositories may be adapted here. They are acknowledged in `README.md`, and ported files are credited in `NOTICE.md`.

## TauCeti

[TauCeti](https://github.com/TauCetiProject/TauCeti) is a library downstream of Mathlib, incubated by the Lean FRO and the Mathlib Initiative.

- **How it's written.** AI contributors write its code, and humans own its roadmap and review rubrics.
- **Licence and toolchain.** Apache 2.0, at Lean `v4.36.0-rc2`, which is newer than our pin. So a port from it may need Mathlib API that we don't have yet.
- **Size.** About 24,500 Lean files, 263 MB.
- **What's relevant.** Its `Analysis/Sobolev` (W^{1,p}, W^{k,p}, weak derivatives, traces, Poincaré, Lipschitz domains, the circle) and `Analysis/PDE` (regularity, parabolic, heat kernel, fundamental solutions, energy forms). Also parts of `MeasureTheory` and `Probability`.
- **How it fits the rules.** It aims for reusable, general statements, so under the most-general rule its versions compete directly with EllipticRegularityLean's and EllipticPDE's. When this was written it was to be a source to port from, not a dependency. **That changed on 8 November 2026:** TauCeti is now a pinned Lake dependency, imported through the interface layer, and nothing is ported from it (section 14 of `plan.md`).
- **Next step.** A survey like the two above, restricted to these folders, to compare its definitions and estimates with the other sources.

### What the TauCeti survey changes

[The survey](surveys/2026-11-05-tauceti.md) read TauCeti at commit `e8758b7b`. Where it disagrees with the Tier 1 table above, this section prevails.

- **Portability.** Of the 423 Mathlib modules the relevant folders import, 422 exist at our pin. No `sorry` or `axiom` was found. The setting is a finite-dimensional real inner product space with Haar measure and Ω an open set, and `EuclideanSpace` for PDE, so no bridge from `Fin d → ℝ` is needed.
- **Sobolev on open sets: TauCeti prevails.** It has the weak derivative, W^{1,p}, W^{k,p}, Meyers–Serrin on any open set, and zero-boundary Poincaré with no convexity or boundedness for p ∈ [1, ∞]. It also has Rellich on W₀ with no boundary regularity, extension, Rellich and trace on Lipschitz domains, and Morrey and Trudinger. Phase A becomes: adopt TauCeti's definitions, with bridges from EllipticPDE's and EllipticRegularityLean's, unless the comparison finds a fidelity problem.
- **Harmonic analysis: TauCeti prevails.** This covers the maximal function, Marcinkiewicz, Riesz–Thorin, Calderón–Zygmund (weak (1,1), strong and L^∞ to BMO), John–Nirenberg, Mihlin–Hörmander and Hölder spaces, on general measures. That moves this block from tier 2 into tier 1.
- **Elliptic: split.**
  - TauCeti has the more general De Giorgi–Nash–Moser and Harnack: all n ≥ 1, with drift, an L^r right-hand side and any Ω. It also has Gårding and the weak maximum principle with drift.
  - EllipticRegularityLean keeps the explicit dependence on the ellipticity ratio, and it alone has Meyers, Green function bounds, Nash–Aronson, parabolic Harnack, positivity and mass conservation. These are needed for Fokker–Planck.
  - Divergence-form W^{1,p} and C^{1,α} estimates come from EllipticRegularityLean. TauCeti's non-divergence W^{2,p} and C^{2,α} estimates are kept as well.
  - Whatever TauCeti doesn't cover still comes from EllipticPDE: Fredholm, spectrum, interior C^∞ and the maximum principles. Each of EllipticPDE's packets checks TauCeti first.
- **Semigroups and parabolic.** TauCeti prevails: Hille–Yosida with general (M, ω), Lumer–Phillips, Gelfand-triple parabolic existence, energy and uniqueness, and the heat kernel on L^p. MarkovProcess still provides Feller semigroups, Brownian motion and continuous-time Markov processes. TauCeti's probability adds little.
- **Fréchet–Kolmogorov: neither prevails.** Ours is the scalar equivalence. TauCeti's gives only sufficiency, but for vector values on general groups. Merge the two later.
- **Not yet surveyed.** TauCeti's `OptimalTransport` (Brenier, Wasserstein, the continuity equation) and `GradientFlow` (EVI, minimizing movements) look important for the Transport chapter and for MFG. They need their own survey.
- **EllipticRegularityLean and TauCeti.** EllipticRegularityLean's estimates are better on explicit constants and on results TauCeti lacks. TauCeti's are more general in their hypotheses.

The new order is:

| Phase | Work |
|---|---|
| A′ | Adopt TauCeti's Sobolev definitions on open sets, comparing EllipticPDE's and EllipticRegularityLean's, with bridges |
| B′ | TauCeti's Sobolev inequalities and harmonic analysis, then semigroups and parabolic existence |
| C′ | The elliptic chain: TauCeti's De Giorgi and Harnack, EllipticRegularityLean's quantitative estimates, Meyers and Green functions, and EllipticPDE for Fredholm, spectrum and regularity |
| D′ | Fokker–Planck, from EllipticRegularityLean's parabolic theory with a conservative drift |
| E′ | MarkovProcess |
| F′ | Survey TauCeti's optimal transport and gradient flows |

## Facts across the sources

- **Licence.** All 27 repositories are Apache 2.0, so the terms are the same as for EllipticPDE. Two belong to co-authors: `amelieloher/hoermander-rothschild-stein` and `nitromannitol/{FPP-variance,subdiffusive-process}`.
- **How they were written.** Every README says the Lean was largely written by AI under the author's supervision. Ported statements therefore get the same fidelity audit as any other.
- **Toolchain.** Almost all use Lean `v4.35.0-rc2`. DeGiorgi uses `v4.29.0-rc6`, and MarkovProcess and elboim-sly use `v4.35.0`, our version.
- **Syntax.** Nearly all use the module system (`module`, `public import`). It compiles at our version, as the EllipticPDE probe showed, but we strip it when porting.
- **How ℝ^d is modelled.** There are three models, and porting needs a bridge or a restatement:
  - EllipticRegularityLean, CoarseGraining and A-free-measures use `Fin d → ℝ`, which has the sup norm, with their own Euclidean balls.
  - DeGiorgi uses `EuclideanSpace`.
  - The fluids repositories are fixed to ℝ³.
- **Sorry and axioms.** None were found in the library code sampled. balaban-lean's two main theorems are `sorry`.
- **Size.** About 600 MB of Lean in all. That rules out wholesale porting.

## What is worth taking

These are ranked by value to the library, with the version that prevails where blocks duplicate each other.

### Tier 1: foundations we need and don't have

| Topic | Source that prevails | Others, as corollaries or dropped | Destination |
|---|---|---|---|
| Sobolev spaces on Ω ⊆ ℝ^d: weak derivative, W^{1,p}, H¹₀, cutoffs | **To be decided once.** Candidates are EllipticPDE (three weak-derivative encodings), EllipticRegularityLean `PDEFoundation/Sobolev` and DeGiorgi `SobolevSpace` (Mathlib-native) | At least 7 separate definitions exist across the sources | `Spec/Sobolev/Domain.lean` |
| Sobolev, Poincaré, Nash, Trudinger and John–Nirenberg inequalities | EllipticRegularityLean, which covers W^{1,p}(ℝ^d) without approximation hypotheses, has an explicit constant, and gives Poincaré on convex domains. Base cases come from Mathlib's Gagliardo–Nirenberg–Sobolev | DeGiorgi, CoarseGraining, EllipticPDE | Sobolev |
| Campanato ⇔ Hölder | Combine DeGiorgi's arbitrary-ball statement with EllipticRegularityLean's explicit 1/α constant | EllipticPDE, HRS, CKN (parabolic) | Holder |
| Divergence-form elliptic: Lax–Milgram, Gårding, Fredholm, spectrum, interior regularity, maximum principles | EllipticPDE, already planned. Mathlib supplies the abstract Lax–Milgram | DeGiorgi `weakProblem_exists` | Elliptic |
| De Giorgi–Nash–Moser, Harnack, Meyers/Gehring, Green functions | EllipticRegularityLean: all d ≥ 2, explicit dependence on Λ, and a parabolic version | DeGiorgi (d ≥ 3), CoarseDeGiorgi | Elliptic |
| W^{1,p} Calderón–Zygmund and Schauder estimates | EllipticRegularityLean, but these are perturbative only. Neither EllipticPDE nor any source has global boundary Schauder estimates | CoarseGraining's estimates on cubes | Elliptic |
| Parabolic Cauchy problem: existence, uniqueness, energy, L¹ contraction, mass, positivity, duality, Harnack, Nash–Aronson | EllipticRegularityLean `EllipticRegularity/Parabolic`, 343 files. **It has no drift, so the Fokker–Planck equation needs an extension** | AVAD (torus T² only; ours prevails there) | Parabolic, FokkerPlanck |
| Markov processes: Feller existence, strong Markov, Dynkin, Feynman–Kac, killing | MarkovProcess, Mathlib-only, at our Lean version | elboim-sly's Brownian construction and strong Markov property (subsumed) | Stochastic |
| Semigroups: generators, resolvents, Hille–Yosida, Trotter–Kato | MarkovProcess `Semigroup/` | HRS `HeatKernel/Semigroup` (closed forms) | FunctionalAnalysis, Stochastic |
| Kolmogorov–Chentsov | DOZZ `GFFStructure/KolmogorovInequality` for the hypotheses (index space of dimension d, real p), with the conclusion of RegularityStructures (explicit Hölder constant). A check is needed that they assemble into a full modification theorem | The MarkovProcess version, as a corollary | Stochastic |

### Tier 2: general and useful, later

| Topic | Source | Destination |
|---|---|---|
| Trace theorem on C¹ domains (Besov trace space, right inverse) | EllipticRegularityLean `Sobolev/Trace`, 16k lines | Sobolev, Domains |
| Harmonic analysis in doubling metric measure spaces: Vitali, maximal function, Marcinkiewicz, CZ decomposition | HRS `RothschildStein/H2`, unless Mathlib's versions carry the same constants | Lp, GeometricMeasure |
| Fourier multipliers: Hörmander–Mihlin weak (1,1); vector measures | A-free-measures `Harmonic`, `Measure` | Lp, BoundedVariation |
| Fractional Sobolev and Besov spaces, interpolation | CoarseGraining `Sobolev/Fractional`, `Besov`, on cubes; needs restating | Sobolev |
| Prékopa–Leindler, Brunn–Minkowski, isoperimetric inequality | EllipticRegularityLean `FunctionalInequalities` | Transport, GeometricMeasure |
| Efron–Stein (`MemLp 2`, countable products), entropy tensorization, Herbst, bounded differences | FPP-variance `IsotropicVariance/Infra`. CoarseGraining's version needs bounded F, so it is weaker | Stochastic |
| Gaussian measures: Poincaré, Stein, Isserlis, isonormal process and white noise | RegularityStructures `Probability/` | Stochastic |
| Dirichlet forms, capacity, quasi-continuity | subdiffusive-process `DirichletForm/` | FunctionalAnalysis, Stochastic |
| Poisson point processes, Freedman's inequality, KMT couplings | elboim-sly `Foundations/` | Stochastic |

### Tier 3: not ported

These are paper-specific or tied to one dimension:
- HighContrastHomogenization, CoarseDeGiorgi beyond its general blocks, EscauriazaSereginSverak, CIVAxisymmetric and LiebThirring.
- AVAnomalousRegularization, ASDExplicitGamma, GMCExplicitDelta and BKARForestFormula.
- balaban-lean, which is unfinished.
- DOZZ, Critical2DKPZ, Superdiffusion, SuperdiffusionCLT and Frohlich-Spencer, apart from blocks named above.
- EllipticRegularityLean's `Monotonicity`.

CaffarelliKohnNirenberg's harmonic-analysis blocks are fixed to ℝ³, so they are used only as cross-checks.

## Points the surveys and probe raised

- **The Fokker–Planck form.** EllipticPDE's drift is a transport term $b\cdot\nabla u$, not the conservative $\operatorname{div}(bm)$. The Codex probe also found that its unshifted existence result for $c \ge 0$ needs zero drift, and that EllipticRegularityLean's parabolic theory has no drift at all. The Fokker–Planck equation therefore needs its own adjoint or divergence-drift statement. That is new work, and porting doesn't cover it.
- **Gaps in every source.** No source has boundary H² regularity or global Schauder estimates.
- **One Sobolev definition.** Choosing the definition for open sets is the most consequential decision. It should be made once, by comparing the EllipticPDE, EllipticRegularityLean and DeGiorgi encodings under the generality rule, before phase 1 of the EllipticPDE plan writes `Spec/Sobolev/Domain.lean`.
- **CoarseGraining is a hidden dependency.** Superdiffusion, SuperdiffusionCLT and subdiffusive-process import it (module `Homogenization`), so any port from them has to deal with its definitions for cubes.

## Elliptic theory without waiting for EllipticPDE (5 November 2026)

The owner decided on 5 November 2026 that the elliptic work doesn't wait for EllipticPDE. The same evening EllipticPDE released v0.2.0, at commit `db4e711`, built against our pin: Lean v4.35.0 and Mathlib `56a005855ea1`. Importing it for interior regularity on domains is therefore possible now, after a build probe of that release, a store that includes it and the gate change.

- **Not on the critical path.** Both papers with Üçer are set on the torus or the cylinder. Their elliptic needs come from the torus elliptic chapter (`ELLIPTIC-PLAN`), built from our torus Fourier and difference-quotient work. EllipticPDE treats Dirichlet problems on bounded domains in ℝ^d.
- **Existence, Fredholm, spectrum and maximum principles on domains: our own route.** These use TauCeti's W¹,ᵖ and H¹₀ with Rellich on W₀, Mathlib's Lax–Milgram, and the abstract results of the queued FA-COMPACT-OPERATORS and FA-SPECTRAL-COMPACT packets, with Stampacchia truncation for the maximum principles. The estimate is 5,000–7,000 new lines, against about 11,600 lines in EllipticPDE's `Existence`, `Form`, `Fredholm` and `Spectrum`.
- **Interior regularity on domains: imported from v0.2.0.** This means Hᵏ and C^∞ by difference quotients, following Evans, §6.3. It's the one piece where importing saves real work: EllipticPDE's `Regularity` has 15,600 lines, and writing it ourselves is estimated at 8,000–15,000. It's imported through the interface layer once v0.2.0 passes the probe. If the probe fails, it's written from Evans.
- **Estimates.** Working around EllipticPDE altogether is about 13,000–22,000 new lines, or 1½–3 weeks of agent time at the pace of early November. Importing is 2,000–4,000 lines of interface and bridges, plus a store and gate change, and it ties Mathlib upgrades to the dependency's releases.

## Phases

| Phase | Work | Who |
|---|---|---|
| A | **SOBOLEV-DOMAIN-CANON:** compare the open-set definitions of weak derivative, W^{1,p}, H¹₀ and W^{k,p} in EllipticPDE, EllipticRegularityLean and DeGiorgi, and propose one `Spec/Sobolev/Domain.lean` with bridges. This replaces phase 1 of the EllipticPDE plan as its first step | Codex, statements only, then your review |
| B | EllipticPDE phases 2–7, with the cross-source rule applied to each packet, so that EllipticRegularityLean's versions replace EllipticPDE's where they're more general | Codex and Antigravity |
| C | **ERL-PROBE**, at commit `1e29da0`: a build probe and analysis like ELLIPTIC-PORT-PROBE, restricted to `PDEFoundation/Sobolev`, `Inequalities`, `EllipticRegularity/{DeGiorgi,Energy,Meyers,Schauder,CalderonZygmund,Parabolic}` and `Ch4/Green*`. It includes the bridge from `Fin d → ℝ` to `EuclideanSpace` | One build, then Codex |
| D | Parabolic and Fokker–Planck: port EllipticRegularityLean's parabolic Cauchy theory, then add the conservative drift | After C |
| E | **MARKOV-PROBE**, at commit `2486404`: MarkovProcess's kernel, process, Feller and semigroup layers. It's at our Lean version and Mathlib-only, so it should port cheaply | One build, then Codex |
| F | Tier 2, by target, when a chapter needs it | Later |

The probes in C and E each need one Lean process for about a minute, as the EllipticPDE probe did. The analysis needs no compiling.

## Decisions for you

1. **Scope.** Should tiers 1–3 and the order A–F stand? The probability blocks (MarkovProcess, Kolmogorov–Chentsov, semigroups) serve the Stochastic chapter and time-dependent MFG, but they compete with PDE for budget.
2. **The Sobolev definition.** Should phase A come first, ahead of EllipticPDE's phase 1?
3. **Recording the sources.** May all 27 repositories, and TauCeti, be added to the sources in section 14 of `plan.md`, at commits pinned when each probe runs? Scott Armstrong has agreed for his.
