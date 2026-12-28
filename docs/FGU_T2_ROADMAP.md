# Ferreira–Gomes–Üçer T2 proof roadmap

Date: 4 November 2026. Task: `FGU-T2-ROADMAP`. Planning only; no existence proof,
challenge change, fidelity approval or new Lean module is delivered here.

Prove T2 through a weak variational inequality on the restricted congestion domain,
upgrade that inequality to the regularized PDE, derive bounds independent of the
regularization, and pass the inequality to a weak limit. Apply the same PDE upgrade
at regularization zero. T1 then follows from the pilot's complete simple-growth to
congestion-growth implication. A separate simple-growth existence proof is unnecessary.

The main remaining work is the congestion analysis and the paper-to-native-space adapter.
The Sobolev graph, its completeness/reflexivity, smooth density, Poincaré and abstract weak
VI already exist in this checkout. Do not estimate their construction again as new work.

## Snapshot and scope

- Planning base: `5887814fee3788ee80c8ec3642dadd2691b4154e`, branch
  `work/FGU-T2-ROADMAP`; the worktree was initially clean.
- Revised statement commit: `716616cd4ae7f4c73452049b3283aabda600274c`
  (`FGU-AUDIT-FIX`, landed). The target is
  [the current T2 challenge](../Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean),
  including `d = 0`, general limiting flux `J`, periodic potential and the stronger exponents.
- Lean and Mathlib: **v4.35.0**, unchanged.
- Read-only sibling: `<sibling folders>/stationary MFG/`,
  HEAD `9cdc7dad5e84da878959fc382b2a0c852a93b874`. Source references below are relative
  to its `StationaryMFG/`, except the TeX source under `Source/`. Bare congestion
  filenames such as `PaperBoundary.lean` mean files under `Theorems/Congestion/`.
- Use `Theorems/Congestion/PaperMain.lean:25`,
  `thm_main_congestion_growth_faithful`, as the sibling endpoint. Its public assumptions
  still include `[Fact (0 < d)]`. Legacy `Main.lean` and conditional assembly endpoints
  are not interchangeable with this endpoint.
- The source argument is in `Source/FGU-monotone_revised.tex`, lines 1320–1611;
  estimates appear at 678–744 and the reused energy argument at 1190–1265.
- [PORT_PILOT.md](PORT_PILOT.md) is the measured port/reprove comparison. Its complete
  direct ADFGU result and growth bridge are useful; its short coercivity transfers do
  **not** prove the integrated coercivity of the actual operator.

The inherited approximately 48,000-line T2 figure is a used-declaration/closure estimate,
not a directory count and not a new measurement here. Read-only physical-line counts give
62,502 lines in the sibling's entire `Theorems/Congestion/`, including legacy routes:
`Existence.lean` 8,361, `Compactness.lean` 3,320, `LimitPassage.lean` 2,900,
`Coercivity.lean` 2,872, `AprioriBounds.lean` 2,167, and `PaperMain.lean` 77.
Those denominators must not be used to claim a measured reduction for this plan.

## Foundations and overlap

Availability is the inspected branch snapshot, not an approval to land anything.
`python3 tools/mfg.py watch` was read only. It reported stale compiled-status metadata,
so its unavailable review checks do not establish landing readiness. No status refresh,
queue refresh, audit or landing was run.

| Available in this checkout | Exact API / location | Use |
|---|---|---|
| Weak monotone VI | `AnalysisBase.Monotone.exists_weak_vi`, `Monotone/VariationalInequality.lean:358` | Reflexive `X`, convex `K`, monotonicity and coercivity give a solution in `closure K`. Neither closed `K` nor hemicontinuity is required. |
| Reflexivity and weak subsequences | `FunctionalAnalysis.reflexive_prod`, `reflexive_of_isClosed`; `Lp.reflexive_lp`; `FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive` | Native product-space extraction. The last theorem does not require a separate separability hypothesis. |
| Torus Sobolev graph | `AnalysisBase.Sobolev.Torus.W1p`, `hasWeakDeriv`, `ofWeakGradient`, `reflexive`, `hasWeakDeriv_of_weak_limit`, `exists_subseq_weakly_tendsto` | Use the closed graph with maximum product norm; do not transplant the sibling's function/gradient product infrastructure. |
| Smooth Sobolev density | `TorusDensity.denseRange_ofSmooth`, `exists_smooth_norm_sub_lt` | Extend transport from smooth tests to all `W1p` tests before testing with the solution itself. These are in `Sobolev/TorusDensity.lean`, not merely the distance-kernel smoothing module. |
| Poincaré and truncations | `TorusPoincare.poincare`, `poincare_gradientLp`; `TorusLattice.posPart`, `inf`, `gradient_eq_zero_on_zero` | Uniform bounds, genuine Sobolev test operations, zero-set localization when needed. |
| Torus/cell/calculus bridge | `Domains.cellIco_eq_Ioc`, `fderiv_pi_transfer`, `contDiff_pi_transfer`, `periodic_pi_iff`, `integral_lift`, `quotient_eLpNorm`, `torusQuotient_measurePreserving` | Adapt the paper's raw Pi coordinates and `[0,1)` cell to Haar classes and Euclidean tests. The paper-specific combined bridge is still needed. |
| Composition and convex tools | `Lp.memLp_nemytskii`, `aestronglyMeasurable_nemytskii`; `Convex.exists_subgradient_of_continuousAt`, `eq_iSup_affine_minorants` | Reuse only with their actual growth/measurability hypotheses. Mathlib Hölder, powers and finite-measure inclusions do most routine integrability work. |
| Integral weak lower semicontinuity | `Convex.lintegral_le_liminf_of_weakly_tendsto` | Restricted to nonnegative `θ(x) * f(v)` with fixed finite-dimensional convex `f`; not a theorem about arbitrary congestion integrands. Not needed for the fixed-test limit below. |

The following clean, committed branches were **unlanded** when inspected. Their reported
proof/replay results were not independently rerun here. Their reports' older “uncommitted”
wording predates the actual Git/watch snapshot.

| Branch / commit | Reusable portion | Restriction / overlap decision |
|---|---|---|
| `GU-GAMMA-POWER` / `ffcbe7c` | `AnalysisBase.Convex.continuous_norm_rpow_smul`, `inner_norm_rpow_smul_sub_nonneg`, `inner_norm_rpow_smul_sub_lower_bound`, `norm_norm_rpow_smul` | Specialize to real scalars and sum coordinates for the regularizer below. Covers `1 < γ < 2` and zero. Share this foundation rather than duplicate the pilot/old regularizer lemmas. |
| `GU-COMPOSITION` / `fd37847` | `Lp.aestronglyMeasurable_sections_nonnegative_density`, `aestronglyMeasurable_gradient_sections`, `aestronglyMeasurable_nemytskii_euclidean`; `GrowthExponents` | Its full statements use nonnegative-density regularity including zero. FGU only assumes regularity at positive mass. Adapt positive shifts/restrictions and prove the limiting-flux step. Simple exponents match after `a=α`, `b=β+1`; replacing `a` by `α(1+τ/β)` would demand unjustified stronger unweighted gradient integrability. |
| `GU-HAMILTONIAN-BOUNDS` / `9963629` | `MFG.Systems.antitone_convex_of_coupled_monotone`, radial integration and Young arguments | Positive-mass convexity/antitonicity reasoning overlaps. Its full Euclidean, nonsingular, nonnegative-density growth theorems are not direct congestion corollaries. No paper-to-paper import is proposed. |
| `GU-VI-DUAL` / `43f25ed` | `Lp.norm_inner_lpPairing_le`; `Monotone.isCoerciveOperator_of_rpow_lower_bound` | Share bounded pairing and coercivity infrastructure. The latter uses origin zero: translate the congestion base `(1,0)` before applying it. `exists_strong_vi_affine` is not the restricted-domain weak-VI theorem needed here. |
| Convex branches: `CONVEX-INTERFACES` `5047a45`, `CONVEX-CONJUGATE` `f11c9b9`, `CONVEX-SUBGRADIENTS` `c4c1d29`, `CONVEX-BICONJUGATION` `809fe31`, `CONVEX-CALCULUS` `f50f04a`, `CONVEX-FR` `92e77e9`, `CONVEX-OPTIMALITY` `3ca2f82` | Separation, conjugation, subgradients and infimal-convolution calculus | Do not make all of them prerequisites. T2's scalar density correction is a measurable positive infimum, not T3's momentum infimal-convolution construction. These branches do not discharge that correction's measurability or its domination estimates. |

`DOMINATED-SUBSEQUENCE` (`8b3cd62`) and `DUNFORD-PETTIS` (`2df1962`) are optional
analytic tools, not requirements for this route. `TORUS-RELLICH` and
`MONOTONE-BROWDER-MINTY` had no completed proof commit in this snapshot. T2 does not
need to wait for them: reflexive weak extraction and fixed-test dual convergence suffice.
Cylinder trace/transport adapters are outside this stationary proof's dependency chain.

## Architecture and stage estimates

Write `b=β+1`, `g=α(β+1)/β`, `b'=b/β` and `aτ=α(1+τ/β)`. Use
`X = Lp ℝ b (torusMeasure d) × W1p d g`. Its representatives on the paper cube are
obtained through the quotient map. Quotient representatives add/subtract only a.e.;
every operator identity must respect that rather than assume pointwise coercion laws.

Use the exact restricted domain

\[
K=\{(\mu,v)\in X:\exists c>0,\ \mu\ge c\text{ a.e.},\quad
\|Dv\|_\infty^{a_\tau}/(\mu^\tau+1)\in L^{b'}\}.
\]

Show convexity by domination and stability of `MemLp` under sums. Do not assert that the
displayed ratio itself is a convex function for every permitted exponent. For existence,
`closure K ⊆ {m≥0}` is enough; proving the reverse inclusion is optional.

The planned internal regularizer is coordinatewise:
`j_g(t)=|t|^(g−2)t`, with pairing
`∫ j_g(u)v + ∑ᵢ j_g(Dᵢu)Dᵢv`. This is a deliberate variation of the paper's Euclidean
vector regularizer. Its energy is `∫ |u|^g + ∑ᵢ |Dᵢu|^g`, equivalent to the native
maximum graph norm to the power `g`. Prove the comparison; it is not a definitional
equality. The entire signed-power map is continuous for `g>1`, even when `g<2`;
its separate negative-power factor need not be continuous at zero. Scalar monotonicity
and finite sums give operator monotonicity. The energy remains nonnegative, so discarding
its `ε` multiple in the a priori estimate introduces no `1/ε` loss. This avoids claiming
that a power of the paper's sup norm gives a Euclidean monotone duality map.

All line allowances below mean **new physical Lean lines after reuse**, including local
helpers, comments and the paper adapter. They exclude already available foundations,
the optional landing work of shared branches, generated notes, reviews and independent
replay. They are engineering ranges, not measured port ratios or elapsed-time forecasts.

| Stage and compiled contracts below | Proof work and source anchors | Route / new lines | Foundations |
|---|---|---|---|
| S0: `exponents`, `cube_representatives`, `realize_cube_pair`, `reflexive_X` | Transfer raw Pi tests and genuine derivatives through Ico/Ioc and Pi/Euclidean bridges; retain all dimensions. | Reprove adapter on current API; 700–1,300 | Torus model, `W1p`, native `Lp`, reflexivity |
| S1: `fiber_structure`, `congestion_bounds`, `flux_zero_at_finite_boundary`, `flux_memLp` | Positive-mass convexity/antitonicity, actual `Hext` limit, congestion upper envelope, simple lower bound, measurable general flux with `L^{g'}` bound. Sources: `Hamiltonian/Estimates.lean`, `PaperBoundary.lean`, `PaperCoreBridge.lean`, `PaperGrowth.lean`, `PaperTransport.flux_memLp_gammaBar'`. | Selectively port scalar/boundary arguments; reprove native membership following pilot; 1,300–2,700 | Hölder/Young, derivative measurability, optional GU composition/convexity helpers |
| S2: `domain_geometry`, `hamiltonian_on_K` | Nonempty convex `K`, nonnegative closure, evaluated `H∈L^{b'}`. Sources: `Domain.lean`, `WellDefined.lean`. | Port the weighted inequalities, reprove quotient/domain bookkeeping; 400–800 | S0–S1, native norms and integrability |
| S3: `operator_integrable`, `operator_realization`, `operator_monotone`, `integrated_coercivity`, `operator_coercive`, `exists_regularized_vi` | Define the actual dual-valued `Aε` on `K`, zero outside, with pairing formula. Establish the integral lower bound centered at `(1,0)`, then apply weak VI. Sources: `Existence.congestionAepsiOpK`, `weak_Aeps_congestion_exists`, `Coercivity.lean`. | Rebuild native dual realization; port energy algebra; reuse abstract VI; 1,400–2,600 | S0–S2, scalar power map, pairing, monotone VI; optional GU-VI-DUAL |
| S4: `upper_correction`, `positive_truncation_admissible`, `hjb_upper_and_weight`, `hjb_complementarity` | Measurable density corrections, positive truncation and actual integrable dominators give HJB inequality, finite attained boundary, weight membership and equality on `{m>0}`. Sources: `PaperMuAux.lean`, `PaperMuIntegrability.lean`, `PaperAbstractHJB.HJB_le_of_abstractPeriodicVI`, `PaperHJBComplement.HJB_eq_pos_of_abstractPeriodicVI`. | Port corrected analytic argument; reprove representative interfaces; 1,800–3,500 | S1–S3, measurable infimum, Hölder, DCT |
| S5: `transport_regularized`, `strong_of_zero_vi` | Test `(max m δ,u+tφ)`, sandwich as `δ→0`, then two-sided `t→0`; extend from smooth to Sobolev tests. Sources: `PaperAbstractTransport.lean`, `PaperCoreTransport.transport_of_abstractPeriodicVI`, `PaperTransport.lean`. | Selective port preserving supplied `J`; 1,500–3,000 | S4, limiting-flux continuity, domination, smooth Sobolev density |
| S6: `uniform_bound`, `weak_subsequence`, `zero_vi_of_weak_limit`, `exists_zero_vi` | Energy test with `u`, mean/density control, Poincaré, gradient estimate; bounded regularized sequence and weak limit against fixed tests. Sources: `AprioriBounds.lean`, `PaperApriori.lean`, `PaperSequence.sequenceData`, `PaperExistence.weakLimit_of_bounded_sequence`. | Port energy estimates; reprove native extraction/limit assembly; 1,800–3,900 | S4–S5, Poincaré, reflexivity, weak closure of cone, bounded dual pairings |
| S7, optional named corollary: `weak_test_integrable`, `weak_of_zero_vi` | Show every revised bounded positive test is represented in `K`, with finite test integral. | Reprove small adapter; 150–350 | S0–S3 and the zero VI |
| S8: exact T2, `dim_zero` and exact T1 | Assemble all conjuncts, split `d=0` if needed for a port, use existing complete growth bridge. Sources: `PaperFinalAssembly.lean`, `PaperMain.lean`, current `PilotReprove.power_to_congestion_zero`. | Reprove wrappers; 100–250 | All preceding required stages; existing pilot |

Total allowance including S7: **9,150–18,400 new lines**. Budget small files, ordinarily
400–800 lines and under the project's approximately 1,000-line cap. This range is conditional
on reusing the listed foundations and avoiding the sibling's duplicate assembly chains.
Measure it again after the actual regularized VI milestone; the pilot does not justify a
minutes-per-line rate or a guaranteed compression factor.

### The critical analytic edges

1. **Measurability is proved, not added to the hypotheses.** Neither `DpH` nor `J` is
   assumed globally measurable in the current Spec. Obtain a measurable positive-mass
   derivative representative from difference quotients of measurable `H`, using its
   common a.e. differentiability set. Use positive density shifts and the genuine flux
   limit to identify a measurable representative of `J` on nonnegative densities. The
   congestion bound times `m` yields the exponent balance
   `(1−τ)/b + (aτ−1)/g = 1−1/g`; its other terms fit by finite-measure inclusion and Hölder.
   Do not reuse only the pilot's flux theorem with an undischarged measurability premise.
2. **The HJB correction is substantive.** For `k>0`, take the infimum of positive densities
   at least `m` for which `H(x,Du,μ)≤k−u+V`. It may be zero, where `Hext` is used. Prove nonemptiness, measurable sublevel sets,
   `μ∈L^b`, the weighted membership and finite `Hext` before testing `max μ δ`.
   Complementarity uses the downward correction `min m` of the analogous threshold at
   `−k`. A uniform norm bound alone is not a DCT dominator: extract explicit integrable
   pointwise bounds for the products used in each limit.
3. **Vacuum values remain general.** `Hext` may be infinite at other momenta and `J(x,p,0)`
   need not vanish there. A finite boundary limit does imply zero flux at that particular
   momentum, via the supporting-hyperplane argument in `PaperBoundary.lean`; S1 records
   that conditional conclusion. Use it only after S4 proves finiteness at the attained
   solution momentum. Do not impose global zero-vacuum flux or replace `J` by raw `0 • DpH`.
4. **Transport avoids an invalid Hamiltonian limit.** Compare the outer terms of the
   source's sandwich inequality. The middle Hamiltonian integral at `Du+tDφ` can have an
   infinite boundary value, so it is not passed to a real limit. The flux limit is `J`
   and the first variation uses its continuity. Density in `W1p`, plus bounded dual
   pairings, supplies all Sobolev tests, including `u`, for the next stage.
5. **Uniform bounds are stronger than fixed-ε coercivity.** Subtract the HJB equality
   multiplied by `m` from transport tested with `u`; discard the nonnegative regularizer.
   Bound density and the mean, apply Poincaré, then use `g>b'` to absorb the lower power
   of the gradient. A bound deteriorating like `1/ε` cannot replace `uniform_bound`.
6. **Only fixed-test linear quantities cross the weak limit.** Choose `εₙ=1/(n+1)`.
   Extract a subsequence in `X`, retain the nonnegative cone and genuine weak graph,
   and pass `A₀(w)(w−zₙ)+εₙR(w)(w−zₙ)` for each fixed `w∈K`. The second term vanishes
   because its fixed dual pairing converges. No nonlinear flux convergence at `zₙ`,
   Rellich compactness or strong convergence is needed. Invoke S4–S5 again with `ε=0`.

Suggested first proof milestone: complete S0–S3 through `exists_regularized_vi`, with the
integral formula and coercivity actually proved. S0 and S1 can be delegated independently;
the shared scalar regularizer can proceed alongside them. Then S4 precedes transport,
and both precede uniform estimates. Each future packet needs its own allowlist and review
of any new statement-defining structures; this document does not dispatch those packets.

## What the repaired definitions change

The sibling's faithful theorem already exports integration-by-parts derivatives; it does
not justify replacing `Du` with a classical `fderiv` of an arbitrary Sobolev representative.
Its `Periodic.HasWeakDerivPer` required `g∈L¹` but not `f∈L¹`. The revised predicate
requires both. Supply the added clause from `u∈L^g` and the finite cube, retain the genuine
derivative relation, and use the native closed graph at weak limits.

The revised strong-solution predicate also contains `m,u∈L¹`, nonnegativity and the weak
gradient, while transport explicitly contains `Integrable m` as well as integrable flux.
The outer higher-exponent regularity supplies these clauses. They must be assembled even
though the public conclusion also repeats some of them. Bounded smooth tests and their
derivatives make the final transport integrand integrable.

For revised weak solutions, every admitted test must yield **both** an integrable integrand
and its nonnegative integral. This is not a permission to restrict the tests by assuming
integrability. The sibling's `CoreWeakSolution.hVI` stores only an integral inequality.
The proposed `VI` below explicitly stores integrability, with S3 proving it independently
from growth and Hölder before VI existence. S7 checks the current bounded-test predicate:
bounded `μ,Dυ` and `μ≥c>0` bound evaluated `H,DpH`, while `V(μ−m)` uses `b,b'` Hölder.

The sibling's weak-test positivity was pointwise; the revised condition is a.e. All new
domain proofs should be a.e. from the start, or explicitly replace bad representatives
on null sets and prove invariance. The T2 path retains the larger `K`-domain VI; the
bounded-test `IsWeakSolution` alone is not a sufficient input for its strong upgrade.

No theorem hypothesis is strengthened to obtain these properties. No change to `Spec/`,
`Interface/` or an existing challenge is proposed by this task. The provisional sup norm
and Borel interpretation remain the exact target; a later Euclidean/Lebesgue migration
is separate work.

## T1 and dimension zero

The landed pilot proves the full implication
`HypothesisPowerGrowth H DpH C α β →`
`HypothesisCongestionGrowth H DpH (simpleFlux DpH) (2*C) α β 0`,
including `LimitingFlux`. Apply T2 with these parameters. Potential membership, periodicity,
the exponents, witness order and every conclusion conjunct match T1 exactly. The converse
growth implication is unnecessary and false in general; the pilot documents a counterexample.
The appendix contains the actual T1 wrapper against the admitted T2 signature.

For `d=0`, the domain `Fin 0 → ℝ` is a singleton. Take `m=1`,
`u(x)=V(x)−H(x,0,1)` and the empty derivative family. All functions on this finite-measure
singleton belong to the required finite-exponent spaces; HJB reduces at positive mass to
the stated identity, and transport is zero. Either prove this first and port positive
dimensions, or keep the new native route dimension-uniform. Never retain the sibling's
`Fact (0<d)` in T2. A separate dimension-zero signature is included below.

## Compiled signature appendix

The following is one complete scratch module. `Data` exposes exactly T2's assumptions;
the local `Fact` instances are derived from its exponent lemma, not extra hypotheses.
`X`, `K`, the operator formula and `VI` have explicit bodies. Operator choice is constrained
by its realization theorem; it is not an unspecified oracle assumed by an existence result.
The namespace is scratch-only. Final production theorem namespaces must match the challenge.

**Validation passed:** all 31 theorem declarations in the exact block below compiled in
`/tmp/fgu-t2-roadmap/Roadmap.lean`, exit 0, with only the 29 expected direct
`sorry` warnings. Its 350 lines have SHA-256
`44cdc22f4fd9532777c55e28a8710aca9dcd2899841c866166b004fad8d67c00`.
The T2 assembly and T1 specialization have actual typechecked bodies; their intermediate
results remain admitted, so this proves wiring, not existence.

The check used the pinned Lean executable with `--setup` and the project's exact Lake
options/import-artifact map. All 18 project dependency source files, `lean-toolchain`,
`lake-manifest.json` and `lakefile.toml` were compared byte-for-byte with the compiled
main checkout before reusing its read-only artifacts. No unlanded module is imported by
the appendix. The scratch log is `/tmp/fgu-t2-roadmap/Roadmap.log`, and the setup is
`/tmp/fgu-t2-roadmap/Roadmap.setup.json`.

To reproduce in a normally built checkout, extract this one Lean fence to a scratch
`Roadmap.lean` and invoke the pinned Lean through that checkout's Lake environment and
options. For this run the exact command was
`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --setup /tmp/fgu-t2-roadmap/Roadmap.setup.json /tmp/fgu-t2-roadmap/Roadmap.lean`.
Scratch paths are local validation evidence, not durable repository dependencies.
All admissions are intentional planning placeholders; typechecking is not a proof or
a fidelity audit. No full project gate run is claimed for this documentation-only task.

```lean
import Mathlib
import AnalysisBase.Sobolev.Torus
import AnalysisBase.Monotone.VariationalInequality
import Papers.FerreiraGomesUcer2025.Spec.Solutions
import Papers.FerreiraGomesUcer2025.PilotReprove

open MeasureTheory Filter Topology
open scoped Matrix
open Papers.FerreiraGomesUcer2025

namespace FGUT2Roadmap
noncomputable section

-- Planning notation only: this record contains exactly the T2 data and hypotheses.
structure Data (d : ℕ) where
  V : (Fin d → ℝ) → ℝ
  H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ
  DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ)
  J : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ)
  C : ℝ
  α : ℝ
  β : ℝ
  τ : ℝ
  mon : HypothesisMonotone H DpH
  growth : HypothesisCongestionGrowth H DpH J C α β τ
  potential : MemLp V (ENNReal.ofReal (betaBar' β))
    (volume.restrict (UnitCube d))
  periodicV : IsPeriodic V

abbrev cellMeasure (d : ℕ) := volume.restrict (UnitCube d)
def bp {d : ℕ} (D : Data d) := ENNReal.ofReal (betaBar D.β)
def gp {d : ℕ} (D : Data d) := ENNReal.ofReal (gammaBar D.α D.β)
def bdual {d : ℕ} (D : Data d) := ENNReal.ofReal (betaBar' D.β)
def power {d : ℕ} (D : Data d) := D.α * (1 + D.τ / D.β)

-- S0. Exponents and native Banach spaces.
theorem exponents {d : ℕ} (D : Data d) :
    1 < bp D ∧ bp D ≠ ⊤ ∧ 1 < gp D ∧ gp D ≠ ⊤ ∧
      bdual D = ENNReal.conjExponent (bp D) ∧ bdual D < gp D := by
  sorry

local instance {d : ℕ} (D : Data d) : Fact (1 ≤ bp D) :=
  ⟨(exponents D).1.le⟩
local instance {d : ℕ} (D : Data d) : Fact (1 ≤ gp D) :=
  ⟨(exponents D).2.2.1.le⟩

abbrev X {d : ℕ} (D : Data d) :=
  Lp ℝ (bp D) (AnalysisBase.Domains.torusMeasure d) ×
    AnalysisBase.Sobolev.Torus.W1p d (gp D)

def quotient {d : ℕ} (x : Fin d → ℝ) :=
  AnalysisBase.Domains.torusQuotient d (WithLp.toLp 2 x)
def mass {d : ℕ} (D : Data d) (z : X D) (x : Fin d → ℝ) : ℝ :=
  z.1 (quotient x)
def value {d : ℕ} (D : Data d) (z : X D) (x : Fin d → ℝ) : ℝ :=
  AnalysisBase.Sobolev.Torus.value z.2 (quotient x)
def gradient {d : ℕ} (D : Data d) (z : X D)
    (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  AnalysisBase.Sobolev.Torus.gradient i z.2 (quotient x)
def momentum {d : ℕ} (D : Data d) (z : X D) (x : Fin d → ℝ) :=
  fun i => gradient D z i x

theorem cube_representatives {d : ℕ} (D : Data d) (z : X D) :
    MemLp (mass D z) (bp D) (cellMeasure d) ∧
    MemLp (value D z) (gp D) (cellMeasure d) ∧
    (∀ i, MemLp (gradient D z i) (gp D) (cellMeasure d)) ∧
    (∀ i, HasWeakDerivPer i (value D z) (gradient D z i)) := by
  sorry

theorem realize_cube_pair {d : ℕ} (D : Data d)
    (m u : (Fin d → ℝ) → ℝ) (Du : Fin d → (Fin d → ℝ) → ℝ)
    (hm : MemLp m (bp D) (cellMeasure d))
    (hu : MemLp u (gp D) (cellMeasure d))
    (hDu : ∀ i, MemLp (Du i) (gp D) (cellMeasure d))
    (hweak : ∀ i, HasWeakDerivPer i u (Du i)) :
    ∃ z : X D, mass D z =ᵐ[cellMeasure d] m ∧
      value D z =ᵐ[cellMeasure d] u ∧
      ∀ i, gradient D z i =ᵐ[cellMeasure d] Du i := by
  sorry

theorem reflexive_X {d : ℕ} (D : Data d) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X D)) := by
  sorry

-- S1. Positive-mass estimates and the actual limiting flux.
theorem fiber_structure {d : ℕ} (D : Data d) :
    ∀ᵐ x ∂cellMeasure d,
      (∀ m : ℝ, 0 < m → ConvexOn ℝ Set.univ (fun p => D.H x p m)) ∧
      (∀ p, AntitoneOn (fun m => D.H x p m) (Set.Ioi 0)) ∧
      (∀ p, Tendsto (fun m : ℝ => (D.H x p m : WithTop ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 (Hext D.H x p 0))) := by
  sorry

theorem congestion_bounds {d : ℕ} (D : Data d) :
    ∃ L : ℝ, 0 < L ∧ ∀ᵐ x ∂cellMeasure d, ∀ p m, 0 < m →
      D.H x p m ≤ L * (1 / m + 1 / m ^ D.τ) * (‖p‖ ^ power D + 1)
        - m ^ D.β / L ∧
      ‖p‖ ^ D.α / L - L * (m ^ D.β + 1) ≤ D.H x p m := by
  sorry

theorem flux_zero_at_finite_boundary {d : ℕ} (D : Data d) :
    ∀ᵐ x ∂cellMeasure d, ∀ p L,
      Tendsto (fun m : ℝ => D.H x p m) (𝓝[>] (0 : ℝ)) (𝓝 L) →
        D.J x p 0 = 0 := by
  sorry

theorem flux_memLp {d : ℕ} (D : Data d)
    (m : (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) → (Fin d → ℝ))
    (hm : MemLp m (bp D) (cellMeasure d))
    (hp : MemLp p (gp D) (cellMeasure d))
    (hm0 : ∀ᵐ x ∂cellMeasure d, 0 ≤ m x) :
    MemLp (fun x => D.J x (p x) (m x))
      (ENNReal.conjExponent (gp D)) (cellMeasure d) := by
  sorry

-- S2. The restricted domain, not a closed cone of operator inputs.
def cone {d : ℕ} (D : Data d) : Set (X D) :=
  {z | ∀ᵐ x ∂cellMeasure d, 0 ≤ mass D z x}
def weight {d : ℕ} (D : Data d) (z : X D) (x : Fin d → ℝ) : ℝ :=
  ‖momentum D z x‖ ^ power D / ((mass D z x) ^ D.τ + 1)
def K {d : ℕ} (D : Data d) : Set (X D) :=
  {z | (∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂cellMeasure d, c ≤ mass D z x) ∧
    MemLp (weight D z) (bdual D) (cellMeasure d)}
def base {d : ℕ} (D : Data d) : X D :=
  (Lp.const (bp D) (AnalysisBase.Domains.torusMeasure d) 1,
    AnalysisBase.Sobolev.Torus.const d (gp D) 0)

theorem domain_geometry {d : ℕ} (D : Data d) :
    base D ∈ K D ∧ Convex ℝ (K D) ∧ closure (K D) ⊆ cone D := by
  sorry

theorem hamiltonian_on_K {d : ℕ} (D : Data d) (z : X D) (hz : z ∈ K D) :
    MemLp (fun x => D.H x (momentum D z x) (mass D z x))
      (bdual D) (cellMeasure d) := by
  sorry

-- Coordinate regularizer: the WHOLE map is continuous also for 1 < q < 2.
def signedPower (q t : ℝ) : ℝ := |t| ^ (q - 2) * t
def regIntegrand {d : ℕ} (D : Data d) (z w : X D) (x : Fin d → ℝ) : ℝ :=
  signedPower (gammaBar D.α D.β) (value D z x) * value D w x +
    ∑ i, signedPower (gammaBar D.α D.β) (gradient D z i x) * gradient D w i x
def transportIntegrand {d : ℕ} (D : Data d) (ε : ℝ)
    (z w : X D) (x : Fin d → ℝ) : ℝ :=
  (mass D z x - 1) * value D w x +
    D.J x (momentum D z x) (mass D z x) ⬝ᵥ momentum D w x +
    ε * regIntegrand D z w x
def operatorIntegrand {d : ℕ} (D : Data d) (ε : ℝ)
    (z w : X D) (x : Fin d → ℝ) : ℝ :=
  (-value D z x - D.H x (momentum D z x) (mass D z x) + D.V x) * mass D w x +
    transportIntegrand D ε z w x

-- S3. Genuine integrability and a bounded-dual realization precede any VI.
theorem operator_integrable {d : ℕ} (D : Data d) (ε : ℝ)
    (z : X D) (hz : z ∈ K D) (w : X D) :
    Integrable (operatorIntegrand D ε z w) (cellMeasure d) := by
  sorry

theorem operator_realization {d : ℕ} (D : Data d) (ε : ℝ) :
    ∃ A : X D → StrongDual ℝ (X D),
      (∀ z ∈ K D, ∀ w, A z w = ∫ x, operatorIntegrand D ε z w x ∂cellMeasure d) ∧
      (∀ z, z ∉ K D → A z = 0) := by
  sorry

def operator {d : ℕ} (D : Data d) (ε : ℝ) : X D → StrongDual ℝ (X D) :=
  Classical.choose (operator_realization D ε)

theorem operator_monotone {d : ℕ} (D : Data d) (ε : ℝ) (hε : 0 ≤ ε) :
    AnalysisBase.Monotone.IsMonotoneOperator (K D) (operator D ε) := by
  sorry

theorem integrated_coercivity {d : ℕ} (D : Data d) (ε : ℝ) (hε : 0 < ε) :
    ∃ a B : ℝ, 0 < a ∧ ∀ z ∈ K D,
      a * (‖z.1‖ ^ betaBar D.β + ε * ‖z.2‖ ^ gammaBar D.α D.β) - B ≤
        (operator D ε z - operator D ε (base D)) (z - base D) := by
  sorry

theorem operator_coercive {d : ℕ} (D : Data d) (ε : ℝ) (hε : 0 < ε) :
    AnalysisBase.Monotone.IsCoerciveOperator (K D) (operator D ε) := by
  sorry

def VI {d : ℕ} (D : Data d) (ε : ℝ) (z : X D) : Prop :=
  z ∈ cone D ∧ ∀ w ∈ K D,
    Integrable (operatorIntegrand D ε w (w - z)) (cellMeasure d) ∧
    0 ≤ ∫ x, operatorIntegrand D ε w (w - z) x ∂cellMeasure d

theorem exists_regularized_vi {d : ℕ} (D : Data d) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : X D, VI D ε z := by
  sorry

-- S4. Two HJB steps: upper bound/finite boundary first, then complementarity.
theorem upper_correction {d : ℕ} (D : Data d)
    (z : X D) (hz : z ∈ cone D) (k : ℝ) (hk : 0 < k) :
    ∃ (w : X D) (h : (Fin d → ℝ) → ℝ),
      value D w =ᵐ[cellMeasure d] value D z ∧
      (∀ i, gradient D w i =ᵐ[cellMeasure d] gradient D z i) ∧
      MemLp h (bdual D) (cellMeasure d) ∧
      MemLp (weight D w) (bdual D) (cellMeasure d) ∧
      ∀ᵐ x ∂cellMeasure d,
        mass D z x ≤ mass D w x ∧
        Hext D.H x (momentum D w x) (mass D w x) = (h x : WithTop ℝ) ∧
        h x + value D z x - D.V x ≤ k ∧
        (mass D w x - mass D z x) * (h x + value D z x - D.V x - k) = 0 := by
  sorry

theorem positive_truncation_admissible {d : ℕ} (D : Data d)
    (z : X D) (hz : z ∈ cone D)
    (hweight : MemLp (weight D z) (bdual D) (cellMeasure d))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : X D, w ∈ K D ∧
      mass D w =ᵐ[cellMeasure d] (fun x => max (mass D z x) δ) ∧
      value D w =ᵐ[cellMeasure d] value D z ∧
      ∀ i, gradient D w i =ᵐ[cellMeasure d] gradient D z i := by
  sorry

theorem hjb_upper_and_weight {d : ℕ} (D : Data d) (ε : ℝ) (hε : 0 ≤ ε)
    (z : X D) (hz : VI D ε z) :
    (∀ᵐ x ∂cellMeasure d, Hext D.H x (momentum D z x) (mass D z x) ≤
      ((D.V x - value D z x : ℝ) : WithTop ℝ)) ∧
    MemLp (weight D z) (bdual D) (cellMeasure d) ∧
    ∃ h : (Fin d → ℝ) → ℝ, MemLp h (bdual D) (cellMeasure d) ∧
      ∀ᵐ x ∂cellMeasure d, Hext D.H x (momentum D z x) (mass D z x) =
        (h x : WithTop ℝ) := by
  sorry

theorem hjb_complementarity {d : ℕ} (D : Data d) (ε : ℝ) (hε : 0 ≤ ε)
    (z : X D) (hz : VI D ε z) :
    IsStrongSolutionHJB D.V D.H (gradient D z) (mass D z) (value D z) := by
  sorry

-- S5. All Sobolev test values, not just smooth tests, for the later energy test.
theorem transport_regularized {d : ℕ} (D : Data d) (ε : ℝ) (hε : 0 ≤ ε)
    (z : X D) (hz : VI D ε z) :
    Integrable (fun x => D.J x (momentum D z x) (mass D z x)) (cellMeasure d) ∧
    ∀ w : X D, Integrable (transportIntegrand D ε z w) (cellMeasure d) ∧
      (∫ x, transportIntegrand D ε z w x ∂cellMeasure d) = 0 := by
  sorry

theorem strong_of_zero_vi {d : ℕ} (D : Data d) (z : X D) (hz : VI D 0 z) :
    IsStrongSolution D.V D.H D.J (gradient D z) (mass D z) (value D z) := by
  sorry

-- S6. A bound independent of epsilon, followed by weak extraction.
theorem uniform_bound {d : ℕ} (D : Data d) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ z : X D, VI D ε z → ‖z‖ ≤ B := by
  sorry

theorem weak_subsequence {d : ℕ} (D : Data d) (z : ℕ → X D)
    (hz : Bornology.IsBounded (Set.range z))
    (hz0 : ∀ n, z n ∈ cone D) :
    ∃ (z₀ : X D) (s : ℕ → ℕ), z₀ ∈ cone D ∧ StrictMono s ∧
      ∀ F : StrongDual ℝ (X D),
        Tendsto (fun n => F (z (s n))) atTop (𝓝 (F z₀)) := by
  sorry

theorem zero_vi_of_weak_limit {d : ℕ} (D : Data d)
    (ε : ℕ → ℝ) (z : ℕ → X D) (z₀ : X D)
    (hε : Tendsto ε atTop (𝓝 0))
    (hz : ∀ n, VI D (ε n) (z n))
    (hweak : ∀ F : StrongDual ℝ (X D),
      Tendsto (fun n => F (z n)) atTop (𝓝 (F z₀))) :
    VI D 0 z₀ := by
  sorry

theorem exists_zero_vi {d : ℕ} (D : Data d) : ∃ z : X D, VI D 0 z := by
  sorry

-- S7. Explicit compatibility with the revised weak-solution test contract.
-- This is optional as a named corollary; the T2 path uses the larger K-domain VI.
def weakIntegrand {d : ℕ} (D : Data d) (z : X D)
    (Dυ : Fin d → (Fin d → ℝ) → ℝ) (μ υ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (-υ x - D.H x (fun i => Dυ i x) (μ x) + D.V x) * (μ x - mass D z x) +
    μ x * (D.DpH x (fun i => Dυ i x) (μ x) ⬝ᵥ fun i => Dυ i x - gradient D z i x) +
    (μ x - 1) * (υ x - value D z x)

theorem weak_test_integrable {d : ℕ} (D : Data d) (z : X D)
    (Dυ : Fin d → (Fin d → ℝ) → ℝ) (μ υ : (Fin d → ℝ) → ℝ)
    (htest : IsWeakSolutionTestPair Dυ μ υ) :
    Integrable (weakIntegrand D z Dυ μ υ) (cellMeasure d) := by
  sorry

theorem weak_of_zero_vi {d : ℕ} (D : Data d) (z : X D) (hz : VI D 0 z) :
    IsWeakSolution D.V D.H D.DpH (gradient D z) (mass D z) (value D z) := by
  sorry

-- S8. Exact public signatures, plus the zero-dimensional port boundary.
theorem exists_strongSolution_congestionGrowth_dim_zero
    (V : (Fin 0 → ℝ) → ℝ)
    (H : (Fin 0 → ℝ) → (Fin 0 → ℝ) → ℝ → ℝ)
    (DpH J : (Fin 0 → ℝ) → (Fin 0 → ℝ) → ℝ → (Fin 0 → ℝ))
    (C α β τ : ℝ)
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J C α β τ)
    (hV : MemLp V (ENNReal.ofReal (betaBar' β)) (volume.restrict (UnitCube 0)))
    (hVPer : IsPeriodic V) :
    ∃ (m u : (Fin 0 → ℝ) → ℝ) (Du : Fin 0 → (Fin 0 → ℝ) → ℝ),
      IsStrongSolution V H J Du m u
        ∧ MemLp m (ENNReal.ofReal (betaBar β)) (volume.restrict (UnitCube 0))
        ∧ MemLp u (ENNReal.ofReal (gammaBar α β)) (volume.restrict (UnitCube 0))
        ∧ (∀ᵐ x ∂(volume.restrict (UnitCube 0)), 0 ≤ m x)
        ∧ (∀ i, HasWeakDerivPer i u (Du i))
        ∧ (∀ i, MemLp (Du i) (ENNReal.ofReal (gammaBar α β)) (volume.restrict (UnitCube 0))) := by
  sorry

theorem exists_strongSolution_congestionGrowth {d : ℕ}
    (V : (Fin d → ℝ) → ℝ)
    (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)
    (DpH J : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (C α β τ : ℝ)
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J C α β τ)
    (hV : MemLp V (ENNReal.ofReal (betaBar' β)) (volume.restrict (UnitCube d)))
    (hVPer : IsPeriodic V) :
    ∃ (m u : (Fin d → ℝ) → ℝ) (Du : Fin d → (Fin d → ℝ) → ℝ),
      IsStrongSolution V H J Du m u
        ∧ MemLp m (ENNReal.ofReal (betaBar β)) (volume.restrict (UnitCube d))
        ∧ MemLp u (ENNReal.ofReal (gammaBar α β)) (volume.restrict (UnitCube d))
        ∧ (∀ᵐ x ∂(volume.restrict (UnitCube d)), 0 ≤ m x)
        ∧ (∀ i, HasWeakDerivPer i u (Du i))
        ∧ (∀ i, MemLp (Du i) (ENNReal.ofReal (gammaBar α β)) (volume.restrict (UnitCube d))) := by
  let D : Data d := ⟨V, H, DpH, J, C, α, β, τ, hmon, hcong, hV, hVPer⟩
  obtain ⟨z, hz⟩ := exists_zero_vi D
  obtain ⟨hm, hu, hDu, hw⟩ := cube_representatives D z
  exact ⟨mass D z, value D z, gradient D z,
    strong_of_zero_vi D z hz, hm, hu, hz.1, hw, hDu⟩

theorem exists_strongSolution_simplePowerGrowth {d : ℕ}
    (V : (Fin d → ℝ) → ℝ)
    (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)
    (DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (C α β : ℝ)
    (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH C α β)
    (hV : MemLp V (ENNReal.ofReal (betaBar' β)) (volume.restrict (UnitCube d)))
    (hVPer : IsPeriodic V) :
    ∃ (m u : (Fin d → ℝ) → ℝ) (Du : Fin d → (Fin d → ℝ) → ℝ),
      IsStrongSolution V H (simpleFlux DpH) Du m u
        ∧ MemLp m (ENNReal.ofReal (betaBar β)) (volume.restrict (UnitCube d))
        ∧ MemLp u (ENNReal.ofReal (gammaBar α β)) (volume.restrict (UnitCube d))
        ∧ (∀ᵐ x ∂(volume.restrict (UnitCube d)), 0 ≤ m x)
        ∧ (∀ i, HasWeakDerivPer i u (Du i))
        ∧ (∀ i, MemLp (Du i) (ENNReal.ofReal (gammaBar α β)) (volume.restrict (UnitCube d))) := by
  exact exists_strongSolution_congestionGrowth V H DpH (simpleFlux DpH)
    (2 * C) α β 0 hmon
    (Papers.FerreiraGomesUcer2025.PilotReprove.power_to_congestion_zero hpow) hV hVPer

end

end FGUT2Roadmap
```

