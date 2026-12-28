# Gomes–Üçer: stage 4 through weak existence

Date: 4 November 2026. Delegated task: `GU-STAGE4-PLAN`. Base/main snapshot:
`1d15f187b2f25b7f5db08123f79368a883a91467`.

This is a plan, not a proof or approval. It gives **25 exact theorem signatures in nine
packets of two to four statements**, including three consumer checks of existing trace results.
All signatures and their complete supporting definition bodies were compiled outside the
repository against the pinned project. Only theorem proofs contain `sorry`. No repository Lean,
challenge, specification, review, ledger, or task record changes are proposed by this commit.

The next paper result is `lem:strong-epsi`. It needs no BV. Prove its two conclusions, the basic
uniform estimates, the alternative lower bounds, and the shifted cross estimate while building
the periodic BV trace/compactness prerequisites in parallel. Then extract a common subsequence,
retain the endpoint defects in Minty's argument, and obtain all of `weak.exists`, including its
conditional fifth bound. General BV maximum calculus and the later recovery theory are not on
this route.

## 1. Sources and actual availability

Paper references below are one-based lines in
[`main.tex`](<literature/papers/GomesUcer2026/main.tex>),
3,879 lines, SHA-256
`892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`.
The dependency sources are
[`GomesUcer2026-graph.md`](../paper_registry/analysis/GomesUcer2026-graph.md),
[the early plan](<~/WorkLocal/lean4mfg/delegated/GU-EARLY-PLAN/docs/GU_EARLY_PLAN.md>),
and [`BV_PLAN.md`](BV_PLAN.md), especially its batches and paper milestones at lines 206–250.
The current `Spec/` definitions and production declarations take precedence over historical
availability comments in those plans.

| Surface | Present at this snapshot | Work still needed |
|---|---|---|
| Cylinder | `Spec/Sobolev/Cylinder.lean`: `cylinderMeasure`, `C1PeriodicTest`, weak derivatives, `Jet`, `SobolevGraph`, derivative maps. | No replacement cylinder model. |
| Traces | `CylinderTrace.IsTimeRepresentative`, `SpatialLp`; `CylinderTraceTheorem.sobolevTimeRep`, `sliceTrace`, `initialTrace`, `terminalTrace`, `ker_terminalTrace`, `sobolev_time_green`. | L1 publication and definition review, plus the negative-part consumer below. |
| Terminal-zero graph | `Cylinder.terminalWeakGraph`, completeness/reflexivity; exact trace characterization in `CylinderTraceTheorem`. | Expose the graph/kernel equivalence on the permitted challenge surface. |
| Euclidean BV | `Spec/BoundedVariation/Basic.lean`: `variation`, `MemBV`, `HasBVGradient`, compactly supported tests. | Measure representation/closure proofs from BV-plan B0 onward. These definitions are not yet a cylinder BV space. |
| Periodic anisotropic BV | No production declaration of the relation used below. | Concrete time-measure/spatial-density relation, averaged traces, Sobolev bridge, compactness. |
| Gomes–Üçer operator | Early G1/G2 are compiled proposals only; no current GU operator or solution declaration exists. | Earlier packets must deliver regularized existence. The schema here spells out the same physical affine VI. |

Searches of the pinned Mathlib confirm the native ingredients used here: `SignedMeasure`,
`toJordanDecomposition.posPart`/`negPart`, `Measure.withDensityᵥ`, `Measure.withDensity`,
`VectorMeasure.Integrable`, vector-measure integration, `Lp`, `MemLp`, `StrongDual`, and
`Filter.liminf`. Use those rather than introducing alternative measure or weak-convergence
objects. The existing early-plan inventory supplies Hölder, Nemytskii, norm-power, reflexivity,
and monotone-VI ingredients. This plan does not assert that BV compactness is already proved.

## 2. Decision L1: recommendation ready for review

**Keep the existing construction and expose its mathematical interface.** In
[`pending_decisions.md`](../pending_decisions.md), L1 explicitly waits for these stage-4 consumers.
It can now be decided without choosing a new Sobolev model:

- Publish `SpatialLp` and `IsTimeRepresentative` as the lightweight definition surface, with
  existence/uniqueness and the already constructed `sobolevTimeRep` exposed through an interface.
  Values are spatial `Lp` classes, continuous in time on `[0,T]`. Uniqueness is on that interval;
  there is no claim about values outside it or arbitrary representatives on null time slices.
- Publish the bounded linear `sliceTrace hT p hs`, with `s` implicit and `hs : s ∈ Icc 0 T`.
  Keep `initialTrace` and `terminalTrace` as its endpoint specializations. Preserve the existing
  scope `1 ≤ p ≤ ∞`; the paper uses `p=γ=αβ′`. Every all-time estimate below uses this trace.
- Use `ker (terminalTrace hT p)` as the public zero-terminal subspace **of `SobolevGraph`**.
  Keep `terminalWeakGraph` as the existing implementation in `Jet`. They are related by the
  `comap` equality in L2 below, not by an ill-typed literal equality of submodules of different
  spaces. Reuse its closedness, completeness, reflexivity, and Poincaré estimates.
- Re-export trace agreement with `c1SobolevGraph`, the terminal affine data space, and temporal
  Green through a dedicated `AnalysisBase.Interface` module. Keep long representative proofs
  in production files; do not copy them into `Spec/`. Expose only an acyclic dependency closure
  that does not import a challenge's own solution.

L1 also enables the missing Sobolev negative-part chain rule L3, with all-slice trace compatibility,
which branch A needs. L1 does **not** authorize replacing BV traces by continuous Sobolev traces:
the limiting function can jump in time. BV time traces have their own averaged interior
characterization below and require the separate BV definition review. No decision or approval
record is changed here. Before implementation, log specification moves under `docs/SPEC_CHANGES.md`
and follow the definition/statement reviews in `plan.md` §7; this does not block completing this plan.

## 3. Deliverable register and order

Each named result is an independent statement/review unit; a packet groups related work.
Three L-packet entries are publication/consumer checks of existing results, not requests to
prove duplicate theorems. The code sections are organized by shared definitions, so this table
is the work order. All unqualified names in a row use its stated proposal namespace.

| Packet | Exact theorem names | Placement and dependencies | Paper correspondence |
|---|---|---|---|
| L (4) | `GUStage4L1.time_representative`, `terminal_kernel`, `negative_part_sobolev`, `time_green` | `AnalysisBase/Sobolev`; L1 exposure. Only the negative-part result is new mathematics. | All-time slices 1679–1698; barrier 1728–1731; Green 1874 and 2084–2095. |
| S (2) | `GUStage4.hj_complementarity`, `regularized_transport` | `Papers/GomesUcer2026`; early G2 and L1. | `lem:strong-epsi`, 1553–1597, exactly its HJ/contact and terminal-zero transport conclusions. |
| E (4) | `GUStage4.basic_estimates`, `lower_bound_A`, `lower_bound_B`, `derivative_estimates` | Same paper; S, early growth/Young estimates, L; A and B can run separately. | Six bounds 1609–1614; alternatives 1711–1857; `prop:Du.bound` 1862–1886; bulk L1 consequence. |
| X (2) | `GUStage4.shifted_terminal_test`, `shifted_cross_estimate` | Same paper, with reusable shift/gluing in Sobolev; E. Prove the test first. | `cross-estimate`, 1889–1947. |
| B (3) | `GUStage4Limit.sobolev_to_anisotropic`, `bv_time_trace_green`, `anisotropic_memBV_cell` | `AnalysisBase/BoundedVariation`; BV-plan B0/B2/B3, current cylinder, L. Parallel to S/E/X. | BV meaning and traces needed at 2047, 2063–2068, 2084–2095. |
| C (3) | `GUStage4Limit.anisotropic_compactness`, `positive_density_of_domination`; `GUStage4.extract_limits` | BV/measure theory plus paper extraction; BV-plan B4, B, E, weak Lp compactness. | Common subsequence and negative time-part control, 2047–2068. |
| M (3) | `GUStage4.regularization_vanishes`; `GUStage4Limit.endpoint_defect_limit`; `GUStage4.minty_limit` | Sobolev/BV limit adapters and paper; C, Green, early operator monotonicity. | `variational-ineq-epsi` through `weak-sol`, 2070–2108. |
| W (2) | `GUStage4Limit.weighted_power_lowerSemicontinuous`; `GUStage4.four_bounds_limit` | `AnalysisBase/Lp`, then paper; X, C. | Two-limit/truncation argument 2110–2125; fourth conclusion at 360. |
| F (2) | `GUStage4.conditional_fifth_bound`, `weak_exists` | Paper; M/W and early G2; density deviation only for the conditional conclusion. | 2127–2141 and complete `weak.exists`, 352–367. |

BV-plan B0→B2→B3 supplies the derivative and slicing foundation; B4 supplies compactness.
The BV trace theorem below groups its existence, norm bound and Green characterization as one
consumer target; its internal proof can reuse B3's finer tasks. Generic Euclidean/lateral B5,
recovery B6, and maximum B7 are not prerequisites of GU weak existence. In particular, the
Sobolev negative-part rule in L3 is much smaller than a general BV maximum rule.

The additional estimates at 1954–2037 are explicitly unused for `weak.exists` (1952). Defer
both rather than making spatial Poincaré–Sobolev endpoints a new prerequisite. Also defer
`weak.is.strong`, time/space deviation assumptions, one-sided BV recovery, maximal value
functions, and uniqueness.

## 4. Mathematical contracts and proof obligations

Use the existing hybrid cylinder, with normalized spatial Haar measure and **unnormalized**
Lebesgue time measure. Require `T>0`, `α,β>1`; set `β′=β/(β−1)` and `γ=αβ′`.
There is no `γ≥2` requirement. The power map at zero is the continuous combined expression
`‖p‖^(γ−2) • p`, already scheduled by the early plan. Native exponents `b,g` and their `Fact`
instances are typing data: the schema fixes them to β and γ, so they impose no further range.

`Data` below packages exactly the early G2 source hypotheses: joint completed-product
measurability; a.e. continuity; actual momentum-gradient evidence; coupled monotonicity;
three power bounds with one structural constant; the normalized potential assumption;
continuous nonnegative `m₀`; and a time-independent periodic C1 lift of `uT`.
No existence, coercivity, estimate, compactness, or convergence assertion is hidden in it.
`Alternative` is **A OR B**: an a.e. upper bound on `H(z,0,0)`, or pointwise positivity of
continuous `m₀`. The optional `DensityDeviation` is precisely 642–647 with the same structural
constant; enlarging that constant when choosing data is the paper's convention.

`Regularized` is a planning-only spelling of the physical affine VI, with nonnegativity,
terminal trace, integrability, and the full test inequality. It does not assume S/E/X.
It is equivalent to the early plan's translated-coordinate formulation: subtract the
`c1SobolevGraph` lift of `uT` and use the exact terminal kernel. Its all-test integrability
is derivable from early mixed-exponent estimates and the trace bound, including for tests
with nonzero terminal trace. These facts must be carried into the eventual solution definition.
`Real.toNNReal` does not erase the nonnegativity constraint; it agrees a.e. with the density
on the admissible cone.

For S, use density variations `m+η`, `m(1±η)`, and value variations `u±φ`. Once a VI is
supplied, the conclusions do not themselves need `ε>0`. For E, first prove the transport
energy identity tested at `u−uT`, then the upper-slice bound from HJ and the canonical time
primitive, then absorb with Young. Each numerical integral is finite from Lβ/Lγ membership,
finite measure, Hölder and trace membership; one must establish those facts before manipulating
Bochner integrals. Branch A needs L3 and the scalar power-map rigidity argument; branch B uses
the positive minimum of continuous `m₀`. They remain separate: B yields an L1 bound, not A's
L-infinity conclusion. Combining positive/negative slice bounds gives bulk L1 control directly,
so a new BV Poincaré–Wirtinger theorem is unnecessary for this proof.

All constants in E/X occur **before** ε and the solution quantifiers, and X's constant also
precedes both shifts. The source's standing convention at 1507 restricts uniform estimates to
`0<ε≤1`; this range is explicit here. X needs `0<δ≤ε≤1`. Glue the shifted value to the shifted
terminal datum before subtracting it. Equality of Sobolev traces prevents a seam jump, and the
initial trace of the resulting test is the shifted time-s slice. The case `s=T` has zero
cylinder measure. Values on the single gluing slice do not matter.

`HasAnisotropicBV` uses a **finite signed time measure**, supported in the open cylinder,
and an integrable spatial gradient satisfying the actual periodic weak-derivative relation.
It is not a definition by boundedness of a sequence. `HasTimeTraces` uses averaged interior
L1 limits, independent of raw endpoint representatives. The Euclidean bridge uses the existing
`MemBV` and `variation`; its direction is deliberate. BV on one open cell alone does not rule
out a spatial seam jump and cannot be taken as a torus BV definition.

C requires a separately weak Lα gradient limit (`α>1`), because bounded BV alone can acquire
singular spatial derivatives. Obtain one common subsequence for m, u, Du, the negative time
part, and the initial trace measure. `Limits` records the exact convergence modes, not a vague
"BV convergence" predicate. The time-measure domination yields the negative Jordan density
by C2 applied to `−τ`; it also rules out a negative singular time part. The positive initial
trace limit only **dominates** the positive Jordan part of the signed initial measure; equality
with the weak limit of positive parts is not assumed.

M retains both defects. For continuous comparison density ρ, the time term tends to

\[
\int_Q ρ\,dτ
+\int_{\mathbb T^d}ρ(T)(u_T-\operatorname{tr}_T u)
+\int_{\mathbb T^d}ρ(0)\operatorname{tr}_0u
-\int_{\mathbb T^d}ρ(0)\,dA.
\]

First prove this for unrestricted smooth densities, then for continuous densities using
uniform approximation and total-variation bounds. **Only then** impose `ρ(0)=m₀`, cancelling
the initial defect against the original boundary term. Since `m₀` is merely continuous,
smooth approximation preserving that exact boundary datum is not a valid shortcut. The terminal
defect remains in the VI. Neither `A=tr₀u dx` nor `tr_Tu=uT` is claimed.
The regularization-vanishing target uses the ε-weighted γ-energy and Hölder, and works even
for fixed Sobolev comparisons; the paper itself only needs smooth comparisons.

W first fixes ε and a shift, then lets δ tend to zero with δ≤ε. The fixed coefficient
`|Duε(·+shift)|^α` belongs to Lβ′. Then truncate the limiting nonnegative density at N,
apply bounded-weight weak lower semicontinuity as ε tends to zero, and use monotone convergence
as N tends to infinity. Each shift is arbitrary and the constant is common; no uncountable
diagonal extraction is needed. The forward-shift expression in `FourBounds` equals the paper's
`∫_s^T m(t−s,x−y)|Du(t,x)|^α` by measure-preserving spatial translation and time substitution.

`FiniteVI` is the **finite-integral subclass** of Definition 328, sufficient for the constructed
solution. The paper allows its first integral in `(-∞,+∞]`; this is not a proposal to replace
that general definition. With m∈Lβ, Du∈Lα and bounded C1 comparison momentum, growth puts
H(test) in Lβ′ and the test flux in Lα′β′⊂Lα′, so the constructed solution's first integral
is finite. All other integrals are explicitly finite. The C1 test convention is the current
D3 global periodic extension model; its correspondence to C1 on the closed cylinder must be
included in the eventual definition audit, not silently replaced by C-infinity tests.

F's fifth bound concerns the positive Jordan part of `−τ + H(z,Du,0) dz`, not the positive
part of an arbitrarily chosen time-derivative function. Use the tangent-Hamiltonian sequence
at the limiting Du, its Lβ′-bounded positive parts, and measure domination. No strong convergence
of Hamiltonians or later time/space-deviation hypothesis is needed. The final theorem chooses
one solution satisfying four bounds and the implication to the fifth for that **same** solution.

## 5. Complete compiled candidates

These are scratch namespaces, not current public declarations. The bodies of every abbreviation,
structure and predicate are supplied so the targets cannot compile by assuming missing mathematics.
Concatenate the four blocks below, move their imports to the front, and retain strict implicit
settings. The theorem names correspond exactly to the deliverable register.

### 5.1 L1 consumers

```lean
import Mathlib
import AnalysisBase.Sobolev.CylinderTraceTheorem

open MeasureTheory Set Filter AnalysisBase.Domains
open AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderTrace
open AnalysisBase.Sobolev.CylinderTraceTheorem
open scoped ENNReal Topology

namespace GUStage4L1
noncomputable section

/-- Existing canonical representative and its uniqueness on the closed time interval. -/
theorem time_representative {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    IsTimeRepresentative (u.1 none) (sobolevTimeRep hT.le u) ∧
      ∀ U : ℝ → SpatialLp d p, IsTimeRepresentative (u.1 none) U →
        EqOn U (sobolevTimeRep hT.le u) (Icc 0 T) := by
  sorry

/-- The zero-terminal space as a submodule of the Sobolev graph. -/
theorem terminal_kernel {d : ℕ} {T : ℝ} (hT : 0 < T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LinearMap.ker (terminalTrace (d := d) hT p).toLinearMap =
      (terminalWeakGraph d T p).comap (weakGraph d T p).subtype := by
  sorry

/-- L3: the negative-part chain rule includes existence and compatibility with every slice. -/
theorem negative_part_sobolev {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    ∃ v : SobolevGraph d T p,
      ((v.1 none : (ℝ × UnitAddTorus (Fin d)) → ℝ) =ᵐ[cylinderMeasure d T]
        fun z => max (-(u.1 none z)) 0) ∧
      (∀ i : Option (Fin d),
        (v.1 (some i) : (ℝ × UnitAddTorus (Fin d)) → ℝ) =ᵐ[cylinderMeasure d T]
          fun z => if u.1 none z < 0 then -(u.1 (some i) z) else 0) ∧
      ∀ s : ℝ, ∀ hs : s ∈ Icc 0 T,
        (fun x => sliceTrace hT p hs v x) =ᵐ[torusMeasure d]
          fun x => max (-(sliceTrace hT p hs u x)) 0 := by
  sorry

/-- Existing Green formula; the initial-face sign is negative. -/
theorem time_green {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1]
    (u : SobolevGraph d T p) (v : SobolevGraph d T q) :
    (∫ z, u.1 none z * v.1 (some none) z ∂cylinderMeasure d T) +
      (∫ z, u.1 (some none) z * v.1 none z ∂cylinderMeasure d T) =
      (∫ x, terminalTrace hT p u x * terminalTrace hT q v x ∂torusMeasure d) -
        ∫ x, initialTrace hT p u x * initialTrace hT q v x ∂torusMeasure d := by
  sorry

end
end GUStage4L1
```

### 5.2 Standing data, regularized equations, estimates and shifts

```lean
import Mathlib
import AnalysisBase.Sobolev.CylinderTraceTheorem
import AnalysisBase.Spec.BoundedVariation.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace GUStage4
noncomputable section

abbrev Q (d : ℕ) := ℝ × UnitAddTorus (Fin d)
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def bp (β : ℝ) : ℝ := β / (β - 1)
def gamma (α β : ℝ) : ℝ := α * bp β

def val {d : ℕ} {T : ℝ} {g : ℝ≥0∞} [Fact (1 ≤ g)]
    (u : SobolevGraph d T g) : Q d → ℝ := u.1 none

def dt {d : ℕ} {T : ℝ} {g : ℝ≥0∞} [Fact (1 ≤ g)]
    (u : SobolevGraph d T g) : Q d → ℝ := u.1 (some none)

def dx {d : ℕ} {T : ℝ} {g : ℝ≥0∞} [Fact (1 ≤ g)]
    (u : SobolevGraph d T g) (z : Q d) : E d :=
  WithLp.toLp 2 (fun i => u.1 (some (some i)) z)

/-- Explicit standing data, with no operator or existence result as a field. -/
structure Data (d : ℕ) (T α β : ℝ) (b g : ℝ≥0∞) where
  hT : 0 < T
  hα : 1 < α
  hβ : 1 < β
  hb : b = ENNReal.ofReal β
  hg : g = ENNReal.ofReal (gamma α β)
  C : ℝ
  hC : 0 < C
  H : Q d → E d → ℝ≥0 → ℝ
  G : Q d → E d → ℝ≥0 → E d
  measurable_H : AEStronglyMeasurable
    (fun z : Q d × (E d × ℝ≥0) => H z.1 z.2.1 z.2.2)
    ((cylinderMeasure d T).prod ((volume : Measure (E d)).prod
      (Measure.comap (fun m : ℝ≥0 => (m : ℝ)) volume)))
  continuous_HG : ∀ᵐ z ∂cylinderMeasure d T,
    Continuous (fun pm : E d × ℝ≥0 => H z pm.1 pm.2) ∧
    Continuous (fun pm : E d × ℝ≥0 => G z pm.1 pm.2)
  gradient_H : ∀ᵐ z ∂cylinderMeasure d T, ∀ p m,
    HasGradientAt (fun q => H z q m) (G z p m) p
  monotone_HG : ∀ᵐ z ∂cylinderMeasure d T, ∀ p₁ p₂ (m₁ m₂ : ℝ≥0),
    0 ≤ (-H z p₁ m₁ + H z p₂ m₂) * ((m₁ : ℝ) - m₂) +
      inner ℝ ((m₁ : ℝ) • G z p₁ m₁ - (m₂ : ℝ) • G z p₂ m₂) (p₁ - p₂)
  V : Q d → ℝ
  potential : MemLp V (ENNReal.ofReal (bp β)) (cylinderMeasure d T)
  potential_one : ∀ᵐ z ∂cylinderMeasure d T, 1 ≤ V z
  potential_bound : (∫ z, V z ^ bp β ∂cylinderMeasure d T) ≤ C
  growth : ∀ᵐ z ∂cylinderMeasure d T, ∀ p (m : ℝ≥0),
    H z 0 m ≤ -((m : ℝ) ^ (β - 1)) / C + C * V z ∧
    ‖G z p m‖ ≤ C * (‖p‖ ^ (α - 1) +
      (m : ℝ) ^ (((α - 1) / α) * (β - 1)) + V z ^ ((α - 1) / α)) ∧
    ‖p‖ ^ α / C - C * ((m : ℝ) ^ (β - 1) + V z) ≤ H z p m
  m₀ : UnitAddTorus (Fin d) → ℝ
  m₀_continuous : Continuous m₀
  m₀_nonnegative : ∀ x, 0 ≤ m₀ x
  uT : C1PeriodicTest d
  uT_timeIndependent : ∀ t x, uT (t, x) = uT (0, x)

def Alternative {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} (D : Data d T α β b g) : Prop :=
  (∃ c : ℝ, ∀ᵐ z ∂cylinderMeasure d T, D.H z 0 0 ≤ c) ∨
    (∀ x, 0 < D.m₀ x)

def DensityDeviation {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    (D : Data d T α β b g) : Prop :=
  ∀ᵐ z ∂cylinderMeasure d T, ∀ p (m : ℝ≥0),
    |D.H z p m - D.H z p 0| ≤ D.C *
      (‖p‖ ^ (α * ((β - 1) / β)) + (m : ℝ) ^ (β - 1) + D.V z)

def terminalValue {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    (D : Data d T α β b g) (x : UnitAddTorus (Fin d)) : ℝ := D.uT.toCylinder (T, x)

def hj {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ g)]
    (D : Data d T α β b g) (m : CylinderLp d T b) (u : SobolevGraph d T g)
    (z : Q d) : ℝ := dt u z - D.H z (dx u z) (Real.toNNReal (m z))

def transport {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ g)]
    (D : Data d T α β b g) (m : CylinderLp d T b) (u φ : SobolevGraph d T g)
    (z : Q d) : ℝ :=
  m z * (-dt φ z + inner ℝ (D.G z (dx u z) (Real.toNNReal (m z))) (dx φ z))

def regularizer {d : ℕ} {T : ℝ} {g : ℝ≥0∞} [Fact (1 ≤ g)]
    (γ : ℝ) (u φ : SobolevGraph d T g) (z : Q d) : ℝ :=
  inner ℝ (‖dx u z‖ ^ (γ - 2) • dx u z) (dx φ z) +
    |dt u z| ^ (γ - 2) * dt u z * dt φ z

def boundary {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ g)]
    (D : Data d T α β b g) (φ : SobolevGraph d T g) : ℝ :=
  ∫ x, D.m₀ x * initialTrace D.hT g φ x ∂torusMeasure d

def form {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ g)]
    (D : Data d T α β b g) (ε : ℝ) (m : CylinderLp d T b)
    (u : SobolevGraph d T g) (η : CylinderLp d T b) (φ : SobolevGraph d T g) : ℝ :=
  (∫ z, hj D m u z * η z ∂cylinderMeasure d T) +
    (∫ z, transport D m u φ z ∂cylinderMeasure d T) - boundary D φ +
    ε * ∫ z, regularizer (gamma α β) u φ z ∂cylinderMeasure d T

/-- Physical affine VI, with integrability independent of totalized integrals. -/
def Regularized {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g)
    (ε : ℝ) (m : CylinderLp d T b) (u : SobolevGraph d T g) : Prop :=
  0 ≤ m ∧
  (∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g u x = terminalValue D x) ∧
  (∀ (η : CylinderLp d T b) (φ : SobolevGraph d T g),
    Integrable (fun z => hj D m u z * η z) (cylinderMeasure d T) ∧
    Integrable (transport D m u φ) (cylinderMeasure d T) ∧
    Integrable (regularizer (gamma α β) u φ) (cylinderMeasure d T) ∧
    Integrable (fun x => D.m₀ x * initialTrace D.hT g φ x) (torusMeasure d)) ∧
  ∀ (μ : CylinderLp d T b) (v : SobolevGraph d T g), 0 ≤ μ →
    (∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g v x = terminalValue D x) →
    0 ≤ form D ε m u (μ - m) (v - u)

/-- S1: the HJ inequality and contact equality, including vacuum. -/
theorem hj_complementarity {d : ℕ} {T α β ε : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g)
    {m : CylinderLp d T b} {u : SobolevGraph d T g} (h : Regularized D ε m u) :
    ∀ᵐ z ∂cylinderMeasure d T,
      0 ≤ hj D m u z ∧ m z * hj D m u z = 0 ∧ (0 < m z → hj D m u z = 0) := by
  sorry

/-- S2: all terminal-zero Sobolev tests, not just smooth tests. -/
theorem regularized_transport {d : ℕ} {T α β ε : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g)
    {m : CylinderLp d T b} {u : SobolevGraph d T g} (h : Regularized D ε m u)
    (φ : SobolevGraph d T g) (hφ : terminalTrace D.hT g φ = 0) :
    (∫ z, transport D m u φ z ∂cylinderMeasure d T) +
      ε * (∫ z, regularizer (gamma α β) u φ z ∂cylinderMeasure d T) = boundary D φ := by
  sorry

/-- E1: six estimates, with one constant for every solution and 0 < ε ≤ 1. -/
theorem basic_estimates {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ x, D.m₀ x * max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d) ≤ C ∧
        (∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, (m z) ^ β ∂cylinderMeasure d T) ≤ C ∧
        ε * (∫ z, ‖dx u z‖ ^ gamma α β + |dt u z| ^ gamma α β
          ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, (max (-dt u z) 0) ^ bp β ∂cylinderMeasure d T) ≤ C ∧
        ∀ s : ℝ, ∀ hs : s ∈ Icc 0 T,
          (∫ x, (max (sliceTrace D.hT g hs u x) 0) ^ bp β ∂torusMeasure d) ≤ C := by
  sorry

/-- E2: branch A gives a lower bound at every spatial-Lp slice. -/
theorem lower_bound_A {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g)
    (hA : ∃ c : ℝ, ∀ᵐ z ∂cylinderMeasure d T, D.H z 0 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        ∀ s : ℝ, ∀ hs : s ∈ Icc 0 T,
          ∀ᵐ x ∂torusMeasure d, max (-(sliceTrace D.hT g hs u x)) 0 ≤ C := by
  sorry

/-- E3: branch B gives an all-time L1 bound; it does not claim L-infinity. -/
theorem lower_bound_B {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g)
    (hB : ∀ x, 0 < D.m₀ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        ∀ s : ℝ, ∀ hs : s ∈ Icc 0 T,
          (∫ x, max (-(sliceTrace D.hT g hs u x)) 0 ∂torusMeasure d) ≤ C := by
  sorry

/-- E4: the compactness bounds include the bulk value L1 norm. -/
theorem derivative_estimates {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g) (hAB : Alternative D) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ z, max (dt u z) 0 ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, ‖dx u z‖ ^ α ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, |val u z| ∂cylinderMeasure d T) ≤ C := by
  sorry

/-- X1: ordered regularizations, arbitrary space shift and forward time shift. -/
theorem shifted_cross_estimate {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g) (hAB : Alternative D) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε δ : ℝ, 0 < δ → δ ≤ ε → ε ≤ 1 →
      ∀ (mδ mε : CylinderLp d T b) (uδ uε : SobolevGraph d T g),
        Regularized D δ mδ uδ → Regularized D ε mε uε →
        ∀ s ∈ Icc 0 T, ∀ y : UnitAddTorus (Fin d),
          Integrable (fun z => mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α)
            (cylinderMeasure d (T - s)) ∧
          (∫ z, mδ z * ‖dx uε (z.1 + s, z.2 + y)‖ ^ α
            ∂cylinderMeasure d (T - s)) ≤ C := by
  sorry

/-- X2: constant terminal extension creates no seam jump and gives a valid test. -/
theorem shifted_terminal_test {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g)
    (u : SobolevGraph d T g)
    (hu : ∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g u x = terminalValue D x)
    (s : ℝ) (hs : s ∈ Icc 0 T) (y : UnitAddTorus (Fin d)) :
    ∃ w : SobolevGraph d T g, terminalTrace D.hT g w = 0 ∧
      (∀ᵐ z ∂cylinderMeasure d T,
        val w z = if z.1 < T - s then val u (z.1 + s, z.2 + y) - terminalValue D (z.2 + y)
          else 0) ∧
      (∀ᵐ z ∂cylinderMeasure d (T - s),
        dt w z = dt u (z.1 + s, z.2 + y) ∧
        dx w z = dx u (z.1 + s, z.2 + y) -
          WithLp.toLp 2 (fun i => D.uT.spaceDeriv i (z.1, z.2 + y))) ∧
      ∀ᵐ x ∂torusMeasure d,
        initialTrace D.hT g w x = sliceTrace D.hT g hs u (x + y) - terminalValue D (x + y) := by
  sorry

/-- R1: regularization disappears against each fixed Sobolev comparison. -/
theorem regularization_vanishes {d : ℕ} {T : ℝ} {g : ℝ≥0∞}
    [Fact (1 ≤ g)] {γ C : ℝ} (hγ : 1 < γ) (hg : g = ENNReal.ofReal γ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (u : ℕ → SobolevGraph d T g)
    (hu : ∀ n, ε n * (∫ z, ‖dx (u n) z‖ ^ γ + |dt (u n) z| ^ γ
      ∂cylinderMeasure d T) ≤ C) (v : SobolevGraph d T g) :
    Tendsto (fun n => ε n * ∫ z, regularizer γ v (v - u n) z ∂cylinderMeasure d T)
      atTop (𝓝 0) := by
  sorry

end
end GUStage4
```

### 5.3 Cylinder BV, traces and limit calculus

```lean
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.Sobolev.CylinderTraceTheorem

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace GUStage4Limit
noncomputable section

abbrev Space (d : ℕ) := UnitAddTorus (Fin d)
abbrev Q (d : ℕ) := ℝ × Space d
abbrev Momentum (d : ℕ) := EuclideanSpace ℝ (Fin d)

def openQ (d : ℕ) (T : ℝ) : Set (Q d) := Ioo 0 T ×ˢ univ
def closedQ (d : ℕ) (T : ℝ) : Set (Q d) := Icc 0 T ×ˢ univ

/-- Planning-only cylinder BV relation with an ac spatial gradient and full time measure. -/
def HasAnisotropicBV {d : ℕ} (T : ℝ) (u : Q d → ℝ)
    (g : Q d → Momentum d) (τ : SignedMeasure (Q d)) : Prop :=
  0 < T ∧ Integrable u (cylinderMeasure d T) ∧
    Integrable g (cylinderMeasure d T) ∧ τ.variation (openQ d T)ᶜ = 0 ∧
    (∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      τ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•τ) =
        -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T)) ∧
    ∀ i : Fin d, HasWeakSpaceDeriv (T := T) i u (fun z => g z i)

/-- Averaged interior traces, independent of modifications on null time slices. -/
def HasTimeTraces {d : ℕ} (T : ℝ) (u : Q d → ℝ)
    (a b : Space d → ℝ) : Prop :=
  0 < T ∧ Integrable u (cylinderMeasure d T) ∧
    Integrable a (torusMeasure d) ∧ Integrable b (torusMeasure d) ∧
    Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo 0 r, ∫ x, |u (t, x) - a x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo (T - r) T, ∫ x, |u (t, x) - b x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0)

def testGradient {d : ℕ} (φ : C1PeriodicTest d) (z : Q d) : Momentum d :=
  WithLp.toLp 2 (fun i => φ.spaceDeriv i z)

/-- Finite-integral subclass of the paper VI definition, suitable for the constructed limit. -/
def FiniteVI {d : ℕ} (T : ℝ)
    (H : Q d → Momentum d → ℝ≥0 → ℝ)
    (G : Q d → Momentum d → ℝ≥0 → Momentum d)
    (m₀ uT : Space d → ℝ) (m u : Q d → ℝ) (g : Q d → Momentum d)
    (τ : SignedMeasure (Q d)) (a b : Space d → ℝ) : Prop :=
  Integrable m (cylinderMeasure d T) ∧
    (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) ∧
    HasAnisotropicBV T u g τ ∧ HasTimeTraces T u a b ∧
    ∀ (ρ : Q d → ℝ) (φ : C1PeriodicTest d),
      ContinuousOn ρ (closedQ d T) →
      (∀ z ∈ closedQ d T, 0 ≤ ρ z) →
      (∀ x, ρ (0, x) = m₀ x) →
      (∀ x, φ.toCylinder (T, x) = uT x) →
      let F := fun z => (ρ z - m z) *
          (φ.timeDeriv z - H z (testGradient φ z) (Real.toNNReal (ρ z))) +
        ρ z * inner ℝ (G z (testGradient φ z) (Real.toNNReal (ρ z)))
          (testGradient φ z - g z)
      Integrable F (cylinderMeasure d T) ∧ τ.Integrable ρ ∧
      Integrable (fun z => ρ z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      Integrable (fun x => m₀ x * (φ.toCylinder (0, x) - a x)) (torusMeasure d) ∧
      Integrable (fun x => ρ (T, x) * (uT x - b x)) (torusMeasure d) ∧
      0 ≤ (∫ z, F z ∂cylinderMeasure d T) + (∫ᵛ z, ρ z ∂•τ) -
        (∫ z, ρ z * φ.timeDeriv z ∂cylinderMeasure d T) -
        (∫ x, m₀ x * (φ.toCylinder (0, x) - a x) ∂torusMeasure d) +
        (∫ x, ρ (T, x) * (uT x - b x) ∂torusMeasure d)

/-- All four bounds in weak.exists, with exact negative-part and shift quantifiers. -/
def FourBounds {d : ℕ} (T α β : ℝ) (m : Q d → ℝ)
    (g : Q d → Momentum d) (τ : SignedMeasure (Q d)) : Prop :=
  MemLp m (ENNReal.ofReal β) (cylinderMeasure d T) ∧
    MemLp g (ENNReal.ofReal α) (cylinderMeasure d T) ∧
    (∃ n : Q d → ℝ, (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ n z) ∧
      MemLp n (ENNReal.ofReal (β / (β - 1))) (cylinderMeasure d T) ∧
      τ.toJordanDecomposition.negPart =
        (cylinderMeasure d T).withDensity (fun z => ENNReal.ofReal (n z))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ y : Space d,
      Integrable (fun z => m z * ‖g (z.1 + s, z.2 + y)‖ ^ α)
        (cylinderMeasure d (T - s)) ∧
      (∫ z, m z * ‖g (z.1 + s, z.2 + y)‖ ^ α
        ∂cylinderMeasure d (T - s)) ≤ C

/-- The fifth bound uses the positive part of a signed measure, including singular time mass. -/
def FifthBound {d : ℕ} (T β : ℝ)
    (H : Q d → Momentum d → ℝ≥0 → ℝ) (g : Q d → Momentum d)
    (τ : SignedMeasure (Q d)) : Prop :=
  Integrable (fun z => H z (g z) 0) (cylinderMeasure d T) ∧
    ∃ h : Q d → ℝ, (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ h z) ∧
      MemLp h (ENNReal.ofReal (β / (β - 1))) (cylinderMeasure d T) ∧
      (-τ + (cylinderMeasure d T).withDensityᵥ
        (fun z => H z (g z) 0)).toJordanDecomposition.posPart =
        (cylinderMeasure d T).withDensity (fun z => ENNReal.ofReal (h z))

/-- The existing Sobolev graph embeds into BV with the same native Sobolev traces. -/
theorem sobolev_to_anisotropic {d : ℕ} {T : ℝ} (hT : 0 < T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    HasAnisotropicBV T (u.1 none)
      (fun z => WithLp.toLp 2 (fun i => u.1 (some (some i)) z))
      ((cylinderMeasure d T).withDensityᵥ (u.1 (some none))) ∧
    HasTimeTraces T (u.1 none) (initialTrace hT p u) (terminalTrace hT p u) := by
  sorry

/-- Interior BV traces exist, are bounded, and satisfy the full signed time Green formula. -/
theorem bv_time_trace_green {d : ℕ} {T : ℝ} (u : Q d → ℝ)
    (g : Q d → Momentum d) (τ : SignedMeasure (Q d))
    (hBV : HasAnisotropicBV T u g τ) :
    ∃ a b : Space d → ℝ, HasTimeTraces T u a b ∧
      (∫ x, |a x| ∂torusMeasure d) + (∫ x, |b x| ∂torusMeasure d) ≤
        (2 / T) * (∫ z, |u z| ∂cylinderMeasure d T) +
          2 * (τ.variation univ).toReal ∧
      ∀ φ : C1PeriodicTest d,
        τ.Integrable φ.toCylinder ∧
        Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
        Integrable (fun x => b x * φ.toCylinder (T, x)) (torusMeasure d) ∧
        Integrable (fun x => a x * φ.toCylinder (0, x)) (torusMeasure d) ∧
        (∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T) +
          (∫ᵛ z, φ.toCylinder z ∂•τ) =
            (∫ x, b x * φ.toCylinder (T, x) ∂torusMeasure d) -
              (∫ x, a x * φ.toCylinder (0, x) ∂torusMeasure d) := by
  sorry

/-- A chart interior in one spatial fundamental cell; its boundary is not periodically glued. -/
def euclideanCylinderCell (d : ℕ) (T : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {z | z 0 ∈ Ioo 0 T ∧ ∀ i : Fin d, z i.succ ∈ Ioo 0 1}

def cellLift {d : ℕ} (u : Q d → ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  u (z 0, torusQuotient d (WithLp.toLp 2 (fun i : Fin d => z i.succ)))

/-- The anisotropic relation implies the actual Euclidean MemBV on the open cell.
This is one-way: cellwise BV alone does not exclude a spatial seam jump on the torus. -/
theorem anisotropic_memBV_cell {d : ℕ} {T : ℝ} (u : Q d → ℝ)
    (g : Q d → Momentum d) (τ : SignedMeasure (Q d))
    (hBV : HasAnisotropicBV T u g τ) :
    AnalysisBase.BoundedVariation.MemBV (euclideanCylinderCell d T) (cellLift u) ∧
      AnalysisBase.BoundedVariation.variation (euclideanCylinderCell d T) (cellLift u) ≤
        τ.variation univ +
          ENNReal.ofReal (∫ z, ‖g z‖ ∂cylinderMeasure d T) := by
  sorry

/-- Cylinder compactness retains the separately weak Lp spatial gradient. -/
theorem anisotropic_compactness {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hpfin : p < ⊤)
    (u : ℕ → Q d → ℝ) (g : ℕ → Lp (Momentum d) p (cylinderMeasure d T))
    (τ : ℕ → SignedMeasure (Q d))
    (hBV : ∀ n, HasAnisotropicBV T (u n) (g n) (τ n))
    (hbound : ∃ C : ℝ, ∀ n,
      (∫ z, |u n z| ∂cylinderMeasure d T) + ‖g n‖ +
        ((τ n).variation univ).toReal ≤ C) :
    ∃ (k : ℕ → ℕ) (v : Q d → ℝ)
        (h : Lp (Momentum d) p (cylinderMeasure d T))
        (σ : SignedMeasure (Q d)),
      StrictMono k ∧ HasAnisotropicBV T v h σ ∧
      Tendsto (fun n => ∫ z, |u (k n) z - v z| ∂cylinderMeasure d T) atTop (𝓝 0) ∧
      (∀ ℓ : StrongDual ℝ (Lp (Momentum d) p (cylinderMeasure d T)),
        Tendsto (fun n => ℓ (g (k n))) atTop (𝓝 (ℓ h))) ∧
      ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
        Tendsto (fun n => ∫ᵛ z, φ.toCylinder z ∂•τ (k n)) atTop
          (𝓝 (∫ᵛ z, φ.toCylinder z ∂•σ)) := by
  sorry

/-- Domination by an Lp density implies the positive Jordan part has an Lp density. -/
theorem positive_density_of_domination {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (σ : SignedMeasure Ω) (f : Ω → ℝ)
    (hf : MemLp f p μ) (hnonneg : ∀ᵐ z ∂μ, 0 ≤ f z)
    (hdom : σ ≤ μ.withDensityᵥ f) :
    ∃ h : Ω → ℝ, (∀ᵐ z ∂μ, 0 ≤ h z ∧ h z ≤ f z) ∧ MemLp h p μ ∧
      σ.toJordanDecomposition.posPart = μ.withDensity (fun z => ENNReal.ofReal (h z)) := by
  sorry

/-- Continuous density tests see endpoint defects; they cannot be discarded before cancellation. -/
theorem endpoint_defect_limit {d : ℕ} {T : ℝ}
    (u : ℕ → Q d → ℝ) (g : ℕ → Q d → Momentum d)
    (τ : ℕ → SignedMeasure (Q d)) (a : ℕ → Space d → ℝ)
    (bT : Space d → ℝ) (v : Q d → ℝ) (h : Q d → Momentum d)
    (σ : SignedMeasure (Q d)) (a₀ b : Space d → ℝ)
    (A : SignedMeasure (Space d))
    (hBV : ∀ n, HasAnisotropicBV T (u n) (g n) (τ n))
    (htr : ∀ n, HasTimeTraces T (u n) (a n) bT)
    (hv : HasAnisotropicBV T v h σ) (hvtr : HasTimeTraces T v a₀ b)
    (hL1 : Tendsto (fun n => ∫ z, |u n z - v z| ∂cylinderMeasure d T)
      atTop (𝓝 0))
    (hA : ∀ ψ : C(Space d, ℝ),
      Tendsto (fun n => ∫ x, ψ x * a n x ∂torusMeasure d) atTop
        (𝓝 (∫ᵛ x, ψ x ∂•A)))
    (hbound : ∃ C : ℝ, ∀ n, ((τ n).variation univ).toReal +
      (∫ x, |a n x| ∂torusMeasure d) ≤ C)
    (ρ : Q d → ℝ) (hρ : ContinuousOn ρ (closedQ d T)) :
    (∀ n, (τ n).Integrable ρ) ∧ σ.Integrable ρ ∧
      A.Integrable (fun x => ρ (0, x)) ∧
      Tendsto (fun n => ∫ᵛ z, ρ z ∂•τ n) atTop
        (𝓝 ((∫ᵛ z, ρ z ∂•σ) +
          (∫ x, ρ (T, x) * (bT x - b x) ∂torusMeasure d) +
          (∫ x, ρ (0, x) * a₀ x ∂torusMeasure d) -
          (∫ᵛ x, ρ (0, x) ∂•A))) := by
  sorry

/-- Bounded nonnegative weights preserve weak lower semicontinuity of power energy. -/
theorem weighted_power_lowerSemicontinuous {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} {α : ℝ}
    (hα : 1 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p = ENNReal.ofReal α)
    (g : ℕ → Lp (Momentum d) p μ) (v : Lp (Momentum d) p μ)
    (hweak : ∀ ℓ : StrongDual ℝ (Lp (Momentum d) p μ),
      Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ v)))
    (w : Ω → ℝ) (hw : MemLp w ⊤ μ) (hnonneg : ∀ᵐ z ∂μ, 0 ≤ w z) :
    Integrable (fun z => w z * ‖v z‖ ^ α) μ ∧
      (∀ n, Integrable (fun z => w z * ‖g n z‖ ^ α) μ) ∧
      (∫⁻ z, ENNReal.ofReal (w z * ‖v z‖ ^ α) ∂μ) ≤
        Filter.liminf (fun n => ∫⁻ z, ENNReal.ofReal (w z * ‖g n z‖ ^ α) ∂μ) atTop := by
  sorry

end
end GUStage4Limit
```

### 5.4 Common extraction, Minty and the complete existence statement

```lean
namespace GUStage4
noncomputable section
open GUStage4Limit (HasAnisotropicBV HasTimeTraces FiniteVI FourBounds FifthBound)

/-- One common subsequence, with explicit topologies and separate endpoint measure. -/
structure Limits {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g)
    (mn : ℕ → CylinderLp d T b) (un : ℕ → SobolevGraph d T g) where
  k : ℕ → ℕ
  strict : StrictMono k
  m : CylinderLp d T b
  m_nonnegative : 0 ≤ m
  u : Q d → ℝ
  grad : Q d → E d
  grad_mem : MemLp grad (ENNReal.ofReal α) (cylinderMeasure d T)
  τ : SignedMeasure (Q d)
  bv : HasAnisotropicBV T u grad τ
  a : UnitAddTorus (Fin d) → ℝ
  bT : UnitAddTorus (Fin d) → ℝ
  traces : HasTimeTraces T u a bT
  bulk : Tendsto (fun n => ∫ z, |val (un (k n)) z - u z| ∂cylinderMeasure d T)
    atTop (𝓝 0)
  mass_weak : ∀ f : Q d → ℝ, MemLp f (ENNReal.ofReal (bp β)) (cylinderMeasure d T) →
    Tendsto (fun n => ∫ z, mn (k n) z * f z ∂cylinderMeasure d T) atTop
      (𝓝 (∫ z, m z * f z ∂cylinderMeasure d T))
  gradient_weak : ∀ f : Q d → E d,
    MemLp f (ENNReal.ofReal (α / (α - 1))) (cylinderMeasure d T) →
    Tendsto (fun n => ∫ z, inner ℝ (dx (un (k n)) z) (f z) ∂cylinderMeasure d T)
      atTop (𝓝 (∫ z, inner ℝ (grad z) (f z) ∂cylinderMeasure d T))
  negative_time : Q d → ℝ
  negative_nonnegative : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ negative_time z
  negative_mem : MemLp negative_time (ENNReal.ofReal (bp β)) (cylinderMeasure d T)
  negative_weak : ∀ f : Q d → ℝ, MemLp f b (cylinderMeasure d T) →
    Tendsto (fun n => ∫ z, max (-dt (un (k n)) z) 0 * f z ∂cylinderMeasure d T)
      atTop (𝓝 (∫ z, negative_time z * f z ∂cylinderMeasure d T))
  time_domination : 0 ≤ τ + (cylinderMeasure d T).withDensityᵥ negative_time
  initial : SignedMeasure (UnitAddTorus (Fin d))
  initial_weak : ∀ ψ : C(UnitAddTorus (Fin d), ℝ),
    Tendsto (fun n => ∫ x, ψ x * initialTrace D.hT g (un (k n)) x ∂torusMeasure d)
      atTop (𝓝 (∫ᵛ x, ψ x ∂•initial))
  initial_positive : ∃ p : UnitAddTorus (Fin d) → ℝ,
    (∀ᵐ x ∂torusMeasure d, 0 ≤ p x) ∧ MemLp p (ENNReal.ofReal (bp β)) (torusMeasure d) ∧
    initial.toJordanDecomposition.posPart ≤ (torusMeasure d).withDensity
      (fun x => ENNReal.ofReal (p x))

/-- C3: simultaneous extraction; no equality of limiting endpoint traces is imposed. -/
theorem extract_limits {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g) (hAB : Alternative D)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    (m : ℕ → CylinderLp d T b) (u : ℕ → SobolevGraph d T g)
    (hsol : ∀ n, Regularized D (ε n) (m n) (u n)) :
    Nonempty (Limits D m u) := by
  sorry

/-- M3: Minty limit with the full terminal correction and continuous density tests. -/
theorem minty_limit {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g) (hAB : Alternative D)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    (m : ℕ → CylinderLp d T b) (u : ℕ → SobolevGraph d T g)
    (hsol : ∀ n, Regularized D (ε n) (m n) (u n)) (L : Limits D m u) :
    FiniteVI T D.H D.G D.m₀ (terminalValue D) L.m L.u L.grad L.τ L.a L.bT := by
  sorry

/-- W2: the ordered two-limit argument supplies the all-shift estimate. -/
theorem four_bounds_limit {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g) (hAB : Alternative D)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    (m : ℕ → CylinderLp d T b) (u : ℕ → SobolevGraph d T g)
    (hsol : ∀ n, Regularized D (ε n) (m n) (u n)) (L : Limits D m u) :
    FourBounds T α β L.m L.grad L.τ := by
  sorry

/-- F1: the extra density-deviation assumption gives the fifth bound on this same limit. -/
theorem conditional_fifth_bound {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g)
    (hAB : Alternative D) (hdev : DensityDeviation D)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    (m : ℕ → CylinderLp d T b) (u : ℕ → SobolevGraph d T g)
    (hsol : ∀ n, Regularized D (ε n) (m n) (u n)) (L : Limits D m u) :
    FifthBound T β D.H L.grad L.τ := by
  sorry

/-- F2: complete weak.exists, with its conditional fifth bound on the chosen solution. -/
theorem weak_exists {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}
    [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g) (hAB : Alternative D) :
    ∃ (m u : Q d → ℝ) (grad : Q d → E d) (τ : SignedMeasure (Q d))
        (a bT : UnitAddTorus (Fin d) → ℝ),
      FiniteVI T D.H D.G D.m₀ (terminalValue D) m u grad τ a bT ∧
      FourBounds T α β m grad τ ∧
      (DensityDeviation D → FifthBound T β D.H grad τ) := by
  sorry

end
end GUStage4
```

## 6. Notes for the author and statement reviewer

These are neutral observations, not recorded refutations or fidelity verdicts.

1. **Possible missing additive constant (1936, 1942–1944).** The crude shifted bound ends
   with `+C`. After Young absorption, the next displayed bound omits it. The derivation appears
   to retain an additive constant unless another absorption step is intended. Keep `+C` in the
   formal intermediate inequality; the final uniform cross estimate is unchanged.
2. **Endpoint approximation detail (2097).** The extension from C1 to continuous densities
   needs a uniform total-variation bound. It must occur before requiring the exact initial
   datum, since `m₀` is only continuous. The source's order is suitable; the missing formal
   approximation argument is scheduled in M2.
3. **The conditional conclusion matters (401).** The statement that the chosen density has
   nonempty `𝒰(m)` also uses the fifth bound in its definition. The four unconditional bounds
   of `weak.exists` alone do not provide that conclusion; the density-deviation hypothesis
   supplying the fifth bound must be carried into that inference. The graph already flags this.
4. **Signed measure notation (2060–2061, 2140–2141).** Positive and negative parts here are
   Jordan parts of derivative/residual measures. The definitions above make this explicit and
   do not silently drop singular mass. This is consistent with the paper's notation convention.
5. **No defect found in `lem:strong-epsi`.** Its HJ sign, contact set, and transport boundary
   sign agree with the VI. The `ε≤1` restriction in uniform statements is already supplied by
   the standing convention at 1507, not a proposed strengthening of the paper.

Two source-document discrepancies do not require mathematical changes: the graph's
`transport-epsi-on.one.side` description refers to a positive-density set where the source uses
`{φ<0}`, and `Cylinder.lean` has an old comment describing the terminal-kernel equivalence as
unproved although `CylinderTraceTheorem.lean` proves it. Neither source is edited by this task.

The read sources contain recommendations for future work, including the BV plan's instruction
not to postpone the Euclidean/lateral branch. Those are planning data outside this packet's
write scope, not authority to launch that work. No such out-of-scope action was taken.

## 7. Validation and handoff

The Lean pin is `v4.35.0`, compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib is `v4.35.0`, revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Scratch work is in
`/private/tmp/GU-STAGE4-PLAN-20261104`, with the L1 draft at
`/private/tmp/GU_STAGE4_L1.lean`. These are disposable verification artifacts outside the clone.

An unchanged copy of `lean/`, `tools/`, `lakefile.toml`, `lake-manifest.json`, and
`lean-toolchain` was made in that scratch directory, with `.lake/packages` pointing to the
existing read-only package store. The following **external-copy** build passed:

```bash
lake build AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Spec.BoundedVariation.Basic
```

The four `lean` fences in §5 are extracted verbatim, their imports deduplicated at the front,
and `autoImplicit=false` and `relaxedAutoImplicit=false` set before all declarations. The result
is `/private/tmp/GU-STAGE4-PLAN-20261104/AllStatements.lean`. The check uses the external copy's
fresh build, not unbuilt proposed interfaces:

```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 /private/tmp/GU-STAGE4-PLAN-20261104/AllStatements.lean
```

The final check passed with exit code **0**, four extracted blocks, **25 theorem declarations**,
and exactly **25 expected `sorry` warnings**, with no other diagnostics. The extracted-source
SHA-256 is `60db168eb653ba35d27ca107220d2a288077beebc031ec57db9d687012e8e932`.
The extraction/check script and full log are `check_plan.py` and `compile.log` in the scratch
directory. All 25 names in §3 were checked together, including every supporting definition.
Whitespace and authorized-file scope were also checked. No repository-wide rebuild, generated
book refresh, or Python unit suite is needed for these two Markdown-only changes.
Compilation checks elaboration and compatibility only. The 25 `by sorry` targets are not proofs;
the source comparisons within this task are not the project's independent fidelity audit.
Review the proposed definition bodies and paper correspondence before producing public `Spec/`,
`Interface/`, challenge, and vault artifacts. No approval command or audit-recording command was run.
