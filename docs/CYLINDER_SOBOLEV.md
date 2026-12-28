# Cylinder Sobolev infrastructure

Date: 3 November 2026. Branch: `work/SLICE-TRACE`.
Lean and Mathlib: v4.35.0. These are internal library interfaces with proposed promotion signatures below.

## Model and scope

The carrier is `ℝ × UnitAddTorus (Fin d)` with product measure
`cylinderMeasure d T = (volume.restrict (Ioo 0 T)).prod (AnalysisBase.Domains.torusMeasure d)`.
Spatial Haar measure has mass one; cylinder measure has mass `ENNReal.ofReal T`.
All function spaces use Mathlib's native `Lp` and `MemLp`.
The hybrid model (`ℝ × UnitAddTorus (Fin d)` with periodic `C¹` Euclidean-extension test functions)
supports the complete slice-trace, terminal-kernel, Poincaré, Green, and weak-derivative uniqueness
theorems without obstruction.

The architecture connects three layers across five modules:

1. **`AnalysisBase.Sobolev.Cylinder`**: Periodic `C¹` test functions (`C1PeriodicTest d`), separated
   time-space tests (`C1PeriodicTest.separated`), weak derivative predicates (`HasWeakTimeDeriv`,
   `HasWeakSpaceDeriv`), weak derivative uniqueness (`HasWeakTimeDeriv.unique`,
   `HasWeakSpaceDeriv.unique`), the closed weak derivative graph (`weakGraph d T p`,
   `SobolevGraph d T p`), injectivity of the value projection (`valueMap_injective`), and the
   candidate zero-terminal weak subspace (`terminalWeakGraph d T p`).
2. **`AnalysisBase.Sobolev.CylinderTrace` and `AnalysisBase.Sobolev.CylinderGreen`**: Banach-valued
   time primitives (`terminalPrimitive`), continuous spatial-`Lp` time representatives
   (`IsTimeRepresentative`) with uniqueness and algebraic closure on `[0, T]` (`T > 0`), and
   fibrewise absolute-continuity Green integration-by-parts identities (`green_deriv`, `green`,
   `green_holder`, `green_c1`).
3. **`AnalysisBase.Sobolev.CylinderRepresentative` and
   `AnalysisBase.Sobolev.CylinderTraceTheorem`**: The scalar canonical integral representative
   `canonicalRep T f g`, its weak-time-equation identification (`HasWeakTimeDeriv.ae_eq_canonicalRep`),
   spatial `L^p` slice and increment bounds for all `1 ≤ p ≤ ∞`, the continuous curve
   `sobolevTimeRep`, the bounded linear slice trace operator `sliceTrace`, the terminal kernel
   equality `ker (terminalTrace hT p) = terminalWeakGraph`, closed affine subspaces for prescribed
   terminal data, and transferred Poincaré and Green theorems on `SobolevGraph d T p`.

## Test functions, weak graph, and derivative uniqueness

`C1PeriodicTest d` packages a globally `C¹` function on `ℝ × EuclideanSpace ℝ (Fin d)` that is
`ℤ^d`-periodic in space. `C1PeriodicTest.separated η hη ψ` constructs a test function from a temporal
profile `η : ℝ → ℝ` (`ContDiff ℝ 1 η`) and a smooth periodic spatial test
`ψ : SmoothPeriodicTest d`.

Weak derivative uniqueness holds for all `T` and all locally integrable/integrable candidates:

- `ae_eq_zero_of_integral_c1PeriodicTest_interiorTime`: if `g` is integrable on `cylinderMeasure d T`
  and `∫ z, g z * φ.toCylinder z = 0` for all `φ` with `φ.InteriorTime T`, then
  `g =ᵐ[cylinderMeasure d T] 0`. The proof combines Mathlib's
  `ae_eq_zero_of_integral_contDiff_smul_eq_zero` on `Ioo 0 T` with `ae_eq_zero_of_integral_smoothPeriodic`
  on `𝕋^d` via separated tests.
- `HasWeakTimeDeriv.unique` and `HasWeakSpaceDeriv.unique`: weak time and spatial derivatives are
  unique almost everywhere on `(0, T) × 𝕋^d`.
- `valueMap_injective`: the continuous linear value projection
  `valueMap d T p : SobolevGraph d T p →L[ℝ] CylinderLp d T p` is injective.

## Canonical integral representative (`CylinderRepresentative.lean`)

Rather than constructing a Bochner measurable curve `Ioo 0 T → Lp ℝ p (torusMeasure d)` (which
breaks down at `p = ∞` where `L^∞(𝕋^d)` is non-separable), we construct the scalar primitive and
terminal trace representative directly on `ℝ × UnitAddTorus (Fin d)`:

```lean
def scalarTerminalPrimitive (T : ℝ) (g : ℝ × UnitAddTorus (Fin d) → ℝ)
    (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  -∫ s in z.1..T, g (s, z.2)

def timeMean (T : ℝ) (f : ℝ × UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  T⁻¹ * ∫ t in Ioo 0 T, f (t, x)

def terminalTraceFun (T : ℝ) (f g : ℝ × UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  timeMean T (fun z => f z - scalarTerminalPrimitive T g z) x

def canonicalRep (T : ℝ) (f g : ℝ × UnitAddTorus (Fin d) → ℝ)
    (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  terminalTraceFun T f g z.2 + scalarTerminalPrimitive T g z
```

Key properties established in `CylinderRepresentative.lean`:

1. **Weak derivative of the primitive** (`hasWeakTimeDeriv_scalarTerminalPrimitive`): for any
   `g` integrable on `cylinderMeasure d T`, `scalarTerminalPrimitive T g` is integrable on the
   cylinder and has weak time derivative `g`.
2. **Zero weak time derivative characterization** (`HasWeakTimeDeriv.ae_eq_timeMean_of_zero`): if
   `HasWeakTimeDeriv w 0` on `(0, T) × 𝕋^d` (`0 < T`), then `w =ᵐ[cylinderMeasure d T] fun z => timeMean T w z.2`.
   This is proved by testing against separated functions whose temporal profile is the antiderivative
   `t ↦ ∫ s in 0..t, (η s - T⁻¹ * ∫ r in 0..T, η r)` of a mean-zero deviation, which automatically
   vanishes at both `t = 0` and `t = T`.
3. **Weak time equation identification** (`HasWeakTimeDeriv.ae_eq_canonicalRep`): if `0 < T` and
   `HasWeakTimeDeriv f g`, then `f =ᵐ[cylinderMeasure d T] canonicalRep T f g`.
4. **Spatial `L^p` slice and increment bounds** (`eLpNorm_intervalSlice_le`, `memLp_intervalSlice`,
   `eLpNorm_canonicalRep_slice_le`): for all `1 ≤ p ≤ ∞` (`[Fact (1 ≤ p)]`) and `a, b ∈ Icc 0 T`,
   time Hölder and spatial Tonelli yield
   \[
   \left\|\int_a^b g(r, \cdot)\,dr\right\|_{L^p(\mathbb{T}^d)}
   \le |b - a|^{1 - 1/p}\,\|g\|_{L^p((0,T)\times\mathbb{T}^d)}.
   \]
5. **Continuous spatial-`L^p` representative** (`canonicalTimeRep`, `continuousOn_canonicalTimeRep`,
   `HasWeakTimeDeriv.isTimeRepresentative_canonicalTimeRep`): for `1 < p ≤ ∞`, continuity on `[0, T]`
   follows from the Hölder exponent `1 - p.toReal⁻¹ > 0` (including `p = ∞`, where the curve is
   Lipschitz in time); for `p = 1`, continuity follows from `eLpNorm_one_intervalSlice_le` via
   absolute continuity of the scalar Lebesgue integral `t ↦ ∫ r in 0..t, ∫ x, ‖g (r, x)‖ ∂torusMeasure d`.

## Slice trace theorem, terminal kernel, Poincaré, and Green (`CylinderTraceTheorem.lean`)

In `AnalysisBase.Sobolev.CylinderTraceTheorem`:

- **Continuous representative on the Sobolev graph** (`sobolevTimeRep`,
  `isTimeRepresentative_sobolevTimeRep`, `sobolevTimeRep_unique`): every `u : SobolevGraph d T p`
  (`0 < T`, `1 ≤ p ≤ ∞`) admits a unique continuous time representative
  `sobolevTimeRep hT.le u : ℝ → SpatialLp d p` on `[0, T]`.
- **Bounded linear slice trace** (`sliceTrace`, `norm_sliceTrace_apply_le`, `norm_sliceTrace_le`,
  `norm_sliceTrace_sub_le`, `sliceTrace_c1`): for each `s ∈ Icc 0 T`,
  `sliceTrace hT p hs : SobolevGraph d T p →L[ℝ] SpatialLp d p` is a continuous linear operator with
  \[
  \|\operatorname{sliceTrace}(s)(u)\|_{L^p(\mathbb{T}^d)}
  \le \bigl(T^{-1} T^{1 - 1/p} + 2 T^{1 - 1/p}\bigr)\,\|u\|_{\mathrm{SobolevGraph}},
  \]
  \[
  \|\operatorname{sliceTrace}(t)(u) - \operatorname{sliceTrace}(s)(u)\|_{L^p(\mathbb{T}^d)}
  \le |t - s|^{1 - 1/p}\,\|\partial_t u\|_{L^p(Q)}.
  \]
  On embedded `C¹` periodic tests `c1SobolevGraph hT.le p φ`, `sliceTrace` recovers the spatial `L^p`
  class of `x ↦ φ.toCylinder (s, x)` (`sliceTrace_c1`).
- **Terminal kernel and closed affine terminal data subspaces**
  (`mem_terminalWeakGraph_iff_terminalTrace_eq_zero`, `ker_terminalTrace`,
  `terminalDataSet`, `isClosed_terminalDataSet`, `terminalDataAffineSubspace`,
  `isClosed_terminalDataAffineSubspace`): for `u : SobolevGraph d T p` (`0 < T`),
  `u.1 ∈ terminalWeakGraph d T p ↔ terminalTrace hT p u = 0`, so the candidate weak terminal
  subspace is the exact kernel of `terminalTrace hT p`, and for any `uT : SpatialLp d p` the level
  set `{u | terminalTrace hT p u = uT}` is a closed affine subspace of `SobolevGraph d T p`.
- **Transferred Poincaré bounds** (`norm_sliceTrace_le_of_mem_terminalWeakGraph`,
  `norm_sliceTrace_le_uniform_of_mem_terminalWeakGraph`,
  `eLpNorm_value_le_of_mem_terminalWeakGraph`, `norm_value_le_of_mem_terminalWeakGraph`): for
  `u : SobolevGraph d T p` with `u.1 ∈ terminalWeakGraph d T p`,
  \[
  \|\operatorname{sliceTrace}(s)(u)\|_{L^p(\mathbb{T}^d)}
  \le (T - s)^{1 - 1/p}\,\|\partial_t u\|_{L^p(Q)},
  \qquad
  \|u\|_{L^p(Q)} \le T\,\|\partial_t u\|_{L^p(Q)}.
  \]
- **Transferred Green formulas** (`sobolev_time_green`,
  `sobolev_time_green_of_mem_terminalWeakGraph_left`,
  `sobolev_time_green_of_mem_terminalWeakGraph_right`, `sobolev_space_green_c1`): for
  `[ENNReal.HolderTriple p q 1]`, `u : SobolevGraph d T p`, and `v : SobolevGraph d T q`,
  \[
  \int_Q u\,\partial_t v + \int_Q (\partial_t u)\,v
  = \int_{\mathbb{T}^d} (\operatorname{terminalTrace} u)(\operatorname{terminalTrace} v)
    - \int_{\mathbb{T}^d} (\operatorname{initialTrace} u)(\operatorname{initialTrace} v).
  \]

## Proposed public definitions for promotion

The following declarations in `AnalysisBase.Sobolev.Cylinder` and
`AnalysisBase.Sobolev.CylinderTraceTheorem` are ready for promotion to public spec/interface status
once a challenge or paper target requires them:

```lean
abbrev CylinderLp (d : ℕ) (T : ℝ) (p : ℝ≥0∞) := Lp ℝ p (cylinderMeasure d T)
abbrev SpatialLp (d : ℕ) (p : ℝ≥0∞) := Lp ℝ p (torusMeasure d)
abbrev SobolevGraph (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := ↥(weakGraph d T p)

def sliceTrace {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {s : ℝ} (hs : s ∈ Icc 0 T) : SobolevGraph d T p →L[ℝ] SpatialLp d p
abbrev terminalTrace {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevGraph d T p →L[ℝ] SpatialLp d p
abbrev initialTrace {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevGraph d T p →L[ℝ] SpatialLp d p

theorem isTimeRepresentative_sobolevTimeRep {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    IsTimeRepresentative (u.1 none) (sobolevTimeRep hT.le u)

theorem mem_terminalWeakGraph_iff_terminalTrace_eq_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    u.1 ∈ terminalWeakGraph d T p ↔ terminalTrace hT p u = 0

theorem norm_value_le_of_mem_terminalWeakGraph {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p)
    (hu : u.1 ∈ terminalWeakGraph d T p) :
    ‖u.1 none‖ ≤ T * ‖u.1 (some none)‖

theorem sobolev_time_green {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1]
    (u : SobolevGraph d T p) (v : SobolevGraph d T q) :
    (∫ z, u.1 none z * v.1 (some none) z ∂cylinderMeasure d T) +
      (∫ z, u.1 (some none) z * v.1 none z ∂cylinderMeasure d T) =
      (∫ x, terminalTrace hT p u x * terminalTrace hT q v x ∂torusMeasure d) -
        ∫ x, initialTrace hT p u x * initialTrace hT q v x ∂torusMeasure d
```

## Validation

- `lake build AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderTrace AnalysisBase.Sobolev.CylinderGreen AnalysisBase.Sobolev.CylinderRepresentative AnalysisBase.Sobolev.CylinderTraceTheorem`: passed (0 errors).
- `lake exe check_axioms AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderTrace AnalysisBase.Sobolev.CylinderGreen AnalysisBase.Sobolev.CylinderRepresentative AnalysisBase.Sobolev.CylinderTraceTheorem`: `check_axioms: OK (567 declarations)`.
