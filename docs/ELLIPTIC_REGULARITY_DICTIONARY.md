# Dictionary: EllipticRegularityLean and Lean4MFG (foundation F1)

Drafted 18 November 2026. Companion to `docs/ELLIPTIC_REGULARITY_TRANSFER_PLAN.md`, foundation F1. Research only: nothing here was compiled, and no declaration was changed.

## 0. Conventions and sources

- **Source**: `~/WorkLocal/lean4mfg/external/EllipticRegularityLean-1e29da0/PDEFoundation/`, namespace `PDE`. Paths below are relative to that folder, written `S:`. It has 1,249 `.lean` files.
- **Main**: `lean/` of the main checkout, written `M:`.
- **Branch**: the `lean/` folder of the branch `feat/gr-paper`, written `B:`. Everything cited from `B:` is **not on `main`**.
- **Mathlib**: `.lake/packages/mathlib/Mathlib/`, written `Mathlib:`.
- Every declaration named below was found in the file cited. A quoted block is copied from that file (docstrings dropped where they only repeat the statement).
- "Files" counts are the number of the source's 1,249 files in which the identifier occurs as a whole word (`grep -rlw`). They measure how widely a notion is used, not how often. They include the file that defines it.
- Relation labels: **identical** (same statement up to renaming), **equivalent** (a stated lemma gives an iff), **more general**, **less general**, **no counterpart**.

### 0.1 Facts about the carrier that every row below depends on

The source's `Vec d := Fin d → ℝ` carries the sup norm. Euclidean structure is added by hand (`vecDot`, `vecEuclideanNorm`) and a second copy, `HilbertVec d := PiLp 2 (fun _ => ℝ)`, is used wherever Mathlib's inner product space API is needed. The library uses `EuclideanSpace ℝ (Fin d)`, which is `PiLp 2 (fun _ : Fin d => ℝ)`. So the library's carrier **is** the source's `HilbertVec d`, up to the name.

The source already contains its own dictionary between `Vec d` and `HilbertVec d`, in `S:Analysis/HilbertDictionary.lean` (namespace `PDE.Internal`):

```lean
def toHilbert : Vec d ≃L[ℝ] HilbertVec d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

theorem preimage_ball_toHilbert (x : Vec d) {r : ℝ} (hr : 0 < r) :
    toHilbert ⁻¹' Metric.ball (toHilbert x) r = euclideanBall x r
theorem preimage_closedBall_toHilbert (x : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    toHilbert ⁻¹' Metric.closedBall (toHilbert x) r = euclideanClosedBall x r
theorem measurePreserving_toHilbert :
    MeasurePreserving (toHilbert : Vec d → HilbertVec d) volume volume :=
  PiLp.volume_preserving_toLp (Fin d)
theorem laplacian_comp_toHilbert_symm_apply {v : Vec d → ℝ} (hv : ContDiff ℝ 2 v) (x : Vec d) :
    Δ (v ∘ toHilbert.symm) (toHilbert x) = euclideanCoordLaplacian v x
```

Further lemmas in that file: `fderiv_comp_toHilbert_symm`, `fderiv_comp_toHilbert_symm_basis`, `measurePreserving_toHilbert_symm`. Only 18 source files use `toHilbert`, so the source mostly proves things by hand on `Vec d` and does not use this dictionary. It is the model for the transfer's bridge layer.

What transports for free along a continuous linear equivalence `e : Vec d ≃L[ℝ] EuclideanSpace ℝ (Fin d)`: openness, boundedness, compact support, `tsupport`, `ContDiff`, `fderiv` (as a linear map, composed with `e`), measurability, and Lebesgue measure (the pair `PiLp.volume_preserving_toLp` / `PiLp.volume_preserving_ofLp` in `Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean`). What changes: the norm (`‖·‖` on `Vec d` is sup; `vecEuclideanNorm` corresponds to the norm on `EuclideanSpace`) and every definition using `Metric.ball` on `Vec d`, which is a sup-ball (a cube). The source avoids that by never using `Metric.ball` for round balls.

## 1. Ambient

### 1.1 `Vec`, `Mat`, `basisVec`

Source:

```lean
-- S:Ambient/Basic.lean
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
-- S:Ambient/Basis.lean
def basisVec {d : ℕ} (i : Fin d) : Vec d :=
  Pi.single i (1 : ℝ)
```

Library: `EuclideanSpace ℝ (Fin d)`, used throughout `M:` (for example `M:AnalysisBase/Lp/MaximalFunction.lean`, `M:PDEBase/Elliptic/WeakMaximumPrinciple.lean`). Basis vectors are written `EuclideanSpace.single i 1` (for example in `M:AnalysisBase/Sobolev/LipschitzWeak.lean`). On the branch, the open-set layer is stated on a general `E` with `[NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]` and an additive Haar measure (`B:AnalysisBase/Sobolev/OpenWeak.lean`), and the convex and collar files add `[InnerProductSpace ℝ E]`.

Relation: equivalent through `toHilbert`. `Mat d` has no counterpart: the library has no matrix-coefficient notion on `main` (see 6). A matrix acting on `EuclideanSpace` would be `Matrix.toEuclideanLin` or a `E →L[ℝ] E`. I did not search Mathlib for the exact name, and none is used here.

Bridge: `toHilbert` (exists in the source) plus transport lemmas for `fderiv`, `ContDiff`, `HasCompactSupport`, `tsupport`, `volume`. No new definition if the transferred statement is stated on `EuclideanSpace ℝ (Fin d)` or on a general inner product space.

### 1.2 `vecDot`, `vecNormSq`, `vecEuclideanNorm`

Source:

```lean
-- S:Ambient/EuclideanNorm.lean
def vecDot {d : ℕ} (x y : Vec d) : ℝ :=
  ∑ i, x i * y i
def vecNormSq {d : ℕ} (x : Vec d) : ℝ :=
  vecDot x x
noncomputable def vecEuclideanNorm {d : ℕ} (x : Vec d) : ℝ :=
  Real.sqrt (vecNormSq x)
```

Library and Mathlib: `inner ℝ x y` and `‖x‖` on `EuclideanSpace ℝ (Fin d)`. Mathlib: `EuclideanSpace.norm_eq (x : EuclideanSpace 𝕜 n) : ‖x‖ = √(∑ i, ‖x i‖ ^ 2)` (`Mathlib/Analysis/InnerProductSpace/PiL2.lean:159`) and `PiLp.inner_apply` (same file, line 104). The source proves `HilbertVec.norm_eq_vecEuclideanNorm (x : HilbertVec d) : ‖x‖ = vecEuclideanNorm x.toVec` (`S:Ambient/HilbertVec.lean:55`).

Relation: identical after `toHilbert`. Usage: `vecEuclideanNorm` 372 files, `vecNormSq` 284, `vecDot` 232.

Bridge: a lemma `vecDot x y = inner ℝ (toHilbert x) (toHilbert y)` (the norm analogue is in the source; I did not find the inner product one, so it is probably missing). All source facts about `vecDot` (`vecDot_comm`, Cauchy–Schwarz as `sq_vecDot_le_vecNormSq_mul_vecNormSq`, and so on) are then dropped in favour of Mathlib's.

### 1.3 `HilbertVec` and `Vec.toHilbertVec`

Source:

```lean
-- S:Ambient/HilbertVec.lean
abbrev HilbertVec (d : ℕ) :=
  PiLp 2 (fun _ : Fin d => ℝ)
def Vec.toHilbertVec {d : ℕ} (x : Vec d) : HilbertVec d :=
  WithLp.toLp 2 x
```

Library: `EuclideanSpace ℝ (Fin d)`. Relation: identical (`EuclideanSpace ℝ (Fin d)` unfolds to `PiLp 2 (fun _ : Fin d => ℝ)`; I did not open Mathlib's definition of `EuclideanSpace` to confirm it is an `abbrev`, but the source's usage of `HilbertVec d` with Mathlib's `EuclideanSpace` lemmas, for example `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp` in `S:Analysis/HilbertDictionary.lean`'s dependencies, indicates it is). Bridge: none; after the transfer `HilbertVec` is `EuclideanSpace ℝ (Fin d)` and `toHilbertVec` disappears. 101 files use `HilbertVec` and 30 use `toHilbertVec`.

### 1.4 `CoeffField`, `IsEllipticMatrix`, `IsEllipticFieldOn`, and matrix helpers

Source:

```lean
-- S:Ambient/CoefficientField.lean
abbrev CoeffField (d : ℕ) := Vec d → Mat d

def IsEllipticMatrix {d : ℕ} (lam Lam : ℝ) (A : Mat d) : Prop :=
  0 < lam ∧
    lam ≤ Lam ∧
    (∀ ξ : Vec d, lam * vecNormSq ξ ≤ vecDot ξ (matVecMul A ξ)) ∧
    (∀ ξ : Vec d, Lam⁻¹ * vecNormSq ξ ≤ vecDot ξ (matVecMul A⁻¹ ξ))

def IsEllipticFieldOn {d : ℕ} (lam Lam : ℝ) (U : Set (Vec d)) (a : CoeffField d) : Prop :=
  by
    classical
    exact Measurable (fun x i j => if x ∈ U then a x i j else 0) ∧
      ∀ x ∈ U, IsEllipticMatrix lam Lam (a x)
-- S:Ambient/Matrix.lean
def matVecMul {d : ℕ} (A : Mat d) (x : Vec d) : Vec d :=
  fun i => ∑ j, A i j * x j
```

Library: `M:PDEBase/Elliptic/WeakMaximumPrinciple.lean` has no ellipticity predicate. It states ellipticity inline in the theorem `weak_maximum_principle`:

```lean
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun x => a x i j) U)
    (ha_bdd : ∃ A : ℝ, ∀ x ∈ U, ∀ i j, |a x i j| ≤ A)
    (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j)
```

Mathlib: `Matrix.PosDef` (`Mathlib/LinearAlgebra/Matrix/PosDef.lean:164`), which needs symmetry and gives no quantitative constants.

Relation: strictly different, and the source's is the more general class.
- The source's condition is **non-symmetric**, with a lower coercivity constant `lam` and an *inverse*-coercivity constant `Lam`. Taking `ξ = A η` in the last clause gives `(Aη)·η ≥ Λ⁻¹ |Aη|²`, so (Cauchy–Schwarz) `|Aη| ≤ Λ|η|`. Conversely the standard pair (`A ξ·ξ ≥ λ|ξ|²`, `|A| ≤ Λ₀`) gives the source's condition with `Lam = Λ₀²/λ`. This is my derivation, not in either code base. So the two notions agree up to renaming constants, but the constant `Lam` is not the operator bound.
- The library's `hell` is symmetric and has only the lower bound, and boundedness is a separate hypothesis `ha_bdd`.
- `IsEllipticFieldOn` adds measurability of the field extended by zero, which has no library counterpart.
- The source's `A⁻¹` is Mathlib's `Matrix` inverse, whose junk value is `0` for singular matrices. Clause 3 forces invertibility, so this is not vacuous.

Bridge: **new definition** in `PDEBase` (proposed `PDEBase.Elliptic.IsEllipticOn`), see (a). Use `inner`, a coefficient `a : E → E →L[ℝ] E` (or `Matrix`), and keep the source's non-symmetric (λ, Λ) form because 85 files use `CoeffField` and 47 use `IsEllipticMatrix`. Add a lemma relating it to the standard pair, as above, so statements can be cited against Gilbarg–Trudinger and Evans.

## 2. Geometry

### 2.1 Balls, spheres, cubes

Source:

```lean
-- S:Geometry/EuclideanBall/Basic.lean
def euclideanSqDist {d : ℕ} (x y : Vec d) : ℝ := vecNormSq (x - y)
def euclideanBall {d : ℕ} (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  {x | euclideanSqDist x x₀ < R ^ 2}
def euclideanClosedBall {d : ℕ} (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  {x | euclideanSqDist x x₀ ≤ R ^ 2}
def euclideanSphere {d : ℕ} (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  {x | euclideanSqDist x x₀ = R ^ 2}
-- S:Geometry/AxisBox.lean
def axisBox {d : ℕ} (a b : Vec d) : Set (Vec d) :=
  Set.pi Set.univ fun i => Set.Ioo (a i) (b i)
def centeredAxisCube {d : ℕ} (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  axisBox (fun i => x₀ i - R) (fun i => x₀ i + R)
-- S:Geometry/AxisCube.lean
def axisCube {d : ℕ} (z : Vec d) (L : ℝ) : Set (Vec d) :=
  Set.pi Set.univ fun i => Set.Ioo (z i) (z i + L)
```

Library and Mathlib: `Metric.ball`, `Metric.closedBall`, `Metric.sphere` on `EuclideanSpace ℝ (Fin d)`. Mathlib: `EuclideanSpace.volume_ball (x : EuclideanSpace ℝ ι) (r : ℝ) : volume (Metric.ball x r) = (.ofReal r) ^ card ι * .ofReal (√π ^ card ι / Gamma (card ι / 2 + 1))` (`Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean:308`), and the closed-ball analogue at line 325. The library's maximal function uses `closedBall x r` in `EuclideanSpace` (`M:AnalysisBase/Lp/MaximalFunction.lean`).

Relation: identical under `toHilbert`, by `preimage_ball_toHilbert` and `preimage_closedBall_toHilbert` (both in the source, see 0.1). One difference: the source ball with `R ≤ 0` is `{x | |x - x₀|² < R²}`, which for negative `R` is a nonempty ball of radius `|R|`, whereas `Metric.ball x r` is empty for `r ≤ 0`. The source's `preimage_ball_toHilbert` therefore carries `0 < r`. Any transferred statement with a radius `R` must carry `0 < R`; the source sometimes relies on `R²` and I did not audit which results do.

Cubes: no counterpart in the library or Mathlib's `Metric` API for a coordinate cube; `Set.pi Set.univ fun i => Set.Ioo (a i) (b i)` transports verbatim to `EuclideanSpace` through `toHilbert`, but a cube in `EuclideanSpace` is not a `Metric.ball` (the norm is Euclidean). `main` has cube-like objects only for the torus (`M:AnalysisBase/Domains/CubeTorus.lean`) and boxes (`M:AnalysisBase/Domains/BoxGreen.lean`), with a different parametrisation; I did not compare them. Usage: `euclideanBall` 326 files, `euclideanClosedBall` 36, `euclideanSphere` 30, `centeredAxisCube` 53, `axisBox` 21, `axisCube` 11.

Bridge: one lemma pair `euclideanBall x r = toHilbert ⁻¹' Metric.ball ..` (exists, source), and a new `AnalysisBase` definition for the axis box in `EuclideanSpace` (proposed `axisBox`), needed for the Calderón–Zygmund and dyadic-box files. Not needed if the transferred statement is on balls only.

### 2.2 Domain predicates

Source:

```lean
-- S:Geometry/Domain.lean
def IsBoundedDomain {d : ℕ} (U : Set (Vec d)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x ∈ U, ∀ i, |x i| ≤ R
def IsSobolevRegularDomain {d : ℕ} (U : Set (Vec d)) : Prop :=
  MeasurableSet U ∧ IsBoundedDomain U
-- S:Geometry/ConvexDomain.lean
def IsOpenBoundedConvexDomain {d : ℕ} (U : Set (Vec d)) : Prop :=
  IsOpen U ∧ IsBoundedDomain U ∧ Convex ℝ U
-- S:Geometry/C1Boundary.lean
def HasC1Boundary {d : ℕ} (E : Set (Vec d)) : Prop :=
  ∀ x ∈ frontier E, ∃ W : Set (Vec d), IsOpen W ∧ x ∈ W ∧
    ∃ φ : Vec d → ℝ, ContDiff ℝ 1 φ ∧ (∀ y ∈ W, fderiv ℝ φ y ≠ 0) ∧
      E ∩ W = {y | y ∈ W ∧ φ y < 0}
```

Library, `main`: no domain predicate beyond Mathlib's `IsOpen`, `Bornology.IsBounded`, `Convex ℝ`. The Sobolev files for the open-set layer are not on `main`.

Library, branch (`B:AnalysisBase/Domains/SignedDistanceBall.lean`, `C2Collar.lean`):

```lean
def IsC2Domain (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∃ U : Set E, IsOpen U ∧ frontier Ω ⊆ U ∧ ContDiffOn ℝ 2 (signedDist Ω) U

structure C2Collar (Ω : Set E) (δ : ℝ) (U : Set E) : Prop where
  delta_pos : 0 < δ
  isOpen_domain : IsOpen Ω
  isCompact_frontier : IsCompact (frontier Ω)
  frontier_nonempty : (frontier Ω).Nonempty
  isOpen : IsOpen U
  collar_subset : {x | |signedDist Ω x| ≤ δ} ⊆ U
  contDiffOn : ContDiffOn ℝ 2 (signedDist Ω) U
```

with `signedDist Ω x = if x ∈ Ω then Metric.infDist x (frontier Ω) else -Metric.infDist x (frontier Ω)` (`B:AnalysisBase/Domains/SignedDistance.lean`).

Mathlib: I found no `C¹`-boundary, Lipschitz-domain or `C¹`-domain notion (a grep for `C1Boundary`, `LipschitzDomain`, `C1Domain`, `IsC1Domain` over Mathlib returned nothing).

Comparison:

| Source | Closest here | Relation |
|---|---|---|
| `IsBoundedDomain U` | `Bornology.IsBounded U` | Equivalent. The source's `IsBoundedDomain.isBounded` (`S:Geometry/ConvexDomain.lean:62`) gives one direction and its proof uses `pi_norm_le_iff_of_nonneg`; the other is immediate from the same norm comparison. The name is a misnomer: the predicate requires neither openness, nor connectedness, nor non-emptiness, and `R > 0` is forced even for `U = ∅`. |
| `IsSobolevRegularDomain U` | `MeasurableSet U ∧ Bornology.IsBounded U` | Equivalent, same caveat. It is used in 6 files. Its name suggests regularity it does not have. |
| `IsOpenBoundedConvexDomain U` | `IsOpen U ∧ Bornology.IsBounded U ∧ Convex ℝ U` | Equivalent. The branch's convex theorems assume the three conditions separately (`hconv : Convex ℝ Ω`, `hΩ : IsOpen Ω`, `hbdd : Bornology.IsBounded Ω`, for example `exists_contDiff_approx_of_convex` in `B:AnalysisBase/Sobolev/ConvexDensity.lean`). 92 source files use this predicate, so it is the most used domain notion. No new definition is needed: a `structure` bundling the three Mathlib facts is optional convenience. |
| `HasC1Boundary E` | `IsC2Domain Ω` (branch only) | **Not equivalent.** See below. |

`HasC1Boundary` against `IsC2Domain`:

1. **Regularity.** `C¹` graph boundary versus `C²` signed distance. `IsC2Domain` is strictly stronger in regularity: `IsC2Domain Ω` should give `HasC1Boundary` after transport (take `φ = -signedDist Ω`, `fderiv φ ≠ 0` from the eikonal equation `C2Collar.norm_gradient_eq_one`, and `Ω ∩ W = {φ < 0} ∩ W` from `signedDist_pos_iff`; this needs `Ω` open and the frontier nonempty). The reverse implication is false: `C¹` domains need not be `C²`.
2. **Global versus local `C¹`.** The source requires `ContDiff ℝ 1 φ` on all of `Vec d` while `signedDist` is `C²` only on the open set `U`. Getting a globally `C¹` `φ` from `IsC2Domain` needs a cutoff; `B:AnalysisBase/Domains/CollarSurfaceMeasure.lean` has `exists_cutoff_icc` for this. So the implication is true but needs a short proof, which is a bridge lemma.
3. **Boundedness.** `IsC2Domain` includes `Bornology.IsBounded Ω` and `IsOpen Ω`; `HasC1Boundary` includes neither openness nor boundedness. From the definition, the source's `E` is open: if `x ∈ E ∩ frontier E` then `E ∩ W = {y ∈ W | φ y < 0}` is open and contains `x`, so `x ∈ interior E`, contradicting `x ∈ frontier E`. I derived this and did not find it in the source, so treat it as unconfirmed there. Source results that need boundedness (for example the trace theorem, `S:Sobolev/Trace/TraceInequalityProof.lean`, hypotheses `IsOpen Ω`, `IsConnected Ω`, `Bornology.IsBounded Ω`, `HasC1Boundary Ω`) add it explicitly.
4. **Degenerate cases.** `HasC1Boundary ∅` and `HasC1Boundary univ` hold vacuously (empty frontier). A set whose frontier points are approached from both sides, such as `Ω = ball \ {0}`, fails the local graph condition, as intended.
5. **What `IsC2Domain` gives that `HasC1Boundary` does not**: a global one-sided collar, a compact frontier (`IsC2Domain.isCompact_frontier`), an outer normal field `outerNormal Ω x = -gradient (signedDist Ω) x`, and the surface measure `collarSurfaceMeasure` (see 5).

Bridge: either (i) add `HasC1Boundary` to `AnalysisBase/Domains` stated on a general real inner product space, with the lemma `IsC2Domain.hasC1Boundary`; or (ii) restate the source's `C¹` results with `IsC2Domain` and lose generality. Source dependence: only 10 files use `HasC1Boundary`, so the cost of (ii) is limited to the isoperimetric and trace blocks. See open question Q2.

## 3. Measure

### 3.1 Restricted and normalised volume, `L^p` norms

Source:

```lean
-- S:Measure/RestrictedVolume.lean
noncomputable abbrev volumeOn {d : ℕ} (U : Set (Vec d)) :=
  MeasureTheory.volume.restrict U
-- S:Measure/NormalizedLp.lean
noncomputable def normalizedVolumeOn {d : ℕ} (U : Set (Vec d)) : Measure (Vec d) :=
  (volume U)⁻¹ • volumeOn U
noncomputable def eLpNormOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (U : Set (Vec d)) (p : ℝ≥0∞) (f : Vec d → E) : ℝ≥0∞ :=
  eLpNorm f p (volumeOn U)
noncomputable def eLpMeanNormOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (U : Set (Vec d)) (p : ℝ≥0∞) (f : Vec d → E) : ℝ≥0∞ :=
  eLpNorm f p (normalizedVolumeOn U)
```

Library: `volume.restrict U` and `μ.restrict U` written out, as in `B:AnalysisBase/Sobolev/OpenWeakSobolev.lean` (`MemLp u p (μ.restrict U)`). Mathlib: `MeasureTheory.eLpNorm`, and for the average the notation `⨍ x in s, f x ∂μ`.

Relation: `volumeOn U` is **identical** to `volume.restrict U` (an `abbrev`). `eLpNormOn U p f` is identical to `eLpNorm f p (volume.restrict U)`. `eLpMeanNormOn U p f` is `eLpNorm f p ((volume U)⁻¹ • volume.restrict U)`, which equals `(volume U)⁻¹ ^ (1/p).toReal * eLpNormOn U p f` for `volume U < ∞` (the source's `eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn`, `S:Measure/NormalizedLp.lean`). Mathlib has `eLpNorm_smul_measure_of_ne_zero`, which the source's proof uses.

Bridge: none beyond the ball-preserving map. Since the transferred statement lives on `EuclideanSpace`, replace `volumeOn U` by `volume.restrict U` and drop the alias; keep `eLpMeanNormOn` only if the Poincaré and Sobolev–Poincaré statements (33 files) are to be kept in the source's normalised form. Usage: `volumeOn` 252 files, `eLpNormOn` 38, `eLpMeanNormOn` 33, `normalizedVolumeOn` several (not counted).

### 3.2 `integralAverage` against Mathlib's `⨍`

Source:

```lean
-- S:Sobolev/Mean.lean
noncomputable def integralAverage {d : ℕ} (U : Set (Vec d)) (u : Vec d → ℝ) : ℝ :=
  (volume U).toReal⁻¹ * ∫ x in U, u x ∂volume
```

Mathlib (`Mathlib/MeasureTheory/Integral/Average.lean:279`):

```lean
noncomputable def average (f : α → E) :=
  ∫ x, f x ∂(μ univ)⁻¹ • μ
```

with notation `⨍ x in s, f x ∂μ` for `⨍ x, f x ∂(μ.restrict s)`.

Relation: **identical for every `U`, including the degenerate ones.** The source proves `integral_normalizedVolumeOn_eq_integralAverage : ∫ x, u x ∂normalizedVolumeOn U = integralAverage U u` (`S:Sobolev/Mean.lean:52`) with no hypothesis on `U`, and `normalizedVolumeOn U = (volume U)⁻¹ • volume.restrict U` is Mathlib's `(μ univ)⁻¹ • μ` for `μ = volume.restrict U`, because `(volume.restrict U) univ = volume U`. So `integralAverage U u = ⨍ x in U, u x ∂volume` should follow from that lemma by `rfl` after unfolding (not checked). When `volume U = 0` or `⊤` both sides are `0`.

Bridge: one lemma `integralAverage_eq_setAverage`, then replace all uses (178 files) by `⨍`. This is the cheapest bridge in the dictionary. Mathlib's average lemmas then replace the source's `integralAverage_*` lemmas.

### 3.3 The uncentred maximal function

Source:

```lean
-- S:Measure/BallMaximal.lean
noncomputable def uncenteredBallMaximal {d : ℕ} (b : Vec d → ℝ) (x : Vec d) : ℝ≥0∞ :=
  ⨆ z : Vec d, ⨆ R : ℝ, ⨆ (_hR : 0 < R), ⨆ (_hx : x ∈ euclideanBall z R),
    (volume (euclideanBall z R))⁻¹ *
      ∫⁻ y in euclideanBall z R, ENNReal.ofReal |b y|
noncomputable def quadraticBallMaximal {d : ℕ} (F : Vec d → Vec d) (x : Vec d) : ℝ≥0∞ :=
  (uncenteredBallMaximal (fun y => vecNormSq (F y)) x) ^ (1 / 2 : ℝ)
```

Library (`main`, `M:AnalysisBase/Lp/MaximalFunction.lean`): there is **no named maximal function**. The centred closed-ball function is a `private def`:

```lean
private def maximalFunctionENN (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ r : {r : ℚ // 0 < r},
    (volume (closedBall x (r : ℝ)))⁻¹ *
      ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume
```

and the public theorems `hardy_littlewood_weak_type`, `hardy_littlewood_strong_type` (for `1 < p`, `[NeZero d]`) and `lebesgue_differentiation_theorem` restate the supremum inline. `M:AnalysisBase/Lp/NoncenteredBalls.lean` is differentiation with non-centred balls (Evans–Gariepy 1.34), not a maximal function. Mathlib: the differentiation theory for doubling measures (`IsUnifLocDoublingMeasure.ae_tendsto_average`, cited in `M:AnalysisBase/Lp/NoncenteredBalls.lean`); I did not search Mathlib for a Hardy–Littlewood maximal operator.

Relation, mathematical:
- Source is **uncentred**, over *all* open balls containing `x`, any centre `z`; library is **centred** at `x`, closed balls, rational radii. Centred ≤ uncentred pointwise (a ball centred at `x` contains `x`; closed versus open balls and rational versus real radii give the same supremum by monotone continuity of the volume). Uncentred ≤ `2^d` · centred (a ball containing `x` of radius `R` is inside the ball centred at `x` of radius `2R`). Both inequalities are standard; neither is proved in either code base as far as I found. So the weak (1,1) and strong (p,p) bounds transfer with a factor `2^d`.
- Source works with `ENNReal.ofReal |b y|`, library with `‖f y‖ₑ`; same on real-valued `f`.
- The source's `quadraticBallMaximal` (the maximal function of `|F|²`, square-rooted) has no counterpart. 14 files use `uncenteredBallMaximal`; its weak and strong bounds live in the `Measure/BallMaximal*.lean` family (about 8 files), which the library's theorems replace (the library's are on `EuclideanSpace`, `[NeZero d]`).

Bridge: **new definition** `AnalysisBase.Lp.maximalFunction` (public, centred) and `uncenteredMaximalFunction`, plus the two comparison lemmas, so the library's existing weak and strong theorems apply. The library's centred function must first be made public: it is `private` today.

## 4. Sobolev

### 4.1 Test functions, weak derivatives and weak gradients

Source (`S:Sobolev/WeakDerivative.lean`):

```lean
structure WeakTestFunction {d : ℕ} (U : Set (Vec d)) where
  toFun : Vec d → ℝ
  contDiff : ContDiff ℝ (⊤ : ℕ∞) toFun
  hasCompactSupport : HasCompactSupport toFun
  tsupport_subset : tsupport toFun ⊆ U

def HasWeakPartialDerivOn {d : ℕ} (U : Set (Vec d)) (i : Fin d)
    (u gi : Vec d → ℝ) : Prop :=
  ∀ φ : Vec d → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ U →
    ∫ x in U, u x * (fderiv ℝ φ x) (basisVec i) ∂MeasureTheory.volume =
      -∫ x in U, gi x * φ x ∂MeasureTheory.volume

def HasWeakGradientOn {d : ℕ}
    (U : Set (Vec d)) (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, HasWeakPartialDerivOn U i u (fun x => Du x i)
```

Library, branch only (`B:AnalysisBase/Sobolev/OpenWeak.lean`):

```lean
def IsTestOn (U : Set E) (φ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

def HasWeakDerivOn (U : Set E) (u : E → ℝ) (g : E → E →L[ℝ] ℝ) : Prop :=
  LocallyIntegrableOn u U μ ∧ LocallyIntegrableOn g U μ ∧
    ∀ φ : E → ℝ, IsTestOn U φ → ∀ v : E,
      ∫ x in U, u x * fderiv ℝ φ x v ∂μ = -∫ x in U, g x v * φ x ∂μ

def HasWeakDirDerivOn (U : Set E) (v : E) (u gv : E → ℝ) : Prop :=
  LocallyIntegrableOn u U μ ∧ LocallyIntegrableOn gv U μ ∧
    ∀ φ : E → ℝ, IsTestOn U φ →
      ∫ x in U, u x * fderiv ℝ φ x v ∂μ = -∫ x in U, gv x * φ x ∂μ
```

with `E` a finite-dimensional real normed space, `μ` an additive Haar measure, and the lemma `hasWeakDerivOn_iff_forall_dir` (`HasWeakDerivOn μ U u g ↔ LocallyIntegrableOn g U μ ∧ ∀ v, HasWeakDirDerivOn μ U v u (fun x => g x v)`). Uniqueness: `HasWeakDerivOn.unique`; `C¹` functions: `hasWeakDerivOn_of_contDiffOn`; restriction: `HasWeakDerivOn.mono`.

Library, `main`: no open-set version. `main` has three other encodings: the torus (`M:AnalysisBase/Domains/TorusWeakDerivative.lean`, `HasWeakDerivLp`; `M:AnalysisBase/Spec/Domains/Torus.lean`, `HasWeakDeriv`), the cylinder (`M:AnalysisBase/Spec/Sobolev/Cylinder.lean`, `HasWeakTimeDeriv`, `HasWeakSpaceDeriv`), and a full-space/open-set statement inline in `M:AnalysisBase/Sobolev/LipschitzWeak.lean` (a `C¹` compactly supported test function, `∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, g x i * φ x`, with `tsupport φ ⊆ U` in the open-set version). Three encodings of weak differentiation on `ℝⁿ` coexist on `main` and the branch.

Relation (source to branch):
- **Equivalent, with the following differences.**
  1. *Gradient representation.* The source stores a vector field `Du : Vec d → Vec d` and tests coordinate by coordinate with `basisVec i`. The branch stores a covector field `g : E → E →L[ℝ] ℝ` and tests every direction `v`. With `Du x i = g x (basisVec i)` the two agree; the passage from coordinate directions to all directions is linearity of `v ↦ ∫ u ∂_vφ` (this is `hasWeakDerivOn_iff_forall_dir` plus a basis argument; the branch has `HasWeakDerivOn.unique` proved through `Module.finBasis`).
  2. *Local integrability is built in on the branch and absent in the source.* The source's `HasWeakPartialDerivOn` has no integrability clause, so for non-integrable `u` both sides of the identity can be the junk value `0` and the statement can hold vacuously. For example, with `u` not locally integrable but `u ∂_iφ` non-integrable for every test function the equation reads `0 = -∫ gi φ`, which holds for `gi = 0`. The branch closes this by requiring `LocallyIntegrableOn u U μ` and `LocallyIntegrableOn g U μ`. In the source the gap is closed only when the predicate is used through `W1pFunction`/`H1Function`, whose `MemLp` fields with `p ≥ 1` imply local integrability; `HasWeakGradientOn` used alone (31 files) is exposed. This is the AGENTS.md "vacuous statements are bugs" rule applied to the source.
  3. *Test functions.* `ContDiff ℝ (⊤ : ℕ∞)` versus `ContDiff ℝ ∞`. I take both to mean smooth (`C^∞`, not analytic); I did not verify the coercion in Mathlib. `M:AnalysisBase/Sobolev/LipschitzWeak.lean` uses `ContDiff ℝ 1` tests: equivalent for locally integrable `u` by density of smooth in `C¹_c` (not proved here).
  4. *Open set.* The branch's results take `IsOpen U` as a separate hypothesis (for example `HasWeakDerivOn.unique (hU : IsOpen U)`); the source's definition does not require it either.
  5. *Carrier.* General `E` with Haar measure versus `Vec d` with `volume`; the branch is more general.

Bridge: lemma `HasWeakGradientOn_iff_HasWeakDerivOn`: for `u : Vec d → ℝ`, `Du : Vec d → Vec d`, `U` open, the integrability clauses added, and `g x = (innerSL ...)`-type covector built from `Du x` (`covecAssemble` in `B:AnalysisBase/Sobolev/ConvexRellichWeak.lean` is the identification `EuclideanSpace ℝ (Fin d) →L[ℝ] (E →L[ℝ] ℝ)` with coordinates in an orthonormal basis, together with `covecCoord_apply`). Usage: `HasWeakGradientOn` 31 files, `HasWeakPartialDerivOn` 25, `WeakTestFunction` 43.

### 4.2 `W1pFunction`, `MemW1p`, `H1Function`

Source (`S:Sobolev/W1p/Basic.lean`, `S:Sobolev/H1/Basic.lean`):

```lean
abbrev MemLpOn (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ) : Prop :=
  MeasureTheory.MemLp u p (volumeOn U)
def GradMemLpOn (U : Set (Vec d)) (p : ℝ≥0∞) (Du : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, MemLpOn U p (fun x => Du x i)

structure W1pFunction {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞) where
  toFun : Vec d → ℝ
  grad : Vec d → Vec d
  memLp : MemLpOn U p toFun
  gradMemLp : GradMemLpOn U p grad
  hasWeakGradient : HasWeakGradientOn U toFun grad

def MemW1p (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ) : Prop :=
  ∃ v : W1pFunction U p, v.toFun = u

structure H1Function {d : ℕ} (U : Set (Vec d)) where
  toFun : Vec d → ℝ
  grad : Vec d → Vec d
  memL2 : MemL2On U toFun
  gradMemL2 : GradMemL2On U grad
  hasWeakGradient : HasWeakGradientOn U toFun grad
```

The source also has a quotient-level complete space, `W1pGraph U p` (`S:Sobolev/W1p/Graph.lean:194`), the closed weak-gradient graph inside a product of `Lp` spaces, with `H1Graph U := W1pGraph U 2`; `H1Function` is documented as "a concrete scalar representative and a chosen coordinate weak gradient".

Library, branch only (`B:AnalysisBase/Sobolev/OpenWeakSobolev.lean`):

```lean
def MemW1pOn (μ : Measure E) (U : Set E) (p : ℝ≥0∞) (u : E → ℝ) (g : E → E →L[ℝ] ℝ) : Prop :=
  MemLp u p (μ.restrict U) ∧ MemLp g p (μ.restrict U) ∧ HasWeakDerivOn μ U u g
```

Library, `main`: torus `W1p d p` (`M:AnalysisBase/Sobolev/Torus.lean`, built on `Lp ℝ`, with `ofWeakGradient`, `gradientLp`) and cylinder graph spaces (`M:AnalysisBase/Sobolev/Cylinder.lean`, `terminalWeakGraph`). Neither is an open-set space.

Relation:
- `W1pFunction U p` is a **bundle** (value, gradient, three proofs); `MemW1pOn μ U p u g` is a **predicate on the pair** `(u, g)`. The source's `W1pFunction` is exactly `Σ (u, Du), MemW1p-data`. `MemW1p U p u` (3 files only) is `∃ Du, ...`.
- **Gradient norm.** The source asks each coordinate `Du · i` to be in `L^p` (`GradMemLpOn`); the branch asks `‖g‖ ∈ L^p` with `‖·‖` the operator norm of `E →L[ℝ] ℝ`. On `EuclideanSpace` the operator norm of the covector is the Euclidean length of `Du x`. Both conditions are equivalent for every `p`, because the coordinate sup and the Euclidean norm differ by the factor `√d` (compare `momentum_norm_bounds` in `M:AnalysisBase/Domains/TorusWeakDerivative.lean`, which proves `‖WithLp.ofLp p‖ ≤ ‖p‖ ∧ ‖p‖ ≤ Real.sqrt d * ‖WithLp.ofLp p‖`). The branch has the abstract form of this comparison, `exists_eLpNorm_le_sum_apply`, in `B:AnalysisBase/Sobolev/ConvexDensity.lean`.
- **Exponent.** The source takes `p : ℝ≥0∞` with no restriction in `W1pFunction`; `MemLp` for `p < 1` is a quasi-norm space and weak-derivative arguments need `p ≥ 1`. The branch also takes `p : ℝ≥0∞` and uses `1 ≤ p` in its theorems.
- **Bundled versus predicate.** Source results state `∀ u : W1pFunction U p, ...` and use `u.toFun`, `u.grad`. Transferred results become `∀ u g, MemW1pOn μ U p u g → ...`. The `ext` lemma, the `CoeFun`, and pointwise algebra on bundles (`W1pFunction.add` and similar in `S:Sobolev/W1p/Algebra.lean`) disappear; the branch has `MemW1pOn.add`, `MemW1pOn.smul`, `MemW1pOn.mono`.
- The source's `H1Function` is the `p = 2` case; the plan's F3 proposes that `H1Function` is not kept.

Bridge: `W1pFunction U p ≃ {(u, g) // MemW1pOn volume U p u (covecOf g)}` for `U` open. Because `W1pFunction` does not assume `U` open and `MemW1pOn` is only developed for open sets, the transferred statements carry `IsOpen U`. Most source statements already do (the call sites `hU : IsOpen U` appear in `S:Sobolev/Ch4/LipschitzTest.lean`, for example). Usage: `W1pFunction` 96 files, `H1Function` 188, `MemW1p` 3, `H1Graph`/`W1pGraph` not counted.

### 4.3 `H10Function`, `MemH10`, `HasSupportedSmoothApproximation`

Source (`S:Sobolev/H1/ZeroBoundary.lean`, `S:Sobolev/W1p/ZeroBoundary.lean`):

```lean
structure H10Function {d : ℕ} (U : Set (Vec d)) extends H1Function U where
  approx : ℕ → Vec d → ℝ
  approx_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (approx n)
  approx_hasCompactSupport : ∀ n, HasCompactSupport (approx n)
  approx_support_subset : ∀ n, tsupport (approx n) ⊆ U
  tendsto_approx :
    Filter.Tendsto (fun n =>
        MeasureTheory.eLpNorm (fun x => approx n x - toH1Function.toFun x)
          (2 : ℝ≥0∞) (MeasureTheory.volume.restrict U)) Filter.atTop (nhds 0)
  tendsto_approx_grad : ∀ i : Fin d, Filter.Tendsto (fun n =>
        MeasureTheory.eLpNorm (fun x =>
              (fderiv ℝ (approx n) x) (basisVec i) - toH1Function.grad x i)
          (2 : ℝ≥0∞) (MeasureTheory.volume.restrict U)) Filter.atTop (nhds 0)

def MemH10 (U : Set (Vec d)) (u : Vec d → ℝ) : Prop :=
  ∃ v : H10Function U, v.toH1Function.toFun = u

structure W1pFunction.SupportedSmoothApproximation (u : W1pFunction U p) where
  approx : ℕ → Vec d → ℝ  -- plus smooth, compact support, tsupport ⊆ U,
  tendsto_value : Tendsto (fun n => eLpNorm (approx n - u.toFun) p (volumeOn U)) atTop (𝓝 0)
  tendsto_grad : ∀ i, Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (approx n) x) (basisVec i) - u.grad x i) p (volumeOn U)) atTop (𝓝 0)

def W1pFunction.HasSupportedSmoothApproximation (u : W1pFunction U p) : Prop :=
  Nonempty u.SupportedSmoothApproximation
```

Library: **no counterpart** on `main` or on the branch for an open set (a search of the branch for `W10`, `W1p0`, `MemW10`, `ZeroTrace` found nothing). The branch's convex trace work (`IsW1Trace`, `trace`) defines a trace operator but not the zero-trace space. Torus and cylinder spaces have no boundary.

Mathematical content: `H10Function U` is `W^{1,2}_0(U)` defined as the closure of `C_c^∞(U)` in `W^{1,2}(U)`, as a sequence-of-approximants certificate. Two traps:
1. **The approximating sequence is data** in `H10Function` (a field), so the structure is not a proposition and two `H10Function`s over the same `toH1Function` need not be equal. `MemH10` and `W1pFunction.HasSupportedSmoothApproximation` are the propositional versions (6 and 5 files). The transfer should use the propositional version.
2. For `U` open, `HasSupportedSmoothApproximation` is the standard `W^{1,p}_0(U)`. For non-open `U` the notion still makes sense (tests supported in `U`) but is not what the literature calls `W_0^{1,p}`; the source's `w10pGraphClosedSubmodule` takes `hU : IsOpen U`.

Bridge: **new definition** in `AnalysisBase/Sobolev` (proposed `MemW10On μ U p u g`), stated on a general `E`, as `MemW1pOn μ U p u g` together with a sequence of `C^∞` functions with compact support in `U` converging to `(u, g)` in `L^p(U)` for the value and (operator norm) for the derivative. This mirrors `IsC1Approx` in `B:AnalysisBase/Sobolev/ConvexTraceOperator.lean`:

```lean
structure IsC1Approx (μ : Measure E) (Ω : Set E) (u : E → ℝ) (g : E → E →L[ℝ] ℝ)
    (φ : ℕ → E → ℝ) : Prop where
  contDiff : ∀ n, ContDiff ℝ 1 (φ n)
  tendsto_fun : Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 1 (μ.restrict Ω)) atTop (𝓝 0)
  tendsto_deriv : Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (φ n) x - g x) 1 (μ.restrict Ω)) atTop (𝓝 0)
```

Source usage: `H10Function` 39 files. This is the F3 decision of the plan.

### 4.4 `sobolevConjugate`, `classicalGradient`, `euclideanCoordDeriv`, `euclideanCoordLaplacian`

Source:

```lean
-- S:Sobolev/Inequalities/SobolevPoincare.lean
noncomputable def sobolevConjugate (d : ℕ) (p : ℝ) : ℝ :=
  (d : ℝ) * p / ((d : ℝ) - p)
-- S:Sobolev/ClassicalGradient.lean
noncomputable def classicalGradient {d : ℕ} (f : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun i => (fderiv ℝ f x) (basisVec i)
-- S:Sobolev/ClassicalLaplacian.lean
def euclideanCoordDeriv {d : ℕ} (i : Fin d) (u : Vec d → ℝ) : Vec d → ℝ :=
  fun x => fderiv ℝ u x (basisVec i)
def euclideanCoordSecondDeriv {d : ℕ} (i j : Fin d) (u : Vec d → ℝ) : Vec d → ℝ :=
  fun x => fderiv ℝ (euclideanCoordDeriv i u) x (basisVec j)
def euclideanCoordLaplacian {d : ℕ} (u : Vec d → ℝ) : Vec d → ℝ :=
  fun x => ∑ i : Fin d, euclideanCoordSecondDeriv i i u x
```

Library and Mathlib:
- `sobolevConjugate d p = d p / (d - p)`: the branch states the exponent as `p'⁻¹ = p⁻¹ - n⁻¹` (`sobolev_inequality_convex` in `B:AnalysisBase/Sobolev/ConvexSobolevInequality.lean`). `M:AnalysisBase/Sobolev/SobolevInequalitiesC1.lean` states `p^* = np/(n-p)` in prose. Relation: equivalent for `0 < p < d` (the source's `inv_sobolevConjugate`, `S:Sobolev/Inequalities/SobolevPoincare.lean`, proves `(sobolevConjugate d p)⁻¹ = p⁻¹ - (d : ℝ)⁻¹`). It is a total real function: for `p ≥ d` it is `0` or negative junk, so source statements carry `p < d`. 15 files.
- `classicalGradient f x = fun i => fderiv ℝ f x (basisVec i)`: library `gradient f x` (Mathlib, used in `B:AnalysisBase/Domains/C2Collar.lean` as `gradient`, with `InnerProductSpace.toDual`), or the covector `fderiv ℝ f x`. Relation: identical after `toHilbert`; `gradient f = fun y => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y)` holds by `rfl` (the step `h4` in `inner_fderiv_gradient`, `B:AnalysisBase/Domains/C2Collar.lean`). In `Vec d` the gradient is a vector of partial derivatives with no inner product used. 172 files; `euclideanCoordDeriv` 56; `basisVec` 173.
- `euclideanCoordLaplacian u = ∑ i, ∂i∂i u`: Mathlib `InnerProductSpace.laplacian`/`Δ`, defined by

```lean
-- Mathlib/Analysis/InnerProductSpace/Laplacian.lean:137
instance instLaplacian : Laplacian (E → F) (E → F) where
  laplacian f x := tensorIteratedFDerivTwo ℝ f x (InnerProductSpace.canonicalCovariantTensor E)
```

and the formula `laplacian_eq_iteratedFDeriv_stdOrthonormalBasis : Δ f = fun x ↦ ∑ i, iteratedFDeriv ℝ 2 f x ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i]` (line 193). Relation: **equivalent for `C²` functions through `toHilbert`**, and this is exactly the source's own `laplacian_comp_toHilbert_symm_apply (hv : ContDiff ℝ 2 v) (x : Vec d) : Δ (v ∘ toHilbert.symm) (toHilbert x) = euclideanCoordLaplacian v x`. For a non-`C²` function both sides are junk-valued and I would not expect the equality there. 68 source files use `euclideanCoordLaplacian`; only 5 files use the bridge lemmas, so most source files still work with the coordinate form.

Bridge: no new definition. A theorem `euclideanCoordLaplacian_eq` is in the source; the transfer replaces the coordinate form by `Δ`, and the classical results about harmonic functions (the source's `Harmonic*` files in `S:PDE/`) can use Mathlib's `InnerProductSpace.HarmonicAt`/`Δ`-based API if present (I did not check Mathlib for harmonic-function files).

## 5. Traces and surface measure

### 5.1 Surface measure

Source:

```lean
-- S:Sobolev/Trace/Defs.lean
noncomputable def boundarySurfaceMeasure {d : ℕ} (Ω : Set (Vec d)) : Measure (Vec d) :=
  Measure.map HilbertVec.toVec
    ((μHE[d - 1] : Measure (HilbertVec d)).restrict (Vec.toHilbertVec '' frontier Ω))
```

Library, branch only (`B:AnalysisBase/Domains/CollarSurfaceMeasure.lean`):

```lean
def collarSurfaceMeasure (Ω : Set E) (μ : Measure E) [μ.IsAddHaarMeasure] : Measure E :=
  if H : Bornology.IsBounded Ω ∧ ∃ (δ : ℝ) (U : Set E), C2Collar Ω δ U then
    RealRMK.rieszMeasure (stripFunctional μ H.2.choose_spec.choose_spec H.1)
  else 0
```

where `stripFunctional` is the Riesz–Markov–Kakutani functional of `stripLimit Ω μ φ = limUnder (𝓝[>] 0) (stripAvg Ω μ φ)`, the limit of `ε⁻¹ ∫_{inner strip of width ε} φ dμ`. Mathlib: `MeasureTheory.Measure.euclideanHausdorffMeasure d` with notation `μHE[d]`, defined `addHaarScalarFactor volume μH[d] • μH[d]` (`Mathlib/Geometry/Euclidean/Volume/Measure.lean:63`), and `InnerProductSpace.euclideanHausdorffMeasure_eq_volume : μHE[finrank ℝ V] = volume` (line 191). The source uses `μHE`; so Mathlib already has the Hausdorff-measure normalisation the source needs.

Relation:
- Both are "the surface measure of `∂Ω`". They are **different definitions** and the equality `collarSurfaceMeasure Ω volume = μHE[d-1].restrict (frontier Ω)` is **not proved** on the branch. The branch file says so: "Identifying it with Hausdorff measure `ℋ^{n-1}` on the frontier is a separate matter."
- The source's measure exists for every set (it is a plain restriction of a Hausdorff measure); `collarSurfaceMeasure` is `0` unless `Ω` is bounded with a `C²` collar. So the source's is defined and meaningful for `C¹` domains, the branch's only for `C²`.
- The source's measure is on `Vec d` via `toVec`; the branch's on `E`. Using `HilbertVec.toVec` and `μHE[d - 1]`: `d - 1` is natural-number subtraction; for `d = 0` it gives `μHE[0]` on a space with one point, harmless but a trap (also in `sphereIntegral`, `r ^ (d - 1)`).
- The branch has `gaussGreen : ∫ x in Ω, fderiv ℝ φ x v ∂μ = ∫ x, φ x * inner ℝ (-gradient (signedDist Ω) x) v ∂(collarSurfaceMeasure Ω μ)` for `ContDiff ℝ 1 φ` and `C2Collar` (`B:AnalysisBase/Domains/CollarGaussGreen.lean:132`), the vector form `gaussGreen_vector`, and `collarSurfaceMeasure_compl_frontier : collarSurfaceMeasure Ω μ (frontier Ω)ᶜ = 0`. The source's matching fact is `boundarySurfaceMeasure_compl_frontier` (`S:Sobolev/Trace/Assembly/Basic.lean`). Does the source prove a divergence theorem on `C¹` domains with `boundarySurfaceMeasure`? I did not check; the source's trace theorem does not need Gauss–Green (it uses charts).

Bridge: the dictionary row the plan names ("Hausdorff measure on the frontier, with its relation to `collarSurfaceMeasure`"). Needed: a theorem `collarSurfaceMeasure Ω volume = (μHE[d - 1]).restrict (frontier Ω)` for `IsC2Domain Ω` (on `EuclideanSpace`). This is a real piece of mathematics (the area formula or the coarea formula plus the fact that the collar is a tubular neighbourhood). Until it is proved, source results that use `boundarySurfaceMeasure` cannot be matched with branch results using `collarSurfaceMeasure`. Source usage: `boundarySurfaceMeasure` 25 files.

### 5.2 Trace and Besov norms

Source (`S:Sobolev/Trace/Defs.lean`):

```lean
noncomputable def w1pPairNorm {d : ℕ} (Ω : Set (Vec d)) (p : ℝ) (v : Vec d → ℝ)
    (G : Vec d → Vec d) : ℝ≥0∞ :=
  eLpNorm v (ENNReal.ofReal p) (volumeOn Ω) +
    eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal p) (volumeOn Ω)
noncomputable def w1pNorm {d : ℕ} (Ω : Set (Vec d)) (p : ℝ)
    (u : W1pFunction Ω (ENNReal.ofReal p)) : ℝ≥0∞ :=
  w1pPairNorm Ω p u.toFun u.grad
noncomputable def gagliardoSeminorm {d : ℕ} (Ω : Set (Vec d)) (s p : ℝ) (f : Vec d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (|f x - f y| ^ p / vecEuclideanNorm (x - y) ^ ((d : ℝ) - 1 + s * p))
      ∂boundarySurfaceMeasure Ω ∂boundarySurfaceMeasure Ω) ^ (1 / p)
noncomputable def besovNorm {d : ℕ} (Ω : Set (Vec d)) (s p : ℝ) (f : Vec d → ℝ) : ℝ≥0∞ :=
  eLpNorm f (ENNReal.ofReal p) (boundarySurfaceMeasure Ω) + gagliardoSeminorm Ω s p f
def IsBesov {d : ℕ} (Ω : Set (Vec d)) (s p : ℝ) (f : Vec d → ℝ) : Prop :=
  AEMeasurable f (boundarySurfaceMeasure Ω) ∧ besovNorm Ω s p f < ∞
def IsTraceOf {d : ℕ} (Ω : Set (Vec d)) (p : ℝ) (u : W1pFunction Ω (ENNReal.ofReal p))
    (g : Vec d → ℝ) : Prop :=
  MemLp g (ENNReal.ofReal p) (boundarySurfaceMeasure Ω) ∧
  ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiffOn ℝ 1 (φ n) (closure Ω)) ∧
    Tendsto (fun n => w1pPairNorm Ω p (φ n - u.toFun) (classicalGradient (φ n) - u.grad))
      atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (φ n - g) (ENNReal.ofReal p) (boundarySurfaceMeasure Ω))
      atTop (𝓝 0)
```

Library, branch (`B:AnalysisBase/Sobolev/ConvexTraceOperator.lean`): `IsC1Approx`, `w1Dist`, `IsW1Trace` (quoted in 4.3 and below), `trace`, `trace_add`, `trace_smul`, `eLpNorm_trace_le`.

```lean
def w1Dist (μ : Measure E) (Ω : Set E) (u : E → ℝ) (g : E → E →L[ℝ] ℝ) (φ : E → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => φ x - u x) 1 (μ.restrict Ω) +
    eLpNorm (fun x => fderiv ℝ φ x - g x) 1 (μ.restrict Ω)
def IsW1Trace (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Set E) (u : E → ℝ)
    (g : E → E →L[ℝ] ℝ) (τ : E → ℝ) : Prop :=
  MemLp τ 1 (collarSurfaceMeasure Ω μ) ∧
    ∀ φ : ℕ → E → ℝ, IsC1Approx μ Ω u g φ →
      Tendsto (fun n => eLpNorm (fun x => φ n x - τ x) 1 (collarSurfaceMeasure Ω μ))
        atTop (𝓝 0)
```

Relation:
- **Exponent.** Branch: `p = 1` only. Source: all `p > 1` (`TraceInequalityProof`: `hp : 1 < p`), with the sharp target `B^{1-1/p}_{p,p}(∂Ω)`. The branch has no Besov space and no right inverse. `IsBesov`, `besovNorm`, `gagliardoSeminorm` are **no counterpart** (10 to 19 files). Is a trace for `p = 1` the source's `p = 1`? The source's theorem requires `1 < p`, so the two exponent ranges are disjoint.
- **Domain.** Branch: bounded, convex, nonempty, with a `C²` collar (`h : C2Collar Ω δ U`, `hconv`, `hbdd`, `hne`). Source: bounded, open, connected, `HasC1Boundary`, not necessarily convex.
- **Definition of trace.** Branch: `τ` is the `L¹(σ)` limit of **every** `C¹(E)` approximating sequence of `(u, g)` (a *for all* statement, with a separate existence theorem `exists_isC1Approx` and uniqueness `IsW1Trace.ae_eq`). Source: `g` is the trace when **there exists** a sequence `φₙ ∈ C¹(Ω̄)` with `φₙ → u` in `W^{1,p}` and `φₙ|∂Ω → g` in `L^p(∂Ω)`; the source then proves uniqueness separately (`TraceUnique.lean`). The "∃ sequence" version is weaker than the "for all sequences" version as a predicate; with existence and uniqueness proved they give the same `τ` almost everywhere. The approximants also differ: `C¹` on `Ω̄` (`ContDiffOn ℝ 1 (φ n) (closure Ω)`, the source) versus `C¹` on all of `E` (`ContDiff ℝ 1`, the branch). For a `C¹`-bounded domain the restriction of an `E`-wide `C¹` function is `C¹(Ω̄)` (given the one-sided derivatives), but not conversely without an extension theorem. I did not find this comparison proved anywhere.
- **Norm.** `w1pNorm` uses `vecEuclideanNorm (G x)`; `w1Dist` uses the operator norm of `fderiv - g`. Identical on `EuclideanSpace`.
- **Constants.** `eLpNorm_trace_le` bounds `‖tr u‖_{L¹(σ)}` by the `W^{1,1}` norm; the source bounds the Besov norm by `C ‖u‖_{W^{1,p}}`. Different statement, source stronger.

Bridge: the surface-measure identification (5.1), then either (i) a restatement of the source's trace theorem on `EuclideanSpace` with `HasC1Boundary` and a `μHE`-based measure, proved from scratch by the source's atlas method (about 9,600 lines in `S:Sobolev/Trace/`, I did not count exactly), or (ii) keep the branch's convex-domain `p = 1` trace and label the source's theorem as a separate, larger target. The source's `boundarySurfaceMeasure_isFiniteMeasure` is stated for a "trace atlas" `A` (`S:Sobolev/Trace/Chart/Atlas.lean`), which has no counterpart here.

## 6. Weak solutions

Source (`S:PDE/WeakDivergenceForm.lean`, `S:PDE/WeakInequalities.lean`):

```lean
structure WeakDivergenceFormTestableOn {d : ℕ} (a : CoeffField d)
    (U : Set (Vec d)) (u : H1Function U) (f : Vec d → ℝ)
    (F : Vec d → Vec d) (φ : WeakTestFunction U) : Prop where
  flux_integrable :
    IntegrableOn (fun x => vecDot (matVecMul (a x) (u.grad x)) (φ.grad x)) U
  source_integrable : IntegrableOn (fun x => f x * φ x) U
  forcing_integrable : IntegrableOn (fun x => vecDot (F x) (φ.grad x)) U

def IsWeakDivergenceFormSolutionOn {d : ℕ} (a : CoeffField d)
    (U : Set (Vec d)) (u : H1Function U) (f : Vec d → ℝ)
    (F : Vec d → Vec d) : Prop :=
  ∀ φ : WeakTestFunction U,
    WeakDivergenceFormTestableOn a U u f F φ ∧
      ∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (φ.grad x) =
        (∫ x in U, f x * φ x) - ∫ x in U, vecDot (F x) (φ.grad x)

abbrev IsWeakDivergenceFormHarmonicOn (a : CoeffField d) (U : Set (Vec d)) (u : H1Function U) : Prop :=
  IsWeakDivergenceFormSolutionOn a U u 0 0
abbrev IsWeakAdjointDivergenceFormSolutionOn ... :=
  IsWeakDivergenceFormSolutionOn (adjointCoeffField a) U u f F

def IsWeakDivergenceFormSubsolutionOn ... :=
  ∀ φ : WeakTestFunction U, φ.Nonnegative →
    WeakDivergenceFormTestableOn a U u f F φ ∧
      ∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (φ.grad x) ≤
        (∫ x in U, f x * φ x) - ∫ x in U, vecDot (F x) (φ.grad x)
def IsWeakDivergenceFormSupersolutionOn ... -- the reverse inequality
abbrev IsWeakDivergenceFormSubharmonicOn / SuperharmonicOn  -- f = 0, F = 0
-- and H10-test variants: WeakDivergenceFormH10TestableOn, IsWeakDivergenceFormH10SolutionOn,
-- IsWeakDivergenceFormH10SubsolutionOn, IsWeakDivergenceFormH10SupersolutionOn,
-- plus L2-data structures IsWeakDivergenceFormL2SolutionOn, ...Sub/SupersolutionOn.
```

The equation is `-div (a ∇u) = f + div F`. In `IsWeakDivergenceFormSolutionOn`, `u : H1Function U` is the bundled `H¹`, so the solution notion is only for `u ∈ H¹(U)`, with the flux, source and forcing integrability checked per test function, so the statement is non-vacuous.

Library, `main`: **no weak solution notion.** `M:PDEBase/Elliptic/WeakMaximumPrinciple.lean` is "weak" in the sense of the *weak maximum principle*, a classical statement (`u ∈ C²(U) ∩ C(Ū)`, pointwise inequality `ellipticOperator a b u x ≤ 0`):

```lean
def ellipticOperator {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i : Fin n, ∑ j : Fin n,
      a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)
```

Its operator is **non-divergence form** (`-aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu`). For `C²` coefficients the two forms differ by a first-order term (`b = div a`), so the source's divergence-form operator is not an instance of `ellipticOperator`. The only weak solution notions elsewhere in `lean/` are the torus `IsStationaryWeakSolution` (`M:AnalysisBase/Domains/TorusWeakDerivative.lean:609`, a variational inequality for a Hamilton–Jacobi–Fokker–Planck system) and the monotone-operator and Stampacchia files in `AnalysisBase/Monotone` (abstract variational inequalities in a Hilbert space); none is divergence-form on an open set. The branch adds nothing for PDE: the open-set weak derivative is a layer for it, not a PDE notion.

Relation: **no counterpart.** The source's is a new definition for `PDEBase`.

Bridge (new definition, `PDEBase`): write it on a general finite-dimensional inner product space `E`, with `u` a function and `g : E → E →L[ℝ] ℝ` its weak derivative given by `MemW1pOn μ U 2 u g` (not a bundle):

`IsWeakSolutionOn a U u g f F := MemW1pOn μ U 2 u g ∧ ∀ φ, IsTestOn U φ → IntegrableOn ... ∧ ∫ x in U, ⟪a x (grad g x), grad φ x⟫ = (∫ x in U, f x * φ x) - ∫ x in U, ⟪F x, grad φ x⟫`,

with Sub-/Supersolution adding `0 ≤ φ`. The three `H10`-test variants and the `L2`-data variants of the source (`IsWeakDivergenceFormH10SolutionOn`, ..., about 12 declarations) reduce to one after a lemma "smooth tests extend to `H¹₀` tests when the data are `L²`" (the source's `IsWeakDivergenceFormL2SolutionOn.toH10SolutionOn`). The source's integrability clause `WeakDivergenceFormTestableOn` must be kept or replaced by `Integrable` hypotheses on `a ∇u`, `f`, `F`, otherwise statements become vacuous, as the source's docstring notes ("The flux is a separate field on purpose"). The source's `CoeffAEEqOn` and the lemmas `IsWeakDivergenceFormSolutionOn.of_ae_eq_coeff`, `ellipticNormalize`, `quadraticEllipticNormalize`, `linearChange`, `smul_coefficient_source_forcing` (affine changes of variable and scaling) are bridge-independent infrastructure. Usage: `IsWeakDivergenceFormSolutionOn` 68 files, `WeakDivergenceFormTestableOn` 3, `...HarmonicOn` 4, `...SubsolutionOn` 3, `...SupersolutionOn` 3.

## 7. Hölder regularity

Source (`S:Regularity/Holder.lean`):

```lean
def SupHolderSeminormLE (U : Set (Vec d)) (u : Vec d → ℝ) (α K : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ K * ‖x - y‖ ^ α
def EuclideanHolderSeminormLE (U : Set (Vec d)) (u : Vec d → ℝ) (α K : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ K * vecEuclideanNorm (x - y) ^ α
def HasEuclideanHolderRepresentativeOn (U : Set (Vec d)) (u : Vec d → ℝ) (α K : ℝ) : Prop :=
  ∃ representative : Vec d → ℝ,
    representative =ᵐ[volumeOn U] u ∧
      EuclideanHolderSeminormLE U representative α K
```

Mathlib (`Mathlib/Topology/MetricSpace/Holder.lean`):

```lean
def HolderWith (C r : ℝ≥0) (f : X → Y) : Prop :=
  ∀ x y, edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y ^ (r : ℝ)
def HolderOnWith (C r : ℝ≥0) (f : X → Y) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y ^ (r : ℝ)
```

Library, `main`: **there is no Hölder-continuity module.** `M:AnalysisBase/Lp/Holder.lean` is Hölder's *inequality* on a subset of `ℝᵈ` (`eLpNorm_smul_le_mul_eLpNorm_on`), not Hölder continuity. A search of `lean/` for `HolderWith`, `HolderOnWith` and `Campanato` found no occurrence. `M:AnalysisBase/Sobolev/MorreyC1.lean` states a Hölder estimate (`morrey_inequality_c1`: `|u(x) - u(y)| ≤ C |x - y|^(1 - n/p) ‖Du‖_p`) as an explicit inequality. The plan's page "AnalysisBase/Holder/" does not exist.

Relation: `EuclideanHolderSeminormLE U u α K` against `HolderOnWith ⟨K⟩ ⟨α⟩ u U` on `EuclideanSpace` (with `edist = ‖x - y‖ₑ`) is **equivalent when `K ≥ 0` and `α ≥ 0`**, converting between `|u x - u y|` and `edist (u x) (u y) = ‖u x - u y‖ₑ` and `ENNReal` powers. Differences:
1. The source's `α` and `K` are arbitrary reals; Mathlib's are `ℝ≥0`. For `K < 0` the source condition fails unless `U` has at most one point. For `α < 0` the bound `K * ‖x - y‖ ^ α` grows as `x → y`, so it is a weak condition and not a regularity condition (`Real.rpow` at `0` with negative exponent is a junk value). Callers use `α ∈ (0,1]`. Transferred statements should carry `0 < α` and `α ≤ 1` explicitly. Mathlib's `HolderWith` also has no upper bound on `r` (for `r > 1` on a connected space it forces constancy).
2. The source's *representative* notion `HasEuclideanHolderRepresentativeOn` (a.e. equality plus a pointwise Hölder bound for the representative) has no Mathlib counterpart; it is the statement of the "Hölder representative" theorems, 7 files.
3. `SupHolderSeminormLE` uses the sup norm on `Vec d`; it disappears under the carrier change (3 files); the source's `euclideanHolderSeminormLE_to_sup` converts between them.

Bridge: **new definition** in `AnalysisBase` (proposed `HasHolderRepresentativeOn μ U u α K := ∃ v, v =ᵐ[μ.restrict U] u ∧ HolderOnWith K α v U`), with `K α : ℝ≥0`, plus a lemma `EuclideanHolderSeminormLE ↔ HolderOnWith` for `0 ≤ K`, `0 ≤ α`. Usage: `EuclideanHolderSeminormLE` 5 files, `HasEuclideanHolderRepresentativeOn` 7, `SupHolderSeminormLE` 3. Small direct usage, but the Hölder results of the Campanato machinery (`S:Regularity/`, 4,500 lines per the plan) depend on it indirectly.

## 8. Newtonian potential, spheres

### 8.1 Newtonian kernel and potential

Source (`S:Analysis/Newtonian/Defs.lean`):

```lean
def newtonKernel {d : ℕ} (z : Vec d) : Vec d :=
  (1 / ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal *
    vecEuclideanNorm z ^ d)) • z
def newtonPotential {d : ℕ} (F : Vec d → Vec d) (x : Vec d) : ℝ :=
  ∫ y, vecDot (newtonKernel (x - y)) (F y)
def newtonKernelMat {d : ℕ} (M : Mat d) (z : Vec d) : Vec d := ...   -- E_M(z), constant matrix
def newtonPotentialMat {d : ℕ} (M : Mat d) (F : Vec d → Vec d) (x : Vec d) : ℝ := ...
def classicalDivergence {d : ℕ} (F : Vec d → Vec d) (x : Vec d) : ℝ :=
  ∑ k : Fin d, euclideanCoordDeriv k (fun y => F y k) x
```

`newtonKernel` is the **gradient** of the fundamental solution, `E(z) = z / (d |B₁| |z|^d)` (docstring), and `newtonPotential F x = ∫ E(x - y) · F(y) dy` is the convolution of the kernel with a *vector field*, a real-valued function, solving `Δw = div F`. Note `newtonKernel 0 = 0` through `0 / 0`, and `newtonPotential` is `0` where the integral does not converge.

Library and Mathlib: no Newtonian kernel or potential on `main`, branch, or (to my search) Mathlib. The nearest library material is the potential estimate for the Riesz kernel `|y - z|^(1-n)` in `M:AnalysisBase/Sobolev/BallPotentialEstimate.lean` (`ball_potential_estimate_c1`) and `MorreyC1Riesz.lean`, which bound integrals of `|Df(y)| |y - z|^{1-n}` but define no kernel. Mathlib: `Real.volume_ball`-type formulas give the constant `|B₁|` (`EuclideanSpace.volume_ball`, `Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean:308`).

Relation: **no counterpart.** Note the source's `d |B₁|` equals the surface area of the unit sphere: Mathlib's `Measure.toSphere_apply_univ : μ.toSphere univ = dim E * μ (ball 0 1)` (`Mathlib/MeasureTheory/Constructions/HaarToSphere.lean:88`) is exactly this. Bridge: **new definition** `PDEBase.newtonKernel`/`newtonPotential` stated on `EuclideanSpace`, ideally with the kernel built from `‖z‖ ^ (2 - d)` and the gradient derived, so that the harmonicity of the kernel and the potential bound are stated against Mathlib's `Δ`. The `newtonKernel` as a vector field (a gradient) is a presentational choice: see Q5. Source usage: `newtonKernel` 21 files, `newtonPotential` 29.

### 8.2 Sphere integrals

Source (`S:Monotonicity/Defs.lean`):

```lean
def sphereIntegral {d : ℕ} (x : Vec d) (r : ℝ) (f : Vec d → ℝ) : ℝ :=
  r ^ (d - 1) *
    ∫ ω : Metric.sphere (0 : HilbertVec d) 1,
      f (x + r • (ω : HilbertVec d).toVec) ∂((volume : Measure (HilbertVec d)).toSphere)
def sphereMean {d : ℕ} (x : Vec d) (r : ℝ) (f : Vec d → ℝ) : ℝ :=
  ⨍ ω : Metric.sphere (0 : HilbertVec d) 1,
      f (x + r • (ω : HilbertVec d).toVec) ∂((volume : Measure (HilbertVec d)).toSphere)
```

Mathlib (`Mathlib/MeasureTheory/Constructions/HaarToSphere.lean:52`):

```lean
def toSphere (μ : Measure E) : Measure (sphere (0 : E) 1) :=
  dim E • ((μ.comap (Subtype.val ∘ (homeomorphUnitSphereProd E).symm)).restrict
    (univ ×ˢ Iio ⟨1, mem_Ioi.2 one_pos⟩)).fst
```

Relation: the source's `sphereIntegral` and `sphereMean` **are built on Mathlib's `Measure.toSphere`**, on the unit sphere of `HilbertVec d`, then dilated by `r` and translated by `x`. So Mathlib is already used, no re-implementation. Two caveats:
1. **Normalisation.** `sphereIntegral x r f = ∫_{∂B_r(x)} f dσ` relies on the scaling `σ_r = r^(d-1) · (pushforward of σ_1)`; the source's docstring says "surface measure scales by `r ^ (d - 1)`". This holds for `μHE[d-1]` restricted to the sphere. The identity `toSphere`-based measure `= μHE[d-1].restrict (sphere ..)` is not in Mathlib as far as I found (the file `HaarToSphere.lean` is the only file mentioning `toSphere`) and I did not find it in the source either. So the source has **two surface measures**: `boundarySurfaceMeasure` (`μHE[d-1]` on the frontier) and `sphereIntegral` (`toSphere`), with no proved link between them. For the ball `B_r(x)` they must agree, which would be a bridge lemma.
2. `r ^ (d - 1)` uses natural subtraction. For `d = 0` this is `r ^ 0 = 1`. Statements with `d ≥ 1` are unaffected.

Bridge: `sphereIntegral_eq_hausdorff : sphereIntegral x r f = ∫ y in sphere x r, f y ∂(μHE[d-1])` for `0 < r`, `d ≥ 1` (new lemma), after which `sphereIntegral` is a derived notation and, for balls, `collarSurfaceMeasure (ball x r) volume` is a third representation linked by the identification in 5.1. Usage: `sphereIntegral` 53 files, `sphereMean` 19; these are almost all in `S:Monotonicity/` (24,000 lines).

## 9. Other core definitions found

| Source | Where | Closest here | Relation |
|---|---|---|---|
| `HasEuclideanDiameterLE U D` : `∀ x ∈ U, ∀ y ∈ U, vecEuclideanNorm (x - y) ≤ D` (`S:Geometry/Domain.lean`) | | Mathlib `Metric.diam`, `EMetric.diam` | Equivalent to `Metric.diam U ≤ D` for `D ≥ 0` and `U` bounded after `toHilbert` (`diam` is `0` for unbounded sets, which is junk). Used in the convex Sobolev–Poincaré statement (`S:Sobolev/Inequalities/ConvexSobolevPoincareProof.lean`, hypothesis `HasEuclideanDiameterLE V D`). Bridge: state with `∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D` and drop the alias. |
| `MeanZeroOn U u : ∫ x in U, u x ∂volume = 0` (`S:Sobolev/Mean.lean`) | | none | Trivial; with `integralAverage` replaced by `⨍`, state `∫ ... = 0` directly. |
| `normalizedVolumeOn` | `S:Measure/NormalizedLp.lean` | Mathlib's `(μ univ)⁻¹ • μ` inside `average` | Identical (see 3.2). |
| `adjointCoeffField a x = (a x)ᵀ` | `S:Ambient/CoefficientField.lean` | none | New with the coefficient definition. |
| `H1Graph U`, `W1pGraph U p`, `W10pGraph hU` (complete quotient carriers) | `S:Sobolev/H1/Graph.lean`, `W1p/Graph.lean`, `W1p/ZeroBoundary.lean` | torus `W1p d p` on `main` (`M:AnalysisBase/Sobolev/Torus.lean`), cylinder graph (`M:AnalysisBase/Sobolev/Cylinder.lean`) | Same idea (closed weak-gradient graph in a product of `Lp`), different carrier. The branch has closedness of the graph as `MemW1pOn.of_tendsto_eLpNorm` but no completeness statement for open sets. Needed for any Hilbert-space argument (Lax–Milgram or Riesz on `H¹₀`). |
| `WeakTestFunction.Nonnegative`, `H10Function.AENonnegative` | `S:PDE/WeakInequalities.lean` | none | Needed with the sub- and supersolution definition. |
| `HasWeakGradientOn.of_contDiff`, `.of_contDiffOn`, `.restrict` | `S:Sobolev/WeakDerivative.lean`, `S:Sobolev/ClassicalOnOpenWeakGradient.lean` | `hasWeakDerivOn_of_contDiffOn`, `HasWeakDerivOn.mono` (branch) | Equivalent. |
| source's Lipschitz and chain-rule files (`S:Sobolev/W1p/Composition.lean`, `S:Sobolev/Ch4/`) | | `M:AnalysisBase/Sobolev/LipschitzWeak.lean` (`lipschitz_weak_gradient`, `bounded_weak_gradient_lipschitz`, `local_lipschitz_iff_local_bounded_weak_gradient`); branch `B:AnalysisBase/Sobolev/OpenWeakChainRule.lean`, `OpenWeakLipschitz.lean`, `OpenWeakMax.lean`, `OpenWeakCalculus.lean` | Overlap, not compared line by line here. |
| `HasSupportedSmoothApproximation` for the whole space `W1pFunction.hasSupportedSmoothApproximation_univ` | `S:Sobolev/Inequalities/SobolevWholeSpaceDensity.lean` | `exists_contDiff_approx_of_convex`, `MemW1pOn.of_forall_smooth` (branch, convex) | Branch covers bounded convex open sets with `C^∞_c(E)` approximants; the source's whole-space density is separate. |

## 10. Summary table

| # | Source | Counterpart | Where | Relation |
|---|---|---|---|---|
| 1 | `Vec d` | `EuclideanSpace ℝ (Fin d)` | main | equivalent (`toHilbert`, in source) |
| 2 | `vecDot`, `vecEuclideanNorm` | `inner`, `‖·‖` | Mathlib | identical after `toHilbert` |
| 3 | `HilbertVec d` | `EuclideanSpace ℝ (Fin d)` | main | identical |
| 4 | `IsEllipticMatrix` | inline `hell`, `ha_bdd` | main (`WeakMaximumPrinciple`) | different (non-symmetric, inverse coercivity); equivalent up to constants `Lam = Λ²/λ` |
| 5 | `euclideanBall` etc. | `Metric.ball` | Mathlib | identical on `0 < R` |
| 6 | `centeredAxisCube`, `axisBox` | none | | no counterpart |
| 7 | `IsBoundedDomain`, `IsSobolevRegularDomain`, `IsOpenBoundedConvexDomain` | `Bornology.IsBounded`, `IsOpen`, `Convex` | Mathlib | equivalent (misnamed in source) |
| 8 | `HasC1Boundary` | `IsC2Domain` | branch | strictly less regular in source; implication needs a cutoff |
| 9 | `volumeOn`, `eLpNormOn` | `volume.restrict`, `eLpNorm` | Mathlib | identical |
| 10 | `integralAverage` | `⨍ x in U, ... ∂volume` | Mathlib | identical, all `U` |
| 11 | `uncenteredBallMaximal` | `maximalFunctionENN` (private, centred) | main | more general; comparison factor `2^d` |
| 12 | `HasWeakGradientOn` | `HasWeakDerivOn` | branch | equivalent (vacuity clause missing in source) |
| 13 | `W1pFunction`/`MemW1p` | `MemW1pOn` | branch | equivalent (bundle versus predicate) |
| 14 | `H10Function`, `MemH10` | none | | no counterpart |
| 15 | `sobolevConjugate` | `p'⁻¹ = p⁻¹ - n⁻¹` | branch | equivalent for `0 < p < d` |
| 16 | `classicalGradient` | `gradient` / `fderiv` | Mathlib | identical after `toHilbert` |
| 17 | `euclideanCoordLaplacian` | `Δ` (`laplacian`) | Mathlib | equivalent for `C²` (lemma in source) |
| 18 | `boundarySurfaceMeasure` | `collarSurfaceMeasure` | branch | different definitions, link unproved |
| 19 | `IsTraceOf`, `w1pNorm` | `IsW1Trace`, `w1Dist` | branch | `p = 1` convex `C²` only on the branch; source `p > 1`, `C¹` |
| 20 | `IsBesov`, `besovNorm`, `gagliardoSeminorm` | none | | no counterpart |
| 21 | `IsWeakDivergenceFormSolutionOn` and variants | none (`ellipticOperator` is classical, non-divergence) | main | no counterpart |
| 22 | `EuclideanHolderSeminormLE` | `HolderOnWith` | Mathlib | equivalent for `K, α ≥ 0` |
| 23 | `HasEuclideanHolderRepresentativeOn` | none | | no counterpart |
| 24 | `newtonKernel`, `newtonPotential` | none | | no counterpart |
| 25 | `sphereIntegral`, `sphereMean` | `Measure.toSphere` | Mathlib | already built on it; link to `μHE` unproved |

---

## (a) New definitions this library would need

Name proposals only; each needs the statement approved before use.

| Proposed name | Lives in | Content | Needed by |
|---|---|---|---|
| `IsEllipticOn` (and a coefficient type) | `PDEBase/Elliptic/Coefficients.lean` | the source's `(lam, Lam)` non-symmetric ellipticity on `E` with inner product; measurable coefficients | 85 + 47 files |
| `IsWeakSolutionOn`, `IsWeakSubsolutionOn`, `IsWeakSupersolutionOn` (divergence form, `H¹` tests and `H¹₀` tests, one definition each) | `PDEBase/Elliptic/WeakSolution.lean` | see 6 | 68 files |
| `MemW10On μ U p u g` | `AnalysisBase/Sobolev/OpenWeakZero.lean` | `MemW1pOn` plus a `C_c^∞(U)` approximating sequence; propositional | 39 + 6 + 5 files |
| `HasC1Boundary` on a real inner product space | `AnalysisBase/Domains/C1Boundary.lean` | the source's local-graph definition | 10 files; trace, isoperimetric |
| `maximalFunction`, `uncenteredMaximalFunction` (public) | `AnalysisBase/Lp/MaximalFunction.lean` (public version of the `private def`) | centred and uncentred, `ℝ≥0∞`-valued | 14 + maximal-function users |
| `HasHolderRepresentativeOn` | `AnalysisBase/Lp/HolderContinuity.lean` | a.e. representative with `HolderOnWith` | 7 files |
| `axisBox` (cube) on `EuclideanSpace` | `AnalysisBase/Domains/AxisBox.lean` | `Set.pi univ (fun i => Ioo (a i) (b i))` | 53 + 21 + 11 files |
| `newtonKernel`, `newtonPotential` | `PDEBase/Elliptic/Newtonian.lean` | see 8.1 | 21 + 29 files |
| Complete-graph carrier `W1pGraphOn μ U p` and `W10pGraphOn` | `AnalysisBase/Sobolev/OpenWeakGraph.lean` | closed weak-derivative graph in `Lp × Lp` for open `U` | Hilbert-space arguments |
| Besov space on the boundary: `gagliardoSeminorm`, `besovNorm` | `AnalysisBase/Sobolev/Besov.lean` | surface-measure-based, after the identification in 5.1 | 10 + 11 + 19 files; trace only |

Not needed as definitions: `Vec`, `HilbertVec`, `vecDot`, `vecEuclideanNorm`, `euclideanBall`, `volumeOn`, `integralAverage`, `W1pFunction`, `H1Function`, `classicalGradient`, `euclideanCoordLaplacian` (all replaced by Mathlib or branch notions).

## (b) Bridge lemmas, ordered by how many source files depend on the notion they bridge

Counts are files containing the identifier, from section 0. A lemma that bridges several notions takes the largest. These are estimates of reach, not of effort.

| Rank | Bridge lemma (statement in words) | Notions bridged | Files |
|---|---|---|---|
| 1 | Transport along `toHilbert`: `fderiv`, `ContDiff`, `HasCompactSupport`, `tsupport`, `volume` (`measurePreserving_toHilbert`) | `Vec d` | 790 |
| 2 | `vecEuclideanNorm x = ‖toHilbert x‖`, `vecNormSq`, `vecDot = inner` | norms and products | 372 / 284 / 232 |
| 3 | `euclideanBall x r = toHilbert ⁻¹' Metric.ball (toHilbert x) r` for `0 < r`, closed and sphere versions (balls and sphere exist for ball and closed ball in the source; sphere version to be added) | balls | 326 |
| 4 | `volumeOn U = volume.restrict U` (`rfl`), `eLpNormOn` | restricted volume | 252 |
| 5 | `H1Function U ↔ MemW1pOn volume U 2 u g` for `U` open, with coordinate and operator norm comparison (`GradMemLpOn ↔ MemLp ‖g‖`) | `H1Function` | 188 |
| 6 | `integralAverage U u = ⨍ x in U, u x ∂volume` | averages | 178 |
| 7 | `classicalGradient f x = (gradient (f ∘ toHilbert.symm)) (toHilbert x)` and `basisVec i = toHilbert.symm (EuclideanSpace.single i 1)` | gradients | 172 / 173 |
| 8 | `W1pFunction U p ≃ {(u, g) // MemW1pOn volume U p u g}` (open `U`) | `W1pFunction` | 96 |
| 9 | `IsOpenBoundedConvexDomain U ↔ IsOpen U ∧ Bornology.IsBounded U ∧ Convex ℝ U` | convex domains | 92 |
| 10 | `euclideanCoordLaplacian v x = Δ (v ∘ toHilbert.symm) (toHilbert x)` for `C²` `v` (**exists in source**, `laplacian_comp_toHilbert_symm_apply`) | Laplacian | 68 |
| 11 | Source weak-solution predicate `↔` the new `IsWeakSolutionOn` | weak solutions | 68 |
| 12 | `sphereIntegral x r f = ∫ y in sphere x r, f y ∂μHE[d-1]`, `0 < r`, `1 ≤ d` | sphere integrals | 53 + 19 |
| 13 | `HasWeakGradientOn U u Du ↔ HasWeakDerivOn volume U u g ∧ local integrability` (with `g` the covector field of `Du`) | weak gradients | 31 + 25 |
| 14 | `boundarySurfaceMeasure Ω = collarSurfaceMeasure Ω volume` (as measures on `Vec d` versus `E`) for `IsC2Domain Ω` | surface measure | 25 |
| 15 | `uncenteredBallMaximal ≤ 2^d · centred`, `centred ≤ uncentred` | maximal function | 14 |
| 16 | `IsC2Domain Ω → HasC1Boundary Ω` (cutoff), plus the converse-free statement that `HasC1Boundary` is a strictly weaker notion | `C¹` boundary | 10 |
| 17 | `EuclideanHolderSeminormLE ↔ HolderOnWith` for `0 ≤ K, 0 ≤ α` | Hölder | 5–7 |
| 18 | `IsTraceOf` for `p = 1` `↔` `IsW1Trace` after `p = 1` and convex `C²` hypotheses (existence-versus-for-all-sequences, `C¹(Ω̄)` versus `C¹(E)` approximants) | trace | 8 |

Items 1 to 4, 6, 9 and 10 are easy and mostly already exist in one of the code bases. Items 5, 8, 11 and 13 are the F3 work (Sobolev canon). Items 14, 16 and 18 are mathematical content (area formula, extension), not bookkeeping.

## (c) Open questions

**Q1. Gradient as a covector or a vector.**
Option A: keep the branch's covector `g : E → E →L[ℝ] ℝ` throughout (basis-free, general `E`), and write the source's `Du x i` as `g x (EuclideanSpace.single i 1)`.
Option B: use `gradient`/a vector field `E → E` on inner product spaces (matches `⟪a ∇u, ∇φ⟫` and the source's PDE statements) and bridge to the branch's `HasWeakDerivOn` once.
Trade-off: A loses nothing from the branch but makes PDE statements carry `toDual` noise (many of the source's 68 PDE files compute with `vecDot (a x) (grad x)`); B costs one more definition and one equivalence lemma but keeps PDE statements readable.

**Q2. `HasC1Boundary` or `IsC2Domain` as the boundary regularity.**
Option A: add `HasC1Boundary` to the library and prove `IsC2Domain → HasC1Boundary`; trace and isoperimetric results keep their `C¹` generality.
Option B: restate those results with `IsC2Domain` and use `collarSurfaceMeasure`.
Trade-off: A needs the Hausdorff identification of 5.1 (or a second surface measure) but preserves 10 files' generality; B avoids the identification but loses the `C¹` case and the source's trace theorem for `p > 1` would still need `C¹` charts anyway.

**Q3. Surface measure: `μHE[d-1]` on the frontier or the collar measure.**
Option A: define the library's surface measure as `μHE[d-1].restrict (frontier Ω)` as the source does, and prove the collar measure equals it.
Option B: keep `collarSurfaceMeasure` as the primary object and derive Hausdorff-measure statements later.
Trade-off: A matches Mathlib and the source and is defined for every set, but needs the area-formula bridge before the branch's Gauss–Green applies; B makes the branch's trace and Gauss–Green usable at once but ties every statement to `C²`.

**Q4. Bundled `W1pFunction` or predicate `MemW1pOn`.**
Option A: predicates only, as on the branch.
Option B: also offer a bundled structure `W1pOn` for algebra (sums, products, `Lp`-style norm).
Trade-off: A is simplest and matches the plan's F3; B helps the source's algebraic files (`S:Sobolev/W1p/Algebra.lean`, `Product.lean`) transfer almost verbatim, at the cost of the bundle and the predicate coexisting.

**Q5. Newtonian kernel: the gradient or the scalar fundamental solution.**
Option A: define `newtonKernel` as the source's vector `z / (d |B₁| |z|^d)`.
Option B: define the scalar fundamental solution `Φ` (with `‖z‖^(2-d)` and `log` in `d = 2`) and set `E = ∇Φ`.
Trade-off: A transfers the source's 21 + 29 files unchanged but hides the harmonicity of `Φ`; B is the standard statement against Gilbarg–Trudinger and Mathlib's `Δ`, but needs a separate case for `d = 1, 2` and a proof of `∇Φ = E`.

**Q6. Domain predicates: bundled structure or loose hypotheses.**
Option A: keep a bundled `IsOpenBoundedConvexDomain`-style structure (92 files use the source's).
Option B: use the three Mathlib hypotheses loose, as the branch does.
Trade-off: A shortens statements and eases the port; B is closer to Mathlib and costs a few extra binders. The source's `IsBoundedDomain` and `IsSobolevRegularDomain` should not be carried over either way (misnamed, adding nothing over `Bornology.IsBounded` and `MeasurableSet`).

**Q7. Maximal function: centred or uncentred as the library's basic object.**
Option A: make the centred function public (the library already has the weak and strong theorems for it) and derive the uncentred one with a factor `2^d`.
Option B: define the uncentred one as basic (the source's) and re-prove the bounds from the centred ones.
Trade-off: A reuses the existing 900 lines and adds one comparison lemma; B matches the source's uses (sparse domination, Calderón–Zygmund) but duplicates work.

**Q8. Hölder exponents as `ℝ` or `ℝ≥0`.**
Option A: `ℝ≥0` as in Mathlib's `HolderOnWith`, so no junk values.
Option B: real `α` with `0 < α ≤ 1` hypotheses as in the source.
Trade-off: A is junk-free and reuses Mathlib's lemmas (`HolderOnWith.mono`, `holderWith_one`) but the source's real-valued exponent arithmetic (`α = 1 - d/p`, `α = 1 - 1/p`) needs coercions; B keeps the source's calculations but carries side conditions.

## Notes for the reader on what I did not check

- No code was compiled. Statements that two definitions agree are mathematical remarks and, unless attached to a named lemma I found in a file, are unproved here.
- The branch is `feat/gr-paper` and may change before landing; declaration names above are as of the working tree read on 18 November 2026.
- I did not compare the source's Lipschitz, chain-rule and truncation files with the branch's `OpenWeak*Calculus/ChainRule/Lipschitz/Max` files declaration by declaration; row 9 of section 9 records only that they overlap.
- I did not search Mathlib for harmonic-function files, for a Hardy–Littlewood maximal operator, or for matrix-to-linear-map helpers.
- File counts in section (b) are whole-word file counts over all 1,249 source files, not call-site counts.
