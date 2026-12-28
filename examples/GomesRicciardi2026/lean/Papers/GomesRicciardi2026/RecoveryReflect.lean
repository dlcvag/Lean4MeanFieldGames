/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedClass
import AnalysisBase.Domains.BoxFoldCylinder
import AnalysisBase.Sobolev.BoxFoldSobolev

/-!
# The reflected pair (packet P6, step 1 of `lem:regularization2`, paper 2366-2406)

Record: `docs/proposals/GR-RECOVERY-1.md`. Every definition is new and
internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28).

* `HJIneq a b T' H v α g w`: the Hamilton–Jacobi inequality `eq:distribution` on `(0,T') × Ω` with
  terminal datum `w`, in the form of the class `𝒦` (`RelaxedData.IsAdmissible.hj` is
  `HJIneq a b T H d.v d.α d.g uT`, `IsAdmissible.hjIneq`). It is stated for a pair with a gradient
  witness `g`, and it contains the integrability of `H(x,g)φ`, so that it is never a comparison
  of junk integrals.
* `foldFun`, `foldGrad`, `foldHam`, `foldTerm`: the folded pair `v̄(t,x) = v(t, fold x)`, with
  gradient `σ(x) g(t, fold x)` (`σᵢ = ±1` the slope of the fold), Hamiltonian
  `H̄(x,p) = H(fold x, p)` and terminal datum `w ∘ fold`: the paper's `v̄`, `ᾱ`, `H̄`, `ū_T`
  with the `3^N` reflection maps `Φ_j` (2366-2395) replaced by the fold, which agrees with
  `Φ_j` on the cell `Ω_j`.
* `reflect_hjIneq` (**the claim `eq:vbar`/`eq:distrib` of the rectangular lemma**): if
  `(v, α, g, w)`
  satisfies `HJIneq` on `Ω`, and `H` is even in each momentum coordinate, then the folded pair
  satisfies `HJIneq` on the expanded box `U` with `H̄`. There is no interface term: the inequality
  contains no derivative of the test, and `φ ∘ (id × Φ_s)` is a test of the class again (it
  does not have to vanish on `∂Ω`), so each of the `3^N` cells contributes the inequality for its
  own
  test; the sign changes of the gradient disappear because `H` is even (`gap:BV-reflection`,
  `gap:rectangular`).
* `foldFun_memLp`, `foldGrad_memLp`: the `L^p` bounds, with the factor `3^N`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open AnalysisBase.Domains (boxFold boxFoldSign boxCellMap boxCellSign expandedBox)

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N}

/-- The lower corner `2a - b` of the expanded box `U`. -/
def expLo (a b : Point N) : Point N := fun i => 2 * a i - b i

/-- The upper corner `2b - a` of the expanded box `U`. -/
def expHi (a b : Point N) : Point N := fun i => 2 * b i - a i

/-- The Spec's open box with the corners `expLo`, `expHi` is the library's expanded box. -/
theorem boxOpen_exp : boxOpen (expLo a b) (expHi a b) = expandedBox a b := rfl

theorem boxMeasure_exp :
    boxMeasure (expLo a b) (expHi a b) = volume.restrict (expandedBox a b) := rfl

theorem cylMeasure_eq_timeProd (a b : Point N) (T : ℝ) :
    cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
  AnalysisBase.Domains.volume_restrict_slab_eq_prod a b 0 T

/-- **The Hamilton–Jacobi inequality `eq:distribution` on `(0,T') × Ω`**, for a pair `(v, α)` with a
gradient witness `g` and terminal datum `w`: for every nonnegative test of the class `C^{1,0}`,
`H(x,g) φ` is integrable and
`∬ (v φ_t + H(x,g) φ) ≤ ∬ α φ + ∫ w φ(T')`. -/
def HJIneq (a b : Point N) (T' : ℝ) (H : Point N → Point N → ℝ) (v α : SpaceTime N → ℝ)
    (g : SpaceTime N → Point N) (w : Point N → ℝ) : Prop :=
  ∀ φ : TestTimeC1 N, (∀ z, 0 ≤ φ.toFun z) →
    Integrable (fun z => H z.2 (g z) * φ.toFun z) (cylMeasure a b T') ∧
    (∫ z, (v z * φ.dt z + H z.2 (g z) * φ.toFun z) ∂(cylMeasure a b T')) ≤
      (∫ z, α z * φ.toFun z ∂(cylMeasure a b T'))
        + ∫ x, w x * φ.toFun (T', x) ∂(boxMeasure a b)

/-- The inequality of the class `𝒦` is `HJIneq` for the data of the pair. -/
theorem RelaxedData.IsAdmissible.hjIneq {T : ℝ} {H : Point N → Point N → ℝ} {uT : Point N → ℝ}
    {q r : ℝ} {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) :
    HJIneq a b T H d.v d.α d.g uT := fun φ hφ => hd.hj φ hφ

/-! ### The folded pair -/

/-- The folded function `v̄(t,x) = v(t, fold x)` (the paper's `v(t, y)` with `x = Φ_j(y)`). -/
def foldFun (a b : Point N) (v : SpaceTime N → ℝ) : SpaceTime N → ℝ :=
  fun z => v (z.1, boxFold a b z.2)

/-- The gradient of the folded function: `σ(x) · g(t, fold x)`, `σᵢ = ±1` the slope of the fold. -/
def foldGrad (a b : Point N) (g : SpaceTime N → Point N) : SpaceTime N → Point N :=
  fun z i => boxFoldSign a b z.2 i * g (z.1, boxFold a b z.2) i

/-- The reflected Hamiltonian `H̄(x,p) = H(fold x, p)` (the paper's `H̄(x,p) := H(y,p)`). -/
def foldHam (a b : Point N) (H : Point N → Point N → ℝ) : Point N → Point N → ℝ :=
  fun x p => H (boxFold a b x) p

/-- The reflected terminal datum `ū_T = w ∘ fold`. -/
def foldTerm (a b : Point N) (w : Point N → ℝ) : Point N → ℝ := fun x => w (boxFold a b x)

/-- The test `φ ∘ (id × Φ_s)` of the cell `s`: again a test of the class. -/
def cellTest (a b : Point N) (s : Fin N → SignType) (φ : TestTimeC1 N) : TestTimeC1 N where
  toFun := fun z => φ.toFun (z.1, boxCellMap a b s z.2)
  dt := fun z => φ.dt (z.1, boxCellMap a b s z.2)
  continuous := φ.continuous.comp (continuous_fst.prodMk
    ((AnalysisBase.Sobolev.BoxFoldSobolev.contDiff_boxCellMap (a := a) (b := b) s).continuous.comp
      continuous_snd))
  continuous_dt := φ.continuous_dt.comp (continuous_fst.prodMk
    ((AnalysisBase.Sobolev.BoxFoldSobolev.contDiff_boxCellMap (a := a) (b := b) s).continuous.comp
      continuous_snd))
  hasDerivAt := fun t x => φ.hasDerivAt t (boxCellMap a b s x)
  vanishes_near_zero := by
    obtain ⟨δ, hδ, h⟩ := φ.vanishes_near_zero
    exact ⟨δ, hδ, fun t ht x => h t ht _⟩

theorem cellTest_toFun (s : Fin N → SignType) (φ : TestTimeC1 N) (z : SpaceTime N) :
    (cellTest a b s φ).toFun z = φ.toFun (z.1, boxCellMap a b s z.2) := rfl

theorem cellTest_dt (s : Fin N → SignType) (φ : TestTimeC1 N) (z : SpaceTime N) :
    (cellTest a b s φ).dt z = φ.dt (z.1, boxCellMap a b s z.2) := rfl

/-! ### Boundedness of tests and integrability of products -/

/-- A test of the class is bounded, with its time derivative, on a compact set. -/
theorem TestTimeC1.exists_bound (θ : TestTimeC1 N) {K : Set (SpaceTime N)} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ z ∈ K, ‖θ.toFun z‖ ≤ C ∧ ‖θ.dt z‖ ≤ C := by
  obtain ⟨C1, h1⟩ := hK.exists_bound_of_continuousOn θ.continuous.continuousOn
  obtain ⟨C2, h2⟩ := hK.exists_bound_of_continuousOn θ.continuous_dt.continuousOn
  exact ⟨max C1 C2, fun z hz => ⟨(h1 z hz).trans (le_max_left _ _),
    (h2 z hz).trans (le_max_right _ _)⟩⟩

theorem cylinder_subset_Icc_prod (a b : Point N) (T : ℝ) :
    cylinder a b T ⊆ Icc 0 T ×ˢ Icc a b := fun z hz =>
  ⟨⟨hz.1.1.le, hz.1.2.le⟩, AnalysisBase.Domains.boxOpen_subset_Icc a b hz.2⟩

theorem integrable_mul_dt {T : ℝ} {f : SpaceTime N → ℝ} (hf : Integrable f (cylMeasure a b T))
    (θ : TestTimeC1 N) : Integrable (fun z => f z * θ.dt z) (cylMeasure a b T) := by
  obtain ⟨C, hC⟩ := θ.exists_bound (K := Icc (0 : ℝ) T ×ˢ Icc a b)
    (isCompact_Icc.prod isCompact_Icc)
  refine hf.mul_bdd (c := C) θ.continuous_dt.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
  exact (hC z (cylinder_subset_Icc_prod a b T hz)).2

theorem integrable_mul_toFun {T : ℝ} {f : SpaceTime N → ℝ} (hf : Integrable f (cylMeasure a b T))
    (θ : TestTimeC1 N) : Integrable (fun z => f z * θ.toFun z) (cylMeasure a b T) := by
  obtain ⟨C, hC⟩ := θ.exists_bound (K := Icc (0 : ℝ) T ×ˢ Icc a b)
    (isCompact_Icc.prod isCompact_Icc)
  refine hf.mul_bdd (c := C) θ.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
  exact (hC z (cylinder_subset_Icc_prod a b T hz)).1

theorem integrable_mul_terminal {T : ℝ} (hT : 0 ≤ T) {w : Point N → ℝ}
    (hw : Integrable w (boxMeasure a b)) (θ : TestTimeC1 N) :
    Integrable (fun x => w x * θ.toFun (T, x)) (boxMeasure a b) := by
  obtain ⟨C, hC⟩ := θ.exists_bound (K := Icc (0 : ℝ) T ×ˢ Icc a b)
    (isCompact_Icc.prod isCompact_Icc)
  refine hw.mul_bdd (c := C) (θ.continuous.comp (Continuous.prodMk_right T)).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem (AnalysisBase.Domains.measurableSet_boxOpen a b)] with x hx
  exact (hC (T, x) ⟨⟨hT, le_rfl⟩, AnalysisBase.Domains.boxOpen_subset_Icc a b hx⟩).1

/-! ### Evenness of the Hamiltonian at the points of the box -/

open Classical in
/-- `H` cut to `Ω`: it is even in each momentum coordinate everywhere iff `H` is, on `Ω`. -/
def evenCut (a b : Point N) (H : Point N → Point N → ℝ) : Point N → Point N → ℝ :=
  fun x p => if x ∈ boxOpen a b then H x p else 0

theorem isCoordEven_evenCut {H : Point N → Point N → ℝ} (hH : HypothesisEven a b H) :
    AnalysisBase.Domains.IsCoordEven (evenCut a b H) := by
  classical
  intro x p i
  by_cases hx : x ∈ boxOpen a b
  · simp only [evenCut, hx, ite_true]
    exact hH x hx i p
  · simp [evenCut, hx]

/-- `H(y, ε ⊙ p) = H(y, p)` for every coordinatewise sign `ε`, at `y ∈ Ω`. -/
theorem ham_sign {H : Point N → Point N → ℝ} (hH : HypothesisEven a b H) {y : Point N}
    (hy : y ∈ boxOpen a b) (p ε : Point N) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    H y (fun i => ε i * p i) = H y p := by
  have := (isCoordEven_evenCut hH).apply_sign y p ε hε
  simpa [evenCut, hy] using this

/-- **The reflected Hamiltonian at the folded gradient of a cell**: at `z` with `z.2 ∈ Ω`,
`H̄(Φ_s y, σ g(fold Φ_s y)) = H(y, g(y))`, by evenness (the paper's "chain rule and evenness",
2397-2401). -/
theorem foldHam_foldGrad_cell (hab : ∀ i, a i < b i) {H : Point N → Point N → ℝ}
    (hH : HypothesisEven a b H) (s : Fin N → SignType) {z : SpaceTime N} (hz : z.2 ∈ boxOpen a b)
    (g : SpaceTime N → Point N) :
    foldHam a b H (boxCellMap a b s z.2) (foldGrad a b g (z.1, boxCellMap a b s z.2)) =
      H z.2 (g z) := by
  have hab' : a ≤ b := fun i => (hab i).le
  have h1 := AnalysisBase.Domains.boxCellMap_comp_boxFold hab' s
    (AnalysisBase.Domains.boxOpen_subset_Icc a b hz)
  have h2 := AnalysisBase.Domains.boxFoldSign_eq_boxCellSign hab'
    (AnalysisBase.Domains.boxCellMap_mem_boxCell (s := s) hz)
  change H (boxFold a b (boxCellMap a b s z.2)) (fun i => boxFoldSign a b (boxCellMap a b s z.2) i *
    g (z.1, boxFold a b (boxCellMap a b s z.2)) i) = H z.2 (g z)
  rw [h1, h2]
  exact ham_sign hH hz (g z) _ (AnalysisBase.Domains.boxCellSign_eq s)

/-! ### The reflected pair satisfies the inequality on the expanded box -/

variable {H : Point N → Point N → ℝ}

/-- **The reflected pair satisfies `eq:distrib` on `(0,T') × U`**
(`lem:regularization2`, 2396-2406):
if `(v, α, g, w)` satisfies `HJIneq` on `Ω` and `H` is even in each momentum coordinate, then the
folded pair satisfies `HJIneq` on the expanded box `U = ∏(2aᵢ - bᵢ, 2bᵢ - aᵢ)` with the reflected
Hamiltonian `H̄(x,p) = H(fold x, p)`, the folded gradient and the terminal datum `w ∘ fold`.
The proof is the paper's: change variables over the `3^N` cells (Jacobian `±1`), apply the
inequality to the test `φ ∘ (id × Φ_s)` in each, and sum. -/
theorem reflect_hjIneq (hab : ∀ i, a i < b i) (hH : HypothesisEven a b H) {T' : ℝ}
    (hT' : 0 ≤ T') {v α : SpaceTime N → ℝ} {g : SpaceTime N → Point N} {w : Point N → ℝ}
    (hv : Integrable v (cylMeasure a b T')) (hα : Integrable α (cylMeasure a b T'))
    (hw : Integrable w (boxMeasure a b)) (h : HJIneq a b T' H v α g w) :
    HJIneq (expLo a b) (expHi a b) T' (foldHam a b H) (foldFun a b v) (foldFun a b α)
      (foldGrad a b g) (foldTerm a b w) := by
  classical
  have hab' : a ≤ b := fun i => (hab i).le
  intro φ hφ
  set μ : Measure ℝ := volume.restrict (Ioo 0 T') with hμ
  have hcylU : cylMeasure (expLo a b) (expHi a b) T' =
      μ.prod (volume.restrict (expandedBox a b)) := cylMeasure_eq_timeProd _ _ _
  have hcyl : cylMeasure a b T' = μ.prod (boxMeasure a b) := cylMeasure_eq_timeProd _ _ _
  have hae : ∀ᵐ z ∂(cylMeasure a b T'), z.2 ∈ boxOpen a b := by
    rw [hcyl]; exact AnalysisBase.Domains.ae_prod_snd_mem_boxOpen μ
  have hF : ∀ (f : SpaceTime N → ℝ) (s : Fin N → SignType), ∀ᵐ z ∂(cylMeasure a b T'),
      foldFun a b f (z.1, boxCellMap a b s z.2) = f z := fun f s => by
    filter_upwards [hae] with z hz
    change f (z.1, boxFold a b (boxCellMap a b s z.2)) = f z
    rw [AnalysisBase.Domains.boxCellMap_comp_boxFold hab' s
      (AnalysisBase.Domains.boxOpen_subset_Icc a b hz)]
  have hHcell : ∀ s : Fin N → SignType, ∀ᵐ z ∂(cylMeasure a b T'),
      foldHam a b H (boxCellMap a b s z.2) (foldGrad a b g (z.1, boxCellMap a b s z.2)) =
        H z.2 (g z) := fun s => by
    filter_upwards [hae] with z hz
    exact foldHam_foldGrad_cell hab hH s hz g
  have hI : ∀ {F : SpaceTime N → ℝ}, Integrable F (cylMeasure (expLo a b) (expHi a b) T') ↔
      ∀ s : Fin N → SignType,
        Integrable (fun z : SpaceTime N => F (z.1, boxCellMap a b s z.2)) (cylMeasure a b T') := by
    intro F
    rw [hcylU, AnalysisBase.Domains.integrable_prod_expandedBox_iff hab' μ, hcyl]
    exact Iff.rfl
  have hS : ∀ {F : SpaceTime N → ℝ}, Integrable F (cylMeasure (expLo a b) (expHi a b) T') →
      ∫ z, F z ∂(cylMeasure (expLo a b) (expHi a b) T') =
        ∑ s : Fin N → SignType, ∫ z, F (z.1, boxCellMap a b s z.2) ∂(cylMeasure a b T') := by
    intro F hFi
    rw [hcylU] at hFi ⊢
    rw [hcyl]
    exact AnalysisBase.Domains.integral_prod_expandedBox_eq_sum hab' μ hFi
  -- integrability of the three terms on `U`
  have hI1 : Integrable (fun z => foldFun a b v z * φ.dt z)
      (cylMeasure (expLo a b) (expHi a b) T') := by
    rw [hI]
    intro s
    refine (integrable_mul_dt hv (cellTest a b s φ)).congr ?_
    filter_upwards [hF v s] with z hz
    change v z * φ.dt (z.1, boxCellMap a b s z.2) =
      foldFun a b v (z.1, boxCellMap a b s z.2) * φ.dt (z.1, boxCellMap a b s z.2)
    rw [hz]
  have hIα : Integrable (fun z => foldFun a b α z * φ.toFun z)
      (cylMeasure (expLo a b) (expHi a b) T') := by
    rw [hI]
    intro s
    refine (integrable_mul_toFun hα (cellTest a b s φ)).congr ?_
    filter_upwards [hF α s] with z hz
    change α z * φ.toFun (z.1, boxCellMap a b s z.2) =
      foldFun a b α (z.1, boxCellMap a b s z.2) * φ.toFun (z.1, boxCellMap a b s z.2)
    rw [hz]
  have hHint : ∀ s : Fin N → SignType, Integrable
      (fun z => H z.2 (g z) * (cellTest a b s φ).toFun z) (cylMeasure a b T') :=
    fun s => (h (cellTest a b s φ) fun z => hφ _).1
  have hIH : Integrable (fun z => foldHam a b H z.2 (foldGrad a b g z) * φ.toFun z)
      (cylMeasure (expLo a b) (expHi a b) T') := by
    rw [hI]
    intro s
    refine (hHint s).congr ?_
    filter_upwards [hHcell s] with z hz
    change H z.2 (g z) * φ.toFun (z.1, boxCellMap a b s z.2) =
      foldHam a b H (boxCellMap a b s z.2) (foldGrad a b g (z.1, boxCellMap a b s z.2)) *
        φ.toFun (z.1, boxCellMap a b s z.2)
    rw [hz]
  refine ⟨hIH, ?_⟩
  -- the terminal term
  have hterm_cell : ∀ s : Fin N → SignType, ∀ᵐ y ∂(boxMeasure a b),
      foldTerm a b w (boxCellMap a b s y) * φ.toFun (T', boxCellMap a b s y) =
        w y * (cellTest a b s φ).toFun (T', y) := fun s => by
    filter_upwards [ae_restrict_mem (AnalysisBase.Domains.measurableSet_boxOpen a b)] with y hy
    change w (boxFold a b (boxCellMap a b s y)) * _ = _
    rw [AnalysisBase.Domains.boxCellMap_comp_boxFold hab' s
      (AnalysisBase.Domains.boxOpen_subset_Icc a b hy)]
    rfl
  have hterm : ∫ x, foldTerm a b w x * φ.toFun (T', x) ∂(boxMeasure (expLo a b) (expHi a b)) =
      ∑ s : Fin N → SignType, ∫ y, w y * (cellTest a b s φ).toFun (T', y) ∂(boxMeasure a b) := by
    change ∫ x in expandedBox a b, foldTerm a b w x * φ.toFun (T', x) = _
    have hint : IntegrableOn (fun x => foldTerm a b w x * φ.toFun (T', x)) (expandedBox a b) := by
      rw [AnalysisBase.Domains.integrableOn_expandedBox_iff hab']
      exact fun s => (integrable_mul_terminal hT' hw (cellTest a b s φ)).congr
        (by filter_upwards [hterm_cell s] with y hy; exact hy.symm)
    rw [AnalysisBase.Domains.integral_expandedBox_eq_sum hab' hint]
    exact Finset.sum_congr rfl fun s _ => integral_congr_ae (hterm_cell s)
  have hsum := hS (F := fun z => foldFun a b v z * φ.dt z +
    foldHam a b H z.2 (foldGrad a b g z) * φ.toFun z) (hI1.add hIH)
  rw [hsum, hS hIα, hterm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hs := (h (cellTest a b s φ) fun z => hφ _).2
  have e1 : ∫ z, (foldFun a b v (z.1, boxCellMap a b s z.2) * φ.dt (z.1, boxCellMap a b s z.2)
      + foldHam a b H (boxCellMap a b s z.2) (foldGrad a b g (z.1, boxCellMap a b s z.2)) *
        φ.toFun (z.1, boxCellMap a b s z.2)) ∂(cylMeasure a b T') =
      ∫ z, (v z * (cellTest a b s φ).dt z + H z.2 (g z) * (cellTest a b s φ).toFun z)
        ∂(cylMeasure a b T') := by
    refine integral_congr_ae ?_
    filter_upwards [hF v s, hHcell s] with z hz1 hz2
    change _ = v z * φ.dt (z.1, boxCellMap a b s z.2) +
      H z.2 (g z) * φ.toFun (z.1, boxCellMap a b s z.2)
    rw [hz1, hz2]
  have e2 : ∫ z, foldFun a b α (z.1, boxCellMap a b s z.2) * φ.toFun (z.1, boxCellMap a b s z.2)
      ∂(cylMeasure a b T') = ∫ z, α z * (cellTest a b s φ).toFun z ∂(cylMeasure a b T') := by
    refine integral_congr_ae ?_
    filter_upwards [hF α s] with z hz
    show foldFun a b α (z.1, boxCellMap a b s z.2) * _ = α z * _
    rw [hz]
    rfl
  refine (le_of_eq e1).trans (hs.trans (le_of_eq ?_))
  rw [e2]

/-! ### `L^p` under the fold -/

/-- `|boxFoldSign| = 1`: the slope of the fold is `±1`. -/
theorem abs_boxFoldSign (x : Point N) (i : Fin N) : |boxFoldSign a b x i| = 1 := by
  unfold boxFoldSign AnalysisBase.Domains.foldSign1D
  split_ifs <;> simp

theorem measurable_boxFoldSign_apply (i : Fin N) :
    Measurable (fun x : Point N => boxFoldSign a b x i) := by
  unfold boxFoldSign AnalysisBase.Domains.foldSign1D
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt (measurable_pi_apply i) measurable_const).union
    (measurableSet_lt measurable_const (measurable_pi_apply i))

theorem foldGrad_abs (g : SpaceTime N → Point N) (z : SpaceTime N) (i : Fin N) :
    |foldGrad a b g z i| = |g (z.1, boxFold a b z.2) i| := by
  simp [foldGrad, abs_mul, abs_boxFoldSign]

/-- **`L^p` membership under the fold** (the `3^N` cells, `memLp_prod_expandedBox_comp_boxFold`). -/
theorem foldFun_memLp (hab : ∀ i, a i < b i) {T' : ℝ} {p : ENNReal} {f : SpaceTime N → ℝ}
    (hf : MemLp f p (cylMeasure a b T')) :
    MemLp (foldFun a b f) p (cylMeasure (expLo a b) (expHi a b) T') := by
  have hab' : a ≤ b := fun i => (hab i).le
  rw [cylMeasure_eq_timeProd] at hf ⊢
  exact AnalysisBase.Domains.memLp_prod_expandedBox_comp_boxFold hab' _ hf

theorem foldFun_integrable (hab : ∀ i, a i < b i) {T' : ℝ} {f : SpaceTime N → ℝ}
    (hf : Integrable f (cylMeasure a b T')) :
    Integrable (foldFun a b f) (cylMeasure (expLo a b) (expHi a b) T') :=
  memLp_one_iff_integrable.1 (foldFun_memLp hab (memLp_one_iff_integrable.2 hf))

/-- The folded gradient component is in `L^p(U)` if the original is in `L^p(Ω)`. -/
theorem foldGrad_memLp (hab : ∀ i, a i < b i) {T' : ℝ} {p : ENNReal}
    {g : SpaceTime N → Point N} {i : Fin N}
    (hg : MemLp (fun z => g z i) p (cylMeasure a b T')) :
    MemLp (fun z => foldGrad a b g z i) p (cylMeasure (expLo a b) (expHi a b) T') := by
  have h1 := foldFun_memLp hab hg
  refine h1.of_le ?_ (Eventually.of_forall fun z => ?_)
  · exact (((measurable_boxFoldSign_apply (a := a) (b := b) i).comp
      measurable_snd).aestronglyMeasurable).mul h1.aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, foldGrad_abs]
    rfl

/-- **The `L^p` norms under the fold**: `∫_{(0,T') × U} |f̄|^p = 3^N ∫_{(0,T') × Ω} |f|^p`. -/
theorem foldFun_integral_rpow (hab : ∀ i, a i < b i) {T' : ℝ} (f : SpaceTime N → ℝ) (p : ℝ) :
    ∫ z, |foldFun a b f z| ^ p ∂(cylMeasure (expLo a b) (expHi a b) T') =
      (3 : ℝ) ^ N * ∫ z, |f z| ^ p ∂(cylMeasure a b T') := by
  have hab' : a ≤ b := fun i => (hab i).le
  rw [cylMeasure_eq_timeProd, cylMeasure_eq_timeProd]
  have := AnalysisBase.Domains.integral_prod_expandedBox_comp_boxFold hab'
    (volume.restrict (Ioo 0 T')) (fun z : SpaceTime N => |f z| ^ p)
  rw [smul_eq_mul] at this
  exact this

end GomesRicciardiChallenge

end
