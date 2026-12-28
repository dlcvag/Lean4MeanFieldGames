/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPullback
import AnalysisBase.Sobolev.CylinderPeriodicExtension

/-!
# Pull back to the box: periodization of a box test

A `C¹` test `ψ` on `ℝ × ℝᴺ` which vanishes outside `ℝ × K`, `K` a compact subset of the open box
`Ω`, is the restriction to the central cell of a periodic `C¹` test of the torus cylinder
(`GR-BV-3`, step (iii)). The periodic test is obtained from `exists_periodicTest` applied to the
rescaled function `ψ'(t, x) = ψ(t, a + 2 (b - a) x)`, which is supported in `ℝ × (0, 1/2)ᴺ`.

* `exists_periodTest_of_box`: the periodic test `P`, with `P.toCylinder`, `P.timeDeriv`,
  `P.spaceDeriv i` equal *at every point* of the torus cylinder to the indicator of the central
  strip times `ψ ∘ boxPullMap`, `(∂ₜψ) ∘ boxPullMap`, `2 (bᵢ - aᵢ) (∂ᵢψ) ∘ boxPullMap`. The
  statement holds at every point, not only almost everywhere, because it is integrated against
  time measures which may charge null sets.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic AnalysisBase.Sobolev.CylinderPeriodicExtension
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ}

/-- The rescaled test `ψ'(t, x) = ψ(t, a + 2 (b - a) x)` on `ℝ × ℝᴺ` (Euclidean coordinates). -/
def unitTest (a b : Fin N → ℝ) (ψ : ℝ × (Fin N → ℝ) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin N)) : ℝ :=
  ψ (p.1, cubeAffine a b (WithLp.ofLp p.2))

theorem contDiff_unitTest {ψ : ℝ × (Fin N → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (unitTest a b ψ) := by
  unfold unitTest
  refine hψ.comp (contDiff_fst.prodMk ?_)
  exact (contDiff_cubeAffine.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).comp
    ((PiLp.contDiff_ofLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin N => ℝ)).comp contDiff_snd)

theorem hasDerivAt_line_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

/-- The derivative of the rescaled test along a direction on which the rescaling is affine. -/
theorem fderiv_unitTest_eq {ψ : ℝ × (Fin N → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (p v : ℝ × EuclideanSpace ℝ (Fin N)) (w : ℝ × (Fin N → ℝ))
    (hE : ∀ r : ℝ, (((p + r • v).1, cubeAffine a b (WithLp.ofLp (p + r • v).2)) :
      ℝ × (Fin N → ℝ)) = (p.1, cubeAffine a b (WithLp.ofLp p.2)) + r • w) :
    fderiv ℝ (unitTest a b ψ) p v = fderiv ℝ ψ (p.1, cubeAffine a b (WithLp.ofLp p.2)) w := by
  have h1 := hasDerivAt_line_aux ((contDiff_unitTest (a := a) (b := b) hψ).differentiable
    one_ne_zero p) v
  have h2 := hasDerivAt_line_aux (hψ.differentiable one_ne_zero
    (p.1, cubeAffine a b (WithLp.ofLp p.2))) w
  have : (fun r : ℝ => unitTest a b ψ (p + r • v)) =
      fun r => ψ ((p.1, cubeAffine a b (WithLp.ofLp p.2)) + r • w) := by
    funext r; simp only [unitTest, hE r]
  rw [this] at h1
  exact h1.unique h2

theorem fderiv_unitTest_time {ψ : ℝ × (Fin N → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (p : ℝ × EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (unitTest a b ψ) p (1, 0) =
      fderiv ℝ ψ (p.1, cubeAffine a b (WithLp.ofLp p.2)) (1, 0) :=
  fderiv_unitTest_eq hψ p (1, 0) (1, 0) fun r => by
    refine Prod.ext (by simp) ?_
    simp

theorem fderiv_unitTest_space {ψ : ℝ × (Fin N → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (p : ℝ × EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    fderiv ℝ (unitTest a b ψ) p (0, EuclideanSpace.single i 1) =
      2 * (b i - a i) *
        fderiv ℝ ψ (p.1, cubeAffine a b (WithLp.ofLp p.2)) (0, Pi.single i 1) := by
  have h := fderiv_unitTest_eq (a := a) (b := b) hψ p (0, EuclideanSpace.single i 1)
    ((0 : ℝ), (2 * (b i - a i)) • (Pi.single i (1 : ℝ) : Fin N → ℝ)) (fun r => by
      refine Prod.ext (by simp) ?_
      ext k
      by_cases hk : k = i
      · subst hk
        simp [cubeAffine, EuclideanSpace.single, PiLp.single_apply]
        ring
      · simp [cubeAffine, EuclideanSpace.single, PiLp.single_apply, hk])
  rw [h]
  have : ((0 : ℝ), (2 * (b i - a i)) • (Pi.single i (1 : ℝ) : Fin N → ℝ)) =
      (2 * (b i - a i)) • ((0 : ℝ), (Pi.single i (1 : ℝ) : Fin N → ℝ)) := by simp
  rw [this, map_smul, smul_eq_mul]

/-- The set of the rescaled coordinates of the open box: `(0, 1/2)ᴺ`. -/
def halfCell (N : ℕ) : Set (Fin N → ℝ) := Set.pi univ fun _ => Ioo (0 : ℝ) (1 / 2)

theorem mem_halfCell {x : Fin N → ℝ} : x ∈ halfCell N ↔ ∀ i, x i ∈ Ioo (0 : ℝ) (1 / 2) := by
  simp [halfCell]

/-- Compact sets of the open box correspond to compact sets of the half cell. -/
theorem cubeAffineInv_mem_halfCell (hlt : ∀ i, a i < b i) {y : Fin N → ℝ}
    (hy : y ∈ boxOpen a b) : cubeAffineInv a b y ∈ halfCell N := by
  rw [mem_halfCell]
  intro i
  have h1 := (mem_boxOpen a b).1 hy i
  have h2 := hlt i
  simp only [cubeAffineInv, mem_Ioo]
  have hp : 0 < 2 * (b i - a i) := by linarith
  constructor
  · exact div_pos (by linarith [h1.1]) hp
  · rw [div_lt_iff₀ hp]; linarith [h1.2]

theorem torusQuotient_torusSection' (ξ : UnitAddTorus (Fin N)) :
    torusQuotient N (torusSection N ξ) = ξ := (cellEquiv N).symm_apply_apply ξ

theorem cubeQ_torusSection (ξ : UnitAddTorus (Fin N)) :
    cubeQ N (WithLp.ofLp (torusSection N ξ)) = ξ := by
  rw [cubeQ_eq]
  simpa using torusQuotient_torusSection' ξ

theorem halfCell_subset_cubeIco : halfCell N ⊆ cubeIco N := fun x hx i _ => by
  have := (mem_halfCell.1 hx) i
  exact ⟨this.1.le, by linarith [this.2]⟩

/-- **A box test with compact space support is the restriction to the central strip of a periodic
test.** For every point `z = (t, ξ)` of the torus cylinder, the periodic test, its time derivative
and its space derivatives are the indicator of the central strip times the box test, its time
derivative and `2 (bᵢ - aᵢ)` times its space derivative, evaluated at `boxPullMap z`. -/
theorem exists_periodTest_of_box (hlt : ∀ i, a i < b i) {ψ : ℝ × (Fin N → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {K : Set (Fin N → ℝ)} (hK : IsCompact K) (hKΩ : K ⊆ boxOpen a b)
    (hvan : ∀ t y, y ∉ K → ψ (t, y) = 0) :
    ∃ P : C1PeriodicTest N,
      (∀ z, P.toCylinder z =
        (centralStrip a b).indicator (fun z => ψ (boxPullMap a b z)) z) ∧
      (∀ z, P.timeDeriv z =
        (centralStrip a b).indicator (fun z => fderiv ℝ ψ (boxPullMap a b z) (1, 0)) z) ∧
      (∀ i z, P.spaceDeriv i z =
        (centralStrip a b).indicator (fun z => 2 * (b i - a i) *
          fderiv ℝ ψ (boxPullMap a b z) (0, Pi.single i 1)) z) := by
  classical
  set K' : Set (EuclideanSpace ℝ (Fin N)) :=
    (fun y => WithLp.toLp 2 (cubeAffineInv a b y)) '' K with hK'
  have hK'c : IsCompact K' := hK.image (by
    unfold cubeAffineInv
    exact (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp
      (continuous_pi fun i => ((continuous_apply i).sub continuous_const).div_const _))
  have hK'half : ∀ x ∈ K', ∀ i, x i ∈ Ioo (0 : ℝ) (1 / 2) := by
    rintro x ⟨y, hy, rfl⟩ i
    exact (mem_halfCell.1 (cubeAffineInv_mem_halfCell hlt (hKΩ hy))) i
  have hsupp : Function.support (unitTest a b ψ) ⊆ univ ×ˢ K' := by
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    have hmem : cubeAffine a b (WithLp.ofLp p.2) ∈ K := by
      by_contra hn
      exact hp (hvan _ _ hn)
    refine ⟨_, hmem, ?_⟩
    simp [cubeAffineInv_cubeAffine hlt]
  have htsupp : tsupport (unitTest a b ψ) ⊆ univ ×ˢ K' :=
    closure_minimal hsupp (isClosed_univ.prod hK'c.isClosed)
  have hs : tsupport (unitTest a b ψ) ⊆ univ ×ˢ openUnitCell N := fun p hp => by
    refine ⟨mem_univ _, fun i => ?_⟩
    have := hK'half _ (htsupp hp).2 i
    exact ⟨this.1, by linarith [this.2]⟩
  obtain ⟨P, h1, h2, -⟩ := exists_periodicTest (contDiff_unitTest hψ) hs
  -- the value at a section point
  have hval : ∀ (t : ℝ) (ξ : UnitAddTorus (Fin N)),
      (∀ i, (torusSection N ξ) i ∈ Ioo (0 : ℝ) (1 / 2)) →
        cellCoord a b ξ = cubeAffine a b (WithLp.ofLp (torusSection N ξ)) := by
    intro t ξ hx
    have hxI : WithLp.ofLp (torusSection N ξ) ∈ cubeIco N := fun i _ =>
      ⟨(hx i).1.le, by linarith [(hx i).2]⟩
    unfold cellCoord
    rw [← cubeQ_torusSection ξ, cubeSecIco_cubeQ_of_mem hxI, cubeQ_torusSection]
  have hnot : ∀ ξ : UnitAddTorus (Fin N),
      ¬ (∀ i, (torusSection N ξ) i ∈ Ioo (0 : ℝ) (1 / 2)) → ξ ∉ centralTorus a b := by
    intro ξ hx hξ
    apply hx
    have h0' := (cubeAffine_mem_boxOpen_iff hlt).1 hξ
    have hmem : WithLp.toLp 2 (cubeSecIco N ξ) ∈ euclideanCell N := fun i =>
      ⟨(h0' i).1, by linarith [(h0' i).2]⟩
    have hq : torusQuotient N (WithLp.toLp 2 (cubeSecIco N ξ)) = ξ := by
      exact cubeQ_cubeSecIco N ξ
    have : torusSection N ξ = WithLp.toLp 2 (cubeSecIco N ξ) := by
      conv_lhs => rw [← hq]
      exact torusSection_torusQuotient hmem
    intro i
    rw [this]
    exact h0' i
  have hz0 : ∀ ξ : UnitAddTorus (Fin N), (∀ i, (torusSection N ξ) i ∈ Ioo (0 : ℝ) (1 / 2)) →
      ξ ∈ centralTorus a b := by
    intro ξ hx
    show cellCoord a b ξ ∈ boxOpen a b
    rw [hval 0 ξ hx]
    exact (cubeAffine_mem_boxOpen_iff hlt).2 hx
  refine ⟨P, fun z => ?_, fun z => ?_, fun i z => ?_⟩
  · -- the value
    have hx := torusSection_mem_cell N z.2
    have e : P.toCylinder z = unitTest a b ψ (z.1, torusSection N z.2) := by
      change P (cylinderSection N z) = _
      exact h1 z.1 _ hx
    rw [e]
    by_cases hA : ∀ i, (torusSection N z.2) i ∈ Ioo (0 : ℝ) (1 / 2)
    · have hmem : z ∈ centralStrip a b := ⟨mem_univ _, hz0 z.2 hA⟩
      rw [indicator_of_mem hmem]
      simp only [unitTest, boxPullMap, hval z.1 z.2 hA]
    · have hmem : z ∉ centralStrip a b := fun h => hnot z.2 hA h.2
      rw [indicator_of_notMem hmem]
      refine hvan _ _ fun hKy => ?_
      have := (cubeAffine_mem_boxOpen_iff hlt).1 (hKΩ hKy)
      exact hA fun i => this i
  · -- the time derivative
    have hx := torusSection_mem_cell N z.2
    have e : P.timeDeriv z = fderiv ℝ (unitTest a b ψ) (z.1, torusSection N z.2) (1, 0) := by
      change fderiv ℝ P (z.1, torusSection N z.2) (1, 0) = _
      rw [h2 z.1 _ hx]
    rw [e]
    by_cases hA : ∀ i, (torusSection N z.2) i ∈ Ioo (0 : ℝ) (1 / 2)
    · have hmem : z ∈ centralStrip a b := ⟨mem_univ _, hz0 z.2 hA⟩
      rw [indicator_of_mem hmem, fderiv_unitTest_time hψ]
      simp only [boxPullMap, hval z.1 z.2 hA]
    · have hmem : z ∉ centralStrip a b := fun h => hnot z.2 hA h.2
      rw [indicator_of_notMem hmem]
      have : (z.1, torusSection N z.2) ∉ tsupport (unitTest a b ψ) := fun h => by
        exact hA (hK'half _ (htsupp h).2)
      rw [fderiv_of_notMem_tsupport ℝ this]
      rfl
  · -- the space derivative
    have hx := torusSection_mem_cell N z.2
    have e : P.spaceDeriv i z =
        fderiv ℝ (unitTest a b ψ) (z.1, torusSection N z.2) (0, EuclideanSpace.single i 1) := by
      change fderiv ℝ P (z.1, torusSection N z.2) (0, EuclideanSpace.single i 1) = _
      rw [h2 z.1 _ hx]
    rw [e]
    by_cases hA : ∀ i, (torusSection N z.2) i ∈ Ioo (0 : ℝ) (1 / 2)
    · have hmem : z ∈ centralStrip a b := ⟨mem_univ _, hz0 z.2 hA⟩
      rw [indicator_of_mem hmem, fderiv_unitTest_space hψ]
      simp only [boxPullMap, hval z.1 z.2 hA]
    · have hmem : z ∉ centralStrip a b := fun h => hnot z.2 hA h.2
      rw [indicator_of_notMem hmem]
      have : (z.1, torusSection N z.2) ∉ tsupport (unitTest a b ψ) := fun h => by
        exact hA (hK'half _ (htsupp h).2)
      rw [fderiv_of_notMem_tsupport ℝ this]
      rfl

end

end AnalysisBase.BoundedVariation
