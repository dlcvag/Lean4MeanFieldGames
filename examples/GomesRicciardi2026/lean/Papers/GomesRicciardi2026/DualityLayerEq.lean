/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityLayer
import AnalysisBase.Domains.BoxPartialDerivative

/-!
# The weak equation for the inflow layer: the two one-dimensional identities

Record: `docs/proposals/GR-DUALITY-3.md`, section 2.

* `C1Cyl.hasDerivAt_time`: the `t`-derivative of a `C¹` pair along a vertical line in `Q_T`;
* `time_ibp`: for fixed `x ∈ Ω`, `∫₀ᵀ (m̄ ξ_t + (Σ_i h_i) ξ) dt = -m₀(x) ξ(0,x)` (`ξ(T,x) = 0`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {J : SpaceTime N → ℝ}

theorem C1Cyl.hasDerivAt_time (ξ : C1Cyl a b T) {t : ℝ} {x : Point N}
    (h : (t, x) ∈ cylinder a b T) : HasDerivAt (fun s => ξ.val (s, x)) (ξ.dt (t, x)) t := by
  have h1 := (ξ.hasFDerivAt_val h).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h1

theorem C1Cyl.val_top (ξ : C1Cyl a b T) (hξ : ξ ∈ topVanish a b T) {x : Point N}
    (hx : x ∈ boxClosed a b) (hT : 0 ≤ T) : ξ.val (T, x) = 0 := by
  have hmem : ((T, x) : SpaceTime N) ∈ closedCylinder a b T := ⟨⟨hT, le_rfl⟩, hx⟩
  rw [C1Cyl.val_of_mem ξ hmem]
  exact hξ ⟨(T, x), hmem⟩ rfl

/-- **Integration by parts in time** for the layer density `m₀(x) + massBulk`. -/
theorem time_ibp (hT : 0 < T) (hJ : Continuous J) (ξ : C1Cyl a b T) (hξ : ξ ∈ topVanish a b T)
    {x : Point N} (hx : x ∈ boxOpen a b) (m0x : ℝ) :
    ∫ t in Ioo 0 T, (m0x + massBulk a b J (t, x)) * ξ.dt (t, x) =
      -(m0x * ξ.val (0, x)) - ∫ t in Ioo 0 T, (∑ i, inflow a b J i (t, x)) * ξ.val (t, x) := by
  have hxc : x ∈ boxClosed a b := boxOpen_subset a b hx
  set u : ℝ → ℝ := fun t => m0x + massBulk a b J (t, x) with hudef
  set v : ℝ → ℝ := fun t => ξ.val (t, x) with hvdef
  have hu : ∀ t, HasDerivAt u (∑ i, inflow a b J i (t, x)) t := fun t =>
    (hasDerivAt_massBulk hJ t x).const_add m0x
  have hvd : ∀ t ∈ Ioo 0 T, HasDerivAt v (ξ.dt (t, x)) t := fun t ht =>
    ξ.hasDerivAt_time ⟨ht, hx⟩
  have hucont : Continuous u :=
    ((continuous_massBulk hJ).comp (continuous_id.prodMk continuous_const)).const_add m0x
  have hmemI : ∀ t ∈ Icc 0 T, ((t, x) : SpaceTime N) ∈ closedCylinder a b T :=
    fun t ht => ⟨ht, hxc⟩
  have hvcont : ContinuousOn v (Icc 0 T) :=
    ξ.continuousOn_val.comp (continuous_id.prodMk continuous_const).continuousOn hmemI
  have hdcont : ContinuousOn (fun t => ξ.dt (t, x)) (Icc 0 T) :=
    (ξ.continuousOn_der_apply (1, 0)).comp (continuous_id.prodMk continuous_const).continuousOn
      hmemI
  have hu'cont : Continuous (fun t => ∑ i, inflow a b J i (t, x)) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_inflow hJ i).comp (continuous_id.prodMk continuous_const)
  have hI1 : IntervalIntegrable (fun t => (∑ i, inflow a b J i (t, x)) * v t) volume 0 T :=
    (hu'cont.continuousOn.mul hvcont).intervalIntegrable_of_Icc hT.le
  have hI2 : IntervalIntegrable (fun t => u t * ξ.dt (t, x)) volume 0 T :=
    (hucont.continuousOn.mul hdcont).intervalIntegrable_of_Icc hT.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (hucont.continuousOn.mul hvcont)
    (fun t ht => (hu t).mul (hvd t ht)) (hI1.add hI2)
  rw [intervalIntegral.integral_add hI1 hI2] at hFTC
  have hvT : v T = 0 := ξ.val_top hξ hxc hT.le
  have hu0 : u 0 = m0x := by simp [hudef, massBulk_zero]
  simp only [Pi.mul_apply] at hFTC
  rw [hvT, hu0] at hFTC
  have e1 : ∫ t in Ioo 0 T, (m0x + massBulk a b J (t, x)) * ξ.dt (t, x) =
      ∫ t in (0 : ℝ)..T, u t * ξ.dt (t, x) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  have e2 : ∫ t in Ioo 0 T, (∑ i, inflow a b J i (t, x)) * ξ.val (t, x) =
      ∫ t in (0 : ℝ)..T, (∑ i, inflow a b J i (t, x)) * v t := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  rw [e1, e2]
  have hv0 : v 0 = ξ.val (0, x) := rfl
  rw [hv0] at hFTC
  linarith

/-! ### Integration by parts in `x_i` -/

section Space

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {J : SpaceTime (n + 1) → ℝ}

theorem insertNth_mem_boxOpen (i : Fin (n + 1)) {y : Fin n → ℝ}
    (hy : y ∈ pi univ (fun k => Ioo ((a ∘ i.succAbove) k) ((b ∘ i.succAbove) k))) {s : ℝ}
    (hs : s ∈ Ioo (a i) (b i)) : (i.insertNth s y : Point (n + 1)) ∈ boxOpen a b := by
  intro k _
  rcases i.eq_self_or_eq_succAbove k with rfl | ⟨l, rfl⟩
  · simpa using hs
  · simpa using hy l (mem_univ l)

theorem insertNth_mem_boxClosed (i : Fin (n + 1)) {y : Fin n → ℝ}
    (hy : y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) {s : ℝ}
    (hs : s ∈ Icc (a i) (b i)) : (i.insertNth s y : Point (n + 1)) ∈ boxClosed a b := by
  intro k _
  rcases i.eq_self_or_eq_succAbove k with rfl | ⟨l, rfl⟩
  · simpa using hs
  · exact ⟨by simpa using hy.1 l, by simpa using hy.2 l⟩

theorem fluxComp_insertNth (hab : ∀ i, a i < b i) (i : Fin (n + 1)) (t s : ℝ) (y : Fin n → ℝ) :
    fluxComp a b J i (t, i.insertNth s y) =
      J (t, i.insertNth (a i) y) * layer (b i - a i) (s - a i) -
        J (t, i.insertNth (b i) y) * layer (b i - a i) (b i - s) := by
  simp [fluxComp, faceA, faceB, Fin.update_insertNth]

theorem inflow_insertNth (i : Fin (n + 1)) (t s : ℝ) (y : Fin n → ℝ) :
    inflow a b J i (t, i.insertNth s y) =
      -(J (t, i.insertNth (a i) y) * dlayer (b i - a i) (s - a i) +
        J (t, i.insertNth (b i) y) * dlayer (b i - a i) (b i - s)) := by
  simp [inflow, faceA, faceB, Fin.update_insertNth]

theorem fluxComp_face_b (hab : ∀ i, a i < b i) (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    fluxComp a b J i (t, i.insertNth (b i) y) = -J (t, i.insertNth (b i) y) := by
  rw [fluxComp_insertNth hab, layer_self (sub_pos.2 (hab i)).ne', sub_self, layer_zero]
  ring

theorem fluxComp_face_a (hab : ∀ i, a i < b i) (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    fluxComp a b J i (t, i.insertNth (a i) y) = J (t, i.insertNth (a i) y) := by
  rw [fluxComp_insertNth hab, sub_self, layer_zero, layer_self (sub_pos.2 (hab i)).ne']
  ring

/-- The one-coordinate identity at fixed time: `∫_Ω (w̄_i ∂_iξ - h_i ξ) dx = -∫_{x_i=b_i} Jξ
- ∫_{x_i=a_i} Jξ` (face integrals as slice integrals). -/
theorem space_ibp (hab : ∀ i, a i < b i) (hJ : Continuous J) (ξ : C1Cyl a b T) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (i : Fin (n + 1)) :
    ∫ x in Icc a b, (fluxComp a b J i (t, x) * ξ.der (t, x) (0, Pi.single i 1) -
        inflow a b J i (t, x) * ξ.val (t, x)) =
      -(∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          J (t, i.insertNth (b i) y) * ξ.val (t, i.insertNth (b i) y)) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          J (t, i.insertNth (a i) y) * ξ.val (t, i.insertNth (a i) y) := by
  have hle : a ≤ b := fun k => (hab k).le
  have hmemC : ∀ x ∈ Icc a b, ((t, x) : SpaceTime (n + 1)) ∈ closedCylinder a b T := by
    intro x hx
    refine ⟨Ioo_subset_Icc_self ht, ?_⟩
    rw [boxClosed, Set.pi_univ_Icc]; exact hx
  have hct : Continuous fun x : Point (n + 1) => ((t, x) : SpaceTime (n + 1)) :=
    continuous_const.prodMk continuous_id
  have hFc : ContinuousOn (fun x => fluxComp a b J i (t, x) * ξ.val (t, x)) (Icc a b) :=
    (((continuous_fluxComp hJ i).comp hct).continuousOn).mul
      (ξ.continuousOn_val.comp hct.continuousOn hmemC)
  have hDc : ContinuousOn (fun x => fluxComp a b J i (t, x) * ξ.der (t, x) (0, Pi.single i 1) -
      inflow a b J i (t, x) * ξ.val (t, x)) (Icc a b) :=
    ((((continuous_fluxComp hJ i).comp hct).continuousOn).mul
      ((ξ.continuousOn_der_apply (0, Pi.single i 1)).comp hct.continuousOn hmemC)).sub
      ((((continuous_inflow hJ i).comp hct).continuousOn).mul
        (ξ.continuousOn_val.comp hct.continuousOn hmemC))
  have key := AnalysisBase.Domains.integral_Icc_partial hle i hFc hDc (fun y hy s hs => by
    have hx : (i.insertNth s y : Point (n + 1)) ∈ boxOpen a b := insertNth_mem_boxOpen i hy hs
    have hz : ((t, i.insertNth s y) : SpaceTime (n + 1)) ∈ cylinder a b T := ⟨ht, hx⟩
    -- the flux component along `x_i`
    have hF1 : HasDerivAt (fun s' => fluxComp a b J i (t, i.insertNth s' y))
        (-inflow a b J i (t, i.insertNth s y)) s := by
      have e : (fun s' => fluxComp a b J i (t, i.insertNth s' y)) = fun s' =>
          J (t, i.insertNth (a i) y) * layer (b i - a i) (s' - a i) -
            J (t, i.insertNth (b i) y) * layer (b i - a i) (b i - s') :=
        funext fun s' => fluxComp_insertNth hab i t s' y
      rw [e, inflow_insertNth]
      have h1 : HasDerivAt (fun s' => layer (b i - a i) (s' - a i)) (dlayer (b i - a i) (s - a i))
          s := (hasDerivAt_layer (s - a i)).comp_sub_const s (a i)
      have h2 : HasDerivAt (fun s' => layer (b i - a i) (b i - s'))
          (-dlayer (b i - a i) (b i - s)) s := (hasDerivAt_layer (b i - s)).comp_const_sub (b i) s
      convert (h1.const_mul (J (t, i.insertNth (a i) y))).sub
        (h2.const_mul (J (t, i.insertNth (b i) y))) using 1
      ring
    -- the test function along `x_i`
    have hF2 : HasDerivAt (fun s' => ξ.val (t, i.insertNth s' y))
        (ξ.der (t, i.insertNth s y) (0, Pi.single i 1)) s := by
      have hu : HasDerivAt (fun s' : ℝ =>
          ((t, Function.update (i.insertNth s y : Point (n + 1)) i s') : SpaceTime (n + 1)))
          (0, Pi.single i 1) s := by
        have := (hasDerivAt_const s t).prodMk
          (hasDerivAt_update (i.insertNth s y : Point (n + 1)) i s)
        simpa using this
      have hl : HasFDerivAt ξ.val (ξ.der (t, i.insertNth s y))
          ((fun s' : ℝ => ((t, Function.update (i.insertNth s y : Point (n + 1)) i s')
            : SpaceTime (n + 1))) s) := by
        simp only [Fin.update_insertNth]; exact ξ.hasFDerivAt_val hz
      have := hl.comp_hasDerivAt s hu
      have e : (fun s' => ξ.val (t, i.insertNth s' y)) = ξ.val ∘ (fun s' : ℝ =>
          ((t, Function.update (i.insertNth s y : Point (n + 1)) i s') : SpaceTime (n + 1))) :=
        funext fun s' => by simp [Fin.update_insertNth]
      rw [e]; exact this
    have := hF1.mul hF2
    convert this using 1
    ring)
  rw [key]
  have h1 : (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      fluxComp a b J i (t, i.insertNth (b i) y) * ξ.val (t, i.insertNth (b i) y)) =
      -(∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        J (t, i.insertNth (b i) y) * ξ.val (t, i.insertNth (b i) y)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [fluxComp_face_b hab]; ring
  have h2 : (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      fluxComp a b J i (t, i.insertNth (a i) y) * ξ.val (t, i.insertNth (a i) y)) =
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        J (t, i.insertNth (a i) y) * ξ.val (t, i.insertNth (a i) y) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [fluxComp_face_a hab]
  rw [h1, h2]

end Space

end GomesRicciardiChallenge
end
