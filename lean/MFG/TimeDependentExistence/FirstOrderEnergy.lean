/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel

/-!
# First-order energy estimates for time-dependent mean-field games

This module proves the value-function lower bound and the first-order Lasry–Lions energy estimate
for classical solutions of the time-dependent quadratic-Hamiltonian mean-field game system on the
torus, following Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems*
(`GPV`, 2016):

* `MFG.TimeDependentExistence.valueFunction_lower_bound` (`GPV`, Proposition 6.2, p. 62): when
  $F \ge 0$ on $(0, \infty)$, any classical solution satisfies
  $u(t, x) \ge -\|u_T\|_{L^\infty(\mathbb{T}^d)} - (T - t)\|V\|_{L^\infty(\mathbb{T}^d)}$ on
  $[0, T] \times \mathbb{T}^d$.
* `MFG.TimeDependentExistence.timeDependent_first_order_energy_bound` (`GPV`, Proposition 6.6,
  p. 63): under condition `(6.4)` on the coupling $F$, there exists a constant $C > 0$ depending
  only on the problem data such that every classical solution $(u, m)$ satisfies
  $\int_0^T \int_{\mathbb{T}^d} \bigl((m + m_0)\frac{|Du|^2}{2} + m F(m)\bigr)\,dx\,dt \le C$.

All hypotheses are stated explicitly as pointwise identities on smooth $\mathbb{Z}^d$-periodic
Euclidean representatives in `AnalysisBase.Domains`, without introducing a solution structure.
-/

open AnalysisBase.Domains MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology

namespace MFG.TimeDependentExistence

noncomputable section

/-! ### Private spatial periodicity, compactness, extrema, and cell integral helpers -/

private def unitCubeEuclidean (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)

private theorem isCompact_unitCubeEuclidean (d : ℕ) : IsCompact (unitCubeEuclidean d) :=
  (isCompact_univ_pi fun _ : Fin d => isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous

private theorem unitCubeEuclidean_nonempty (d : ℕ) : (unitCubeEuclidean d).Nonempty :=
  ⟨0, 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, rfl⟩

private theorem exists_mem_unitCubeEuclidean_of_isPeriodic {d : ℕ} {E : Type*}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsPeriodic f) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ unitCubeEuclidean d, f y = f x := by
  let k : Fin d → ℤ := fun i => ⌊x i⌋
  let shift : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (k i : ℝ))
  let y : EuclideanSpace ℝ (Fin d) := x - shift
  refine ⟨y, ⟨WithLp.ofLp y, fun i _ => ?_, rfl⟩, ?_⟩
  · change 0 ≤ x i - (⌊x i⌋ : ℝ) ∧ x i - (⌊x i⌋ : ℝ) ≤ 1
    exact ⟨sub_nonneg.mpr (Int.floor_le (x i)),
      sub_le_iff_le_add'.mpr (Int.lt_floor_add_one (x i)).le⟩
  · have hper := (hf k y).symm
    rwa [show y + WithLp.toLp 2 (fun i => (k i : ℝ)) = x from sub_add_cancel x shift] at hper

private theorem bddAbove_range_of_periodic {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_per : IsPeriodic f) : BddAbove (Set.range f) := by
  obtain ⟨M, hM⟩ := (isCompact_unitCubeEuclidean d).bddAbove_image hf_cont.continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy, hfy⟩ := exists_mem_unitCubeEuclidean_of_isPeriodic hf_per x
  exact hfy ▸ hM ⟨y, hy, rfl⟩

private theorem le_sSup_range_of_periodic {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_per : IsPeriodic f) (x : EuclideanSpace ℝ (Fin d)) :
    f x ≤ sSup (Set.range f) :=
  le_csSup (bddAbove_range_of_periodic hf_cont hf_per) ⟨x, rfl⟩

private theorem exists_pos_lower_bound_of_periodic {d : ℕ} (m0 : SmoothPeriodic d)
    (hm0_pos : ∀ x, 0 < m0 x) : ∃ κ0 : ℝ, 0 < κ0 ∧ ∀ x, κ0 ≤ m0 x := by
  obtain ⟨x₀, _, hx₀_min⟩ := (isCompact_unitCubeEuclidean d).exists_isMinOn
    (unitCubeEuclidean_nonempty d) m0.smooth.continuous.continuousOn
  refine ⟨m0 x₀, hm0_pos x₀, fun x => ?_⟩
  obtain ⟨y, hy, hmy⟩ := exists_mem_unitCubeEuclidean_of_isPeriodic m0.periodic x
  exact hmy ▸ hx₀_min hy

private theorem partialDeriv_continuous {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) : Continuous (partialDeriv i f) :=
  (hf.continuous_fderiv (by decide)).clm_apply continuous_const

private theorem partialDeriv_contDiff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) : ContDiff ℝ ∞ (partialDeriv i f) := by
  unfold partialDeriv
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem partialDeriv_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_sub (hf.differentiable (by decide) x) (hg.differentiable (by decide) x)]
  simp

private theorem hasDerivAt_coord_line {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (r : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • EuclideanSpace.single i (1 : ℝ)))
      (partialDeriv i f (x + r • EuclideanSpace.single i (1 : ℝ))) r :=
  hasDerivAt_line (hf.of_le (by simp)) x (EuclideanSpace.single i 1) r

private theorem partialDeriv_eq_zero_of_forall_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) {x₀ : EuclideanSpace ℝ (Fin d)} (hmin : ∀ y, g x₀ ≤ g y) (i : Fin d) :
    partialDeriv i g x₀ = 0 := by
  let φ : ℝ → ℝ := fun s => g (x₀ + s • EuclideanSpace.single i (1 : ℝ))
  have hφ_min : IsLocalMin φ 0 := Filter.Eventually.of_forall fun s => by
    simpa [φ] using hmin (x₀ + s • EuclideanSpace.single i (1 : ℝ))
  have hφ_deriv : HasDerivAt φ (partialDeriv i g x₀) 0 := by
    simpa [φ] using hasDerivAt_coord_line hg x₀ i 0
  exact hφ_min.hasDerivAt_eq_zero hφ_deriv

private theorem partialDeriv2_nonneg_of_forall_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) {x₀ : EuclideanSpace ℝ (Fin d)} (hmin : ∀ y, g x₀ ≤ g y) (i : Fin d) :
    0 ≤ partialDeriv i (partialDeriv i g) x₀ := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  let φ : ℝ → ℝ := fun s => g (x₀ + s • e)
  let φ' : ℝ → ℝ := fun s => partialDeriv i g (x₀ + s • e)
  let φ'' : ℝ → ℝ := fun s => partialDeriv i (partialDeriv i g) (x₀ + s • e)
  have h0 : φ' 0 = 0 := by simpa [φ', e] using partialDeriv_eq_zero_of_forall_le hg hmin i
  have h1 : ∀ s, HasDerivAt φ (φ' s) s := fun s => hasDerivAt_coord_line hg x₀ i s
  have h2 : ∀ s, HasDerivAt φ' (φ'' s) s :=
    fun s => hasDerivAt_coord_line (partialDeriv_contDiff hg i) x₀ i s
  have hc : Continuous φ'' := (partialDeriv_continuous (partialDeriv_contDiff hg i) i).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  by_contra hneg
  have hlt : φ'' 0 < 0 := by simpa [φ''] using lt_of_not_ge hneg
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds hlt))
  have hanti : StrictAntiOn φ' (Set.Ioo (-δ) δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun s _ => (h2 s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ioo] at hs
    rw [(h2 s).deriv]
    exact hall (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)
  have hφ'_neg : ∀ s ∈ Set.Ioo 0 δ, φ' s < 0 := fun s hs => by
    simpa [h0] using hanti ⟨by linarith, hδ⟩ ⟨by linarith [hs.1], hs.2⟩ hs.1
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' (by linarith : (0 : ℝ) < δ / 2)
    (fun s _ => (h1 s).continuousAt.continuousWithinAt) (fun s _ => h1 s)
  have hc_neg : φ' c < 0 := hφ'_neg c ⟨hc_mem.1, by linarith [hc_mem.2]⟩
  have hφ_ge : φ 0 ≤ φ (δ / 2) := by simpa [φ] using hmin (x₀ + (δ / 2) • e)
  have hslope : 0 ≤ (φ (δ / 2) - φ 0) / (δ / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr hφ_ge) (by linarith)
  linarith

private theorem measurableSet_euclideanCell (d : ℕ) : MeasurableSet (euclideanCell d) :=
  (MeasurableSet.univ_pi' fun _ : Fin d => measurableSet_Ioc).preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous.measurable

private theorem integral_cell_const (d : ℕ) (c : ℝ) : (∫ _x in euclideanCell d, c) = c := by
  have hprob : IsProbabilityMeasure (torusMeasure d) := by unfold torusMeasure; infer_instance
  rw [← integral_lift d (fun _ : UnitAddTorus (Fin d) => c), integral_const]
  simp [Measure.real, measure_univ]

private theorem integral_cell_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in euclideanCell d, (f x + g x)) =
      (∫ x in euclideanCell d, f x) + ∫ x in euclideanCell d, g x :=
  integral_add (f := f) (g := g) (integrableOn_euclideanCell hf) (integrableOn_euclideanCell hg)

private theorem integral_cell_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in euclideanCell d, (f x - g x)) =
      (∫ x in euclideanCell d, f x) - ∫ x in euclideanCell d, g x :=
  integral_sub (f := f) (g := g) (integrableOn_euclideanCell hf) (integrableOn_euclideanCell hg)

private theorem integral_cell_finsetSum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in euclideanCell d, ∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x in euclideanCell d, f i x :=
  integral_finsetSum s (fun i hi => integrableOn_euclideanCell (hf i hi))

private theorem integral_cell_mono {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, f x ≤ g x) :
    (∫ x in euclideanCell d, f x) ≤ ∫ x in euclideanCell d, g x :=
  integral_mono (integrableOn_euclideanCell hf) (integrableOn_euclideanCell hg) hfg

/-! ### Proposition 6.2: Value-function lower bound -/

private theorem contDiff_slice_x {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t : ℝ) : ContDiff ℝ ∞ (u t) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

private theorem contDiff_slice_t {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun s => u s x) :=
  hu.comp (contDiff_id.prodMk contDiff_const)

private theorem deriv_nonneg_of_min_Icc {ψ : ℝ → ℝ} {T t₀ : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (ht₀ : t₀ ∈ Set.Icc 0 T) (hlt : t₀ < T)
    (hmin : ∀ s ∈ Set.Icc 0 T, ψ t₀ ≤ ψ s) : 0 ≤ deriv ψ t₀ := by
  by_contra hneg
  have hlt0 : deriv ψ t₀ < 0 := lt_of_not_ge hneg
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.mp
    ((hψ.continuous_deriv (by decide)).continuousAt.eventually (gt_mem_nhds hlt0))
  let s₁ : ℝ := t₀ + min (T - t₀) (r / 2)
  have hs₁_gt : t₀ < s₁ := by
    have : 0 < min (T - t₀) (r / 2) := lt_min (sub_pos.mpr hlt) (by linarith)
    linarith
  have hs₁_mem : s₁ ∈ Set.Icc 0 T :=
    ⟨by linarith [ht₀.1], by linarith [min_le_left (T - t₀) (r / 2)]⟩
  have hdiff : ∀ s, HasDerivAt ψ (deriv ψ s) s :=
    fun s => (hψ.differentiable (by decide) s).hasDerivAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hs₁_gt
    (fun s _ => (hdiff s).continuousAt.continuousWithinAt) (fun s _ => hdiff s)
  have hc_dist : dist c t₀ < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    have : s₁ - t₀ ≤ r / 2 := by simp [s₁]
    linarith [hc_mem.2]
  have hc_neg : deriv ψ c < 0 := hall hc_dist
  have hslope : 0 ≤ (ψ s₁ - ψ t₀) / (s₁ - t₀) :=
    div_nonneg (sub_nonneg.mpr (hmin s₁ hs₁_mem)) (sub_pos.mpr hs₁_gt).le
  linarith

/-- Lower bound on the value function for the time-dependent mean-field game (`GPV`,
Proposition 6.2, p. 62).

If $F \ge 0$ on $(0, \infty)$ and $u$ solves the Hamilton–Jacobi equation in `(6.2)` on
$[0, T] \times \mathbb{T}^d$ with terminal datum $u_T$ and positive density $m > 0$, then
$u(t, x) \ge -\|u_T\|_{L^\infty(\mathbb{T}^d)} - (T - t)\|V\|_{L^\infty(\mathbb{T}^d)}$ for every
$t \in [0, T]$ and $x \in \mathbb{R}^d$. Here the $L^\infty(\mathbb{T}^d)$ norms of $u_T$ and $V$
are written as `sSup (Set.range fun y => |uT y|)` and `sSup (Set.range fun y => |V y|)`, which are
suprema of nonempty bounded-above sets by continuity and $\mathbb{Z}^d$-periodicity. Only the
Hamilton–Jacobi equation, terminal condition, and positivity $m > 0$ from `(6.2)`–`(6.3)` enter the
proof, so the Fokker–Planck equation is omitted from the hypotheses. -/
theorem valueFunction_lower_bound {d : ℕ}
    (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (V uT : SmoothPeriodic d)
    (F : ℝ → ℝ) (ε T : ℝ) (hε : 0 ≤ ε)
    (hu_smooth : ContDiff ℝ ∞ (Function.uncurry u))
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsPeriodic (u t))
    (hm_pos : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 < m t x)
    (hF_nonneg : ∀ s > 0, 0 ≤ F s)
    (hu_term : ∀ x, u T x = uT x)
    (hHJ : ∀ t ∈ Set.Icc 0 T, ∀ x,
      -deriv (fun s => u s x) t -
        ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
        (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2 + V x = F (m t x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    -sSup (Set.range fun y => |uT y|) -
      (T - t) * sSup (Set.range fun y => |V y|) ≤ u t x := by
  let MuT : ℝ := sSup (Set.range fun y => |uT y|)
  let MV : ℝ := sSup (Set.range fun y => |V y|)
  have huT_le : ∀ y, |uT y| ≤ MuT :=
    le_sSup_range_of_periodic uT.smooth.continuous.abs (fun k y => by simp [uT.periodic k y])
  have hV_le : ∀ y, V y ≤ MV := fun y =>
    (le_abs_self (V y)).trans (le_sSup_range_of_periodic V.smooth.continuous.abs
      (fun k y => by simp [V.periodic k y]) y)
  by_contra hlt_raw
  have hlt_val : u t x < -MuT - (T - t) * MV := lt_of_not_ge hlt_raw
  have ht_lt_T : t < T := by
    rcases eq_or_lt_of_le ht.2 with ht_eq | hltT
    · exfalso
      rw [ht_eq, sub_self, zero_mul, sub_zero, hu_term x] at hlt_val
      linarith [neg_abs_le (uT x), huT_le x]
    · exact hltT
  set η : ℝ := (-MuT - (T - t) * MV) - u t x
  have hη_pos : 0 < η := sub_pos.mpr hlt_val
  set δ : ℝ := η / (2 * (T - t))
  have hδ_pos : 0 < δ := div_pos hη_pos (by linarith)
  let w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => u p.1 p.2 + MuT + (T - p.1) * MV + δ * (T - p.1)
  have hw_cont : Continuous w :=
    hu_smooth.continuous.add continuous_const
      |>.add ((continuous_const.sub continuous_fst).mul continuous_const)
      |>.add (continuous_const.mul (continuous_const.sub continuous_fst))
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ unitCubeEuclidean d
  obtain ⟨y₀, hy₀⟩ := unitCubeEuclidean_nonempty d
  obtain ⟨⟨t₀, x₀⟩, hmem₀, hmin_K⟩ :=
    (isCompact_Icc.prod (isCompact_unitCubeEuclidean d)).exists_isMinOn
      ⟨(t, y₀), ht, hy₀⟩ hw_cont.continuousOn
  have hw_min : ∀ s ∈ Set.Icc 0 T, ∀ y, w (t₀, x₀) ≤ w (s, y) := by
    intro s hs y
    obtain ⟨y', hy', huy'⟩ := exists_mem_unitCubeEuclidean_of_isPeriodic (hu_per s hs) y
    have hwy : w (s, y') = w (s, y) := by simp [w, huy']
    exact hwy ▸ hmin_K ⟨hs, hy'⟩
  have hw_tx : w (t, x) = -η / 2 := by
    have hTt : T - t ≠ 0 := sub_ne_zero.mpr ht_lt_T.ne'
    have hδT : δ * (T - t) = η / 2 := by dsimp [δ]; field_simp [hTt]
    dsimp [w, η]; linarith
  have hw_neg : w (t₀, x₀) < 0 := by linarith [hw_min t ht x]
  have ht₀_mem : t₀ ∈ Set.Icc 0 T := hmem₀.1
  have ht₀_lt_T : t₀ < T := by
    rcases eq_or_lt_of_le ht₀_mem.2 with ht₀_eq | hlt₀
    · exfalso
      have hT0 : 0 ≤ w (T, x₀) := by
        dsimp [w]
        rw [hu_term x₀]
        linarith [neg_abs_le (uT x₀), huT_le x₀]
      rw [ht₀_eq] at hw_neg
      linarith
    · exact hlt₀
  have hu_min_x : ∀ y, u t₀ x₀ ≤ u t₀ y := fun y => by
    have := hw_min t₀ ht₀_mem y; dsimp [w] at this; linarith
  have hut₀_smooth : ContDiff ℝ ∞ (u t₀) := contDiff_slice_x hu_smooth t₀
  have hgrad_zero : ∀ i : Fin d, partialDeriv i (u t₀) x₀ = 0 :=
    partialDeriv_eq_zero_of_forall_le hut₀_smooth hu_min_x
  have hlap_nonneg : 0 ≤ ∑ i : Fin d, partialDeriv i (partialDeriv i (u t₀)) x₀ :=
    Finset.sum_nonneg fun i _ => partialDeriv2_nonneg_of_forall_le hut₀_smooth hu_min_x i
  let ψ : ℝ → ℝ := fun s => w (s, x₀)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    (contDiff_slice_t hu_smooth x₀).add contDiff_const
      |>.add ((contDiff_const.sub contDiff_id).mul contDiff_const)
      |>.add (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hψ_deriv_nonneg : 0 ≤ deriv ψ t₀ :=
    deriv_nonneg_of_min_Icc hψ_smooth ht₀_mem ht₀_lt_T (fun s hs => hw_min s hs x₀)
  have hψ_hasDeriv : HasDerivAt ψ (deriv (fun s => u s x₀) t₀ - MV - δ) t₀ := by
    have hu_d : HasDerivAt (fun s => u s x₀) (deriv (fun s => u s x₀) t₀) t₀ :=
      ((contDiff_slice_t hu_smooth x₀).differentiable (by decide) t₀).hasDerivAt
    have h1 : HasDerivAt (fun s => u s x₀ + MuT) (deriv (fun s => u s x₀) t₀) t₀ :=
      hu_d.add_const MuT
    have h2 : HasDerivAt (fun s => (T - s) * MV) (-MV) t₀ := by
      simpa using ((hasDerivAt_id t₀).const_sub T).mul_const MV
    have h3 : HasDerivAt (fun s => δ * (T - s)) (-δ) t₀ := by
      simpa using ((hasDerivAt_id t₀).const_sub T).const_mul δ
    have hsum := (h1.add h2).add h3
    have hf : (((fun s => u s x₀ + MuT) + fun s => (T - s) * MV) +
        fun s => δ * (T - s)) = ψ := by
      ext s; dsimp [ψ, w]
    have hd' : (deriv (fun s => u s x₀) t₀ + -MV) + -δ =
        deriv (fun s => u s x₀) t₀ - MV - δ := by ring
    rwa [hf, hd'] at hsum
  rw [hψ_hasDeriv.deriv] at hψ_deriv_nonneg
  have hF0 : 0 ≤ F (m t₀ x₀) := hF_nonneg (m t₀ x₀) (hm_pos t₀ ht₀_mem x₀)
  have hHJ₀ := hHJ t₀ ht₀_mem x₀
  have hgrad_sq : (∑ i : Fin d, (partialDeriv i (u t₀) x₀) ^ 2) / 2 = 0 := by simp [hgrad_zero]
  have hε_lap : 0 ≤ ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (u t₀)) x₀ :=
    mul_nonneg hε hlap_nonneg
  have hVx₀ : V x₀ ≤ MV := hV_le x₀
  linarith

/-! ### Private 1D periodic test densities and weighted coupling inequality from `(6.4)` -/

private def cosPlateau (α β r : ℝ) : ℝ :=
  Real.smoothTransition
    ((Real.cos (2 * Real.pi * α) - Real.cos (2 * Real.pi * r)) /
      (Real.cos (2 * Real.pi * α) - Real.cos (2 * Real.pi * β)))

private theorem cosPlateau_contDiff (α β : ℝ) : ContDiff ℝ ∞ (cosPlateau α β) := by
  unfold cosPlateau
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _)

private theorem cosPlateau_periodic (α β : ℝ) : Function.Periodic (cosPlateau α β) 1 := by
  intro r
  unfold cosPlateau
  rw [show 2 * Real.pi * (r + 1) = 2 * Real.pi * r + 2 * Real.pi by ring, Real.cos_add_two_pi]

private theorem cosPlateau_nonneg (α β r : ℝ) : 0 ≤ cosPlateau α β r :=
  Real.smoothTransition.nonneg _

private theorem cosPlateau_le_one (α β r : ℝ) : cosPlateau α β r ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem cos_sub_pos_of_lt {α β : ℝ} (h0α : 0 ≤ α) (hαβ : α < β) (hβ : β < 1 / 2) :
    0 < Real.cos (2 * Real.pi * α) - Real.cos (2 * Real.pi * β) := by
  have hpi := Real.pi_pos
  have hlt : Real.cos (2 * Real.pi * β) < Real.cos (2 * Real.pi * α) :=
    Real.strictAntiOn_cos ⟨by positivity, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  linarith

private theorem cos_two_pi_symm (r : ℝ) :
    Real.cos (2 * Real.pi * r) = Real.cos (2 * Real.pi * (1 - r)) := by
  rw [show 2 * Real.pi * (1 - r) = 2 * Real.pi - 2 * Real.pi * r by ring, Real.cos_two_pi_sub]

private theorem cosPlateau_eq_zero_left {α β r : ℝ} (h0α : 0 ≤ α) (hαβ : α < β) (hβ : β < 1 / 2)
    (hr0 : 0 ≤ r) (hrα : r ≤ α) : cosPlateau α β r = 0 := by
  have hden := cos_sub_pos_of_lt h0α hαβ hβ
  have hpi := Real.pi_pos
  have hcos : Real.cos (2 * Real.pi * α) ≤ Real.cos (2 * Real.pi * r) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩
      (by nlinarith)
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)

private theorem cosPlateau_eq_zero_right {α β r : ℝ} (h0α : 0 ≤ α) (hαβ : α < β) (hβ : β < 1 / 2)
    (hrα : 1 - α ≤ r) (hr1 : r ≤ 1) : cosPlateau α β r = 0 := by
  have heq : cosPlateau α β r = cosPlateau α β (1 - r) := by
    unfold cosPlateau; rw [← cos_two_pi_symm r]
  exact heq.trans (cosPlateau_eq_zero_left h0α hαβ hβ (by linarith) (by linarith))

private theorem cosPlateau_eq_one_mid {α β r : ℝ} (h0α : 0 ≤ α) (hαβ : α < β) (hβ : β < 1 / 2)
    (hr1 : β ≤ r) (hr2 : r ≤ 1 - β) : cosPlateau α β r = 1 := by
  have hden := cos_sub_pos_of_lt h0α hαβ hβ
  have hpi := Real.pi_pos
  have hcos : Real.cos (2 * Real.pi * r) ≤ Real.cos (2 * Real.pi * β) := by
    rcases le_total r (1 / 2) with hhalf | hhalf
    · exact Real.strictAntiOn_cos.antitoneOn ⟨by nlinarith, by nlinarith⟩
        ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    · rw [cos_two_pi_symm r]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by nlinarith, by nlinarith⟩
        ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  exact Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))

private theorem split_unit_interval_five {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    {α β : ℝ} (h0α : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 2) :
    (∫ r in (0 : ℝ)..1, g r) =
      (∫ r in (0 : ℝ)..α, g r) + (∫ r in α..β, g r) + (∫ r in β..(1 - β), g r) +
        (∫ r in (1 - β)..(1 - α), g r) + ∫ r in (1 - α)..1, g r := by
  have hint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable g volume a b := fun a b ha hab hb =>
    (hg.mono fun x hx => by
      rw [Set.uIcc_of_le hab] at hx
      exact ⟨le_trans ha hx.1, le_trans hx.2 hb⟩).intervalIntegrable
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 α le_rfl h0α (by linarith)) (hint α β h0α hαβ (by linarith))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 β le_rfl (le_trans h0α hαβ) (by linarith))
    (hint β (1 - β) (le_trans h0α hαβ) (by linarith) (by linarith))
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (1 - β) le_rfl (by linarith) (by linarith))
    (hint (1 - β) (1 - α) (by linarith) (by linarith) (by linarith))
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (1 - α) le_rfl (by linarith) (by linarith))
    (hint (1 - α) 1 (by linarith) (by linarith) le_rfl)
  linarith

private theorem cosPlateau_integral_bounds {α β : ℝ} (h0α : 0 ≤ α) (hαβ : α < β)
    (hβ : β < 1 / 2) :
    1 - 2 * β ≤ (∫ r in (0 : ℝ)..1, cosPlateau α β r) ∧
      (∫ r in (0 : ℝ)..1, cosPlateau α β r) ≤ 1 - 2 * α := by
  have hcont : Continuous (cosPlateau α β) := (cosPlateau_contDiff α β).continuous
  rw [split_unit_interval_five hcont.continuousOn h0α hαβ.le hβ.le]
  have hz1 : (∫ r in (0 : ℝ)..α, cosPlateau α β r) = 0 := by
    have h : Set.EqOn (cosPlateau α β) (fun _ => (0 : ℝ)) (Set.uIcc 0 α) := fun r hr => by
      rw [Set.uIcc_of_le h0α] at hr; exact cosPlateau_eq_zero_left h0α hαβ hβ hr.1 hr.2
    rw [intervalIntegral.integral_congr h]; simp
  have hz2 : (∫ r in (1 - α)..1, cosPlateau α β r) = 0 := by
    have h : Set.EqOn (cosPlateau α β) (fun _ => (0 : ℝ)) (Set.uIcc (1 - α) 1) := fun r hr => by
      rw [Set.uIcc_of_le (by linarith)] at hr; exact cosPlateau_eq_zero_right h0α hαβ hβ hr.1 hr.2
    rw [intervalIntegral.integral_congr h]; simp
  have hm : (∫ r in β..(1 - β), cosPlateau α β r) = 1 - 2 * β := by
    have h : Set.EqOn (cosPlateau α β) (fun _ => (1 : ℝ)) (Set.uIcc β (1 - β)) := fun r hr => by
      rw [Set.uIcc_of_le (by linarith)] at hr; exact cosPlateau_eq_one_mid h0α hαβ hβ hr.1 hr.2
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_eq_mul]; ring
  have ht1_lo : 0 ≤ ∫ r in α..β, cosPlateau α β r :=
    intervalIntegral.integral_nonneg hαβ.le fun r _ => cosPlateau_nonneg α β r
  have ht2_lo : 0 ≤ ∫ r in (1 - β)..(1 - α), cosPlateau α β r :=
    intervalIntegral.integral_nonneg (by linarith) fun r _ => cosPlateau_nonneg α β r
  have ht1_hi : (∫ r in α..β, cosPlateau α β r) ≤ β - α := by
    calc (∫ r in α..β, cosPlateau α β r)
        ≤ ∫ _r in α..β, (1 : ℝ) := intervalIntegral.integral_mono_on hαβ.le
          (hcont.intervalIntegrable _ _) intervalIntegrable_const fun r _ => cosPlateau_le_one α β r
      _ = β - α := by simp
  have ht2_hi : (∫ r in (1 - β)..(1 - α), cosPlateau α β r) ≤ β - α := by
    calc (∫ r in (1 - β)..(1 - α), cosPlateau α β r)
        ≤ ∫ _r in (1 - β)..(1 - α), (1 : ℝ) := intervalIntegral.integral_mono_on (by linarith)
          (hcont.intervalIntegrable _ _) intervalIntegrable_const fun r _ => cosPlateau_le_one α β r
      _ = β - α := by simp
  exact ⟨by linarith, by linarith⟩

private def liftCoord {d : ℕ} (i₀ : Fin d) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hper : Function.Periodic ψ 1) : SmoothPeriodic d where
  toFun x := ψ (x i₀)
  smooth := contDiff_pi_transfer (hψ.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) i₀))
  periodic k x := by
    change ψ (x i₀ + (k i₀ : ℝ)) = ψ (x i₀)
    simpa using hper.int_mul (k i₀) (x i₀)

private theorem integral_cell_coord {d : ℕ} (i₀ : Fin d) (g : ℝ → ℝ)
    (hg : Continuous g) (hg01 : g 0 = g 1) :
    (∫ x in euclideanCell d, g (x i₀)) = ∫ r in (0 : ℝ)..1, g r := by
  let f : UnitAddCircle → ℝ := AddCircle.liftIoc 1 0 g
  have hf_cont : Continuous f := AddCircle.liftIoc_zero_continuous hg01 hg.continuousOn
  have hcongr : (∫ x in euclideanCell d, g (x i₀)) =
      ∫ x in euclideanCell d, f (torusQuotient d x i₀) := by
    refine setIntegral_congr_fun (measurableSet_euclideanCell d) fun x hx => ?_
    have hxi : x i₀ ∈ Set.Ioc (0 : ℝ) (0 + 1) := by simpa using hx i₀
    exact (AddCircle.liftIoc_coe_apply hxi).symm
  rw [hcongr, ← integral_lift d (fun z : UnitAddTorus (Fin d) => f (z i₀))]
  have hmp : MeasurePreserving (Function.eval i₀) (torusMeasure d) AddCircle.haarAddCircle :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin d => AddCircle.haarAddCircle) i₀
  have heval : (∫ z : UnitAddTorus (Fin d), f (z i₀) ∂torusMeasure d) =
      ∫ u : UnitAddCircle, f u ∂AddCircle.haarAddCircle := by
    rw [← hmp.map_eq]
    exact (integral_map (measurable_pi_apply i₀).aemeasurable hf_cont.aestronglyMeasurable).symm
  rw [heval, AddCircle.integral_haarAddCircle, inv_one, one_smul]
  simpa [f] using (AddCircle.integral_liftIoc_eq_intervalIntegral (T := (1 : ℝ)) (t := 0) (f := g))

private theorem cond_1d_of_cond_torus {d : ℕ} (i₀ : Fin d) {F : ℝ → ℝ} {CF : ℝ}
    (hF_cond : ∀ ρ : SmoothPeriodic d, (∀ x, 0 < ρ x) →
      (∫ x in euclideanCell d, ρ x) = 1 →
      (∫ x in euclideanCell d, F (ρ x)) ≤
        CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hper : Function.Periodic ψ 1)
    (hpos : ∀ r, 0 < ψ r) (hmass : (∫ r in (0 : ℝ)..1, ψ r) = 1)
    (hF_cont : ContinuousOn F (Set.Ioi 0)) :
    (∫ r in (0 : ℝ)..1, (F (ψ r) - (1 / 2 : ℝ) * ψ r * F (ψ r))) ≤ CF := by
  let ρ : SmoothPeriodic d := liftCoord i₀ ψ hψ hper
  have hψ01 : ψ 0 = ψ 1 := by simpa using (hper 0).symm
  have hρ_pos : ∀ x, 0 < ρ x := fun x => hpos (x i₀)
  have hρ_mass : (∫ x in euclideanCell d, ρ x) = 1 :=
    (integral_cell_coord i₀ ψ hψ.continuous hψ01).trans hmass
  have hbound := hF_cond ρ hρ_pos hρ_mass
  have hFψ_cont : Continuous (fun r => F (ψ r)) :=
    hF_cont.comp_continuous hψ.continuous fun r => hpos r
  have h1 : (∫ x in euclideanCell d, F (ρ x)) = ∫ r in (0 : ℝ)..1, F (ψ r) :=
    integral_cell_coord i₀ (fun r => F (ψ r)) hFψ_cont (by simp [hψ01])
  have h2 : (∫ x in euclideanCell d, ρ x * F (ρ x)) = ∫ r in (0 : ℝ)..1, ψ r * F (ψ r) :=
    integral_cell_coord i₀ (fun r => ψ r * F (ψ r)) (hψ.continuous.mul hFψ_cont) (by simp [hψ01])
  rw [h1, h2] at hbound
  have hsub : (∫ r in (0 : ℝ)..1, (F (ψ r) - (1 / 2 : ℝ) * ψ r * F (ψ r))) =
      (∫ r in (0 : ℝ)..1, F (ψ r)) - (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1, ψ r * F (ψ r) := by
    have hi1 : IntervalIntegrable (fun r => F (ψ r)) volume 0 1 := hFψ_cont.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun r => (1 / 2 : ℝ) * (ψ r * F (ψ r))) volume 0 1 :=
      (continuous_const.mul (hψ.continuous.mul hFψ_cont)).intervalIntegrable 0 1
    have hmul_assoc : (fun r => F (ψ r) - (1 / 2 : ℝ) * ψ r * F (ψ r)) =
        fun r => F (ψ r) - (1 / 2 : ℝ) * (ψ r * F (ψ r)) := by ext r; ring
    rw [hmul_assoc, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  linarith

private theorem interval_integral_abs_le {g : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (hB : ∀ r ∈ Set.Icc a b, |g r| ≤ B) :
    |(∫ r in a..b, g r)| ≤ B * (b - a) := by
  have hint : IntervalIntegrable g volume a b :=
    (hg.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have h1 : (∫ r in a..b, g r) ≤ ∫ _r in a..b, B :=
    intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun r hr =>
      (le_abs_self (g r)).trans (hB r hr)
  have h2 : (∫ _r in a..b, (-B)) ≤ ∫ r in a..b, g r :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun r hr => by
      linarith [neg_abs_le (g r), hB r hr]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Five-piece lower bound on `∫_0^1 H(base + coeff * cosPlateau α β r) dr`. -/
private theorem cosPlateau_lower_bound_H {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Ioi 0))
    {α β base coeff Bs : ℝ} (h0α : 0 ≤ α) (hαβ : α < β) (hβ : β < 1 / 2)
    (hbase : 0 < base) (hcoeff : 0 ≤ coeff)
    (hBs : ∀ u ∈ Set.Icc base (base + coeff), |H u| ≤ Bs) :
    2 * α * H base + (1 - 2 * β) * H (base + coeff) - 2 * (Bs * (β - α)) ≤
      ∫ r in (0 : ℝ)..1, H (base + coeff * cosPlateau α β r) := by
  let ψ : ℝ → ℝ := fun r => base + coeff * cosPlateau α β r
  have hψ_cont : Continuous ψ :=
    continuous_const.add (continuous_const.mul (cosPlateau_contDiff α β).continuous)
  have hψ_mem : ∀ r, ψ r ∈ Set.Icc base (base + coeff) := fun r =>
    ⟨by dsimp [ψ]; linarith [mul_nonneg hcoeff (cosPlateau_nonneg α β r)],
      by dsimp [ψ]; linarith [mul_le_of_le_one_right hcoeff (cosPlateau_le_one α β r)]⟩
  have hHψ_cont : Continuous (fun r => H (ψ r)) :=
    hH_cont.comp_continuous hψ_cont fun r => lt_of_lt_of_le hbase (hψ_mem r).1
  have hsplit := split_unit_interval_five hHψ_cont.continuousOn h0α hαβ.le hβ.le
  have hz1 : (∫ r in (0 : ℝ)..α, H (ψ r)) = α * H base := by
    have h : Set.EqOn (fun r => H (ψ r)) (fun _ => H base) (Set.uIcc 0 α) := fun r hr => by
      rw [Set.uIcc_of_le h0α] at hr
      simp [ψ, cosPlateau_eq_zero_left h0α hαβ hβ hr.1 hr.2]
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hz2 : (∫ r in (1 - α)..1, H (ψ r)) = α * H base := by
    have h : Set.EqOn (fun r => H (ψ r)) (fun _ => H base) (Set.uIcc (1 - α) 1) := fun r hr => by
      rw [Set.uIcc_of_le (by linarith)] at hr
      simp [ψ, cosPlateau_eq_zero_right h0α hαβ hβ hr.1 hr.2]
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hm : (∫ r in β..(1 - β), H (ψ r)) = (1 - 2 * β) * H (base + coeff) := by
    have h : Set.EqOn (fun r => H (ψ r)) (fun _ => H (base + coeff)) (Set.uIcc β (1 - β)) :=
      fun r hr => by
        rw [Set.uIcc_of_le (by linarith)] at hr
        simp [ψ, cosPlateau_eq_one_mid h0α hαβ hβ hr.1 hr.2]
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_eq_mul]; ring
  have ht1 : -(Bs * (β - α)) ≤ ∫ r in α..β, H (ψ r) :=
    (abs_le.mp (interval_integral_abs_le hαβ.le hHψ_cont.continuousOn
      fun r _ => hBs (ψ r) (hψ_mem r))).1
  have ht2 : -(Bs * ((1 - α) - (1 - β))) ≤ ∫ r in (1 - β)..(1 - α), H (ψ r) :=
    (abs_le.mp (interval_integral_abs_le (by linarith) hHψ_cont.continuousOn
      fun r _ => hBs (ψ r) (hψ_mem r))).1
  change _ ≤ ∫ r in (0 : ℝ)..1, H (ψ r)
  rw [hsplit, hz1, hz2, hm]
  linarith

private theorem exists_upper_bound_small {d : ℕ} (i₀ : Fin d) {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ioi 0)) {CF : ℝ}
    (hF_cond : ∀ ρ : SmoothPeriodic d, (∀ x, 0 < ρ x) →
      (∫ x in euclideanCell d, ρ x) = 1 →
      (∫ x in euclideanCell d, F (ρ x)) ≤
        CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x)) :
    ∃ Kpos : ℝ, 0 ≤ Kpos ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1, F s ≤ Kpos := by
  let H : ℝ → ℝ := fun u => F u - (1 / 2 : ℝ) * u * F u
  have hH_cont : ContinuousOn H (Set.Ioi 0) :=
    hF_cont.sub ((continuousOn_const.mul continuousOn_id).mul hF_cont)
  obtain ⟨Mmid, hMmid⟩ := isCompact_Icc.bddAbove_image
    (continuous_abs.comp_continuousOn (hH_cont.mono fun u (hu : u ∈ Set.Icc (1 : ℝ) 4) =>
      show (0 : ℝ) < u by linarith [hu.1]))
  let Mmid' : ℝ := max Mmid 0
  have hMmid_nn : 0 ≤ Mmid' := le_max_right _ _
  refine ⟨max (4 * (CF + Mmid' + 1)) 0, le_max_right _ _, fun s hs => ?_⟩
  by_cases hFs : F s ≤ 0
  · exact hFs.trans (le_max_right _ _)
  have hFs_pos : 0 < F s := lt_of_not_ge hFs
  obtain ⟨Bs, hBs⟩ := isCompact_Icc.bddAbove_image
    (continuous_abs.comp_continuousOn (hH_cont.mono fun u (hu : u ∈ Set.Icc s 4) =>
      show (0 : ℝ) < u by linarith [hs.1, hu.1]))
  let Bs' : ℝ := max Bs 0
  have hBs'_nn : 0 ≤ Bs' := le_max_right _ _
  let η : ℝ := min (1 / 16 : ℝ) (1 / (2 * (Bs' + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos one_pos (by positivity))
  have hη_le : η ≤ 1 / 16 := min_le_left _ _
  have hI := cosPlateau_integral_bounds (α := 1 / 4) (β := 1 / 4 + η)
    (by norm_num) (by linarith) (by linarith)
  set I : ℝ := ∫ r in (0 : ℝ)..1, cosPlateau (1 / 4) (1 / 4 + η) r
  have hI_lo : 1 / 4 < I := by linarith [hI.1]
  have hI_hi : I ≤ 1 / 2 := by linarith [hI.2]
  let coeff : ℝ := (1 - s) / I
  have hcoeff_nn : 0 ≤ coeff := div_nonneg (by linarith [hs.2]) (by linarith)
  have hq_mem : s + coeff ∈ Set.Icc (1 : ℝ) 4 := by
    refine ⟨?_, ?_⟩
    · have : (1 - s) / (1 / 2 : ℝ) ≤ coeff :=
        div_le_div_of_nonneg_left (by linarith [hs.2]) (by linarith) hI_hi
      linarith [hs.2]
    · have : coeff ≤ (1 - s) / (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (by linarith [hs.2]) (by norm_num) hI_lo.le
      linarith [hs.1]
  let ψ : ℝ → ℝ := fun r => s + coeff * cosPlateau (1 / 4) (1 / 4 + η) r
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    contDiff_const.add (contDiff_const.mul (cosPlateau_contDiff _ _))
  have hψ_per : Function.Periodic ψ 1 := fun r => by simp [ψ, cosPlateau_periodic _ _ r]
  have hψ_pos : ∀ r, 0 < ψ r := fun r =>
    lt_of_lt_of_le hs.1
      (by dsimp [ψ]; linarith [mul_nonneg hcoeff_nn (cosPlateau_nonneg (1 / 4) (1 / 4 + η) r)])
  have hψ_mass : (∫ r in (0 : ℝ)..1, ψ r) = 1 := by
    have hi : IntervalIntegrable (cosPlateau (1 / 4) (1 / 4 + η)) volume 0 1 :=
      (cosPlateau_contDiff (1 / 4) (1 / 4 + η)).continuous.intervalIntegrable 0 1
    rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hIne : I ≠ 0 := by linarith
    change (1 - 0) * s + coeff * I = 1
    dsimp [coeff]; field_simp [hIne]; ring
  have hcond : (∫ r in (0 : ℝ)..1, H (ψ r)) ≤ CF :=
    cond_1d_of_cond_torus i₀ hF_cond hψ_smooth hψ_per hψ_pos hψ_mass hF_cont
  have hlow := cosPlateau_lower_bound_H hH_cont (α := 1 / 4) (β := 1 / 4 + η)
    (base := s) (coeff := coeff) (Bs := Bs') (by norm_num) (by linarith) (by linarith) hs.1
    hcoeff_nn fun u hu =>
      le_trans (hBs ⟨u, ⟨hu.1, le_trans hu.2 hq_mem.2⟩, rfl⟩) (le_max_left _ _)
  have hHq : -((1 - 2 * (1 / 4 + η)) * Mmid') ≤ (1 - 2 * (1 / 4 + η)) * H (s + coeff) := by
    have h1 : |H (s + coeff)| ≤ Mmid' :=
      le_trans (hMmid ⟨s + coeff, hq_mem, rfl⟩) (le_max_left Mmid 0)
    have h2 := mul_le_mul_of_nonneg_left
      (show -Mmid' ≤ H (s + coeff) by linarith [neg_abs_le (H (s + coeff))])
      (show (0 : ℝ) ≤ 1 - 2 * (1 / 4 + η) by linarith)
    rwa [mul_neg] at h2
  have hmid_le : (1 - 2 * (1 / 4 + η)) * Mmid' ≤ Mmid' :=
    mul_le_of_le_one_left hMmid_nn (by linarith)
  have htrans : 2 * (Bs' * ((1 / 4 + η) - 1 / 4)) ≤ 1 := by
    have h1 : η * (2 * (Bs' + 1)) ≤ 1 :=
      (le_div_iff₀ (show (0 : ℝ) < 2 * (Bs' + 1) by positivity)).mp (min_le_right _ _)
    have h2 : 2 * (Bs' * ((1 / 4 + η) - 1 / 4)) + 2 * η = η * (2 * (Bs' + 1)) := by ring
    linarith
  have hHs : (1 / 2 : ℝ) * F s ≤ H s := by
    have : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * s := by linarith [hs.2]
    calc (1 / 2 : ℝ) * F s ≤ (1 - (1 / 2 : ℝ) * s) * F s :=
          mul_le_mul_of_nonneg_right this hFs_pos.le
      _ = H s := by dsimp [H]; ring
  have hFs_le : F s ≤ 4 * (CF + Mmid' + 1) := by
    change _ ≤ ∫ r in (0 : ℝ)..1, H (ψ r) at hlow
    linarith
  exact hFs_le.trans (le_max_left _ _)

private theorem exists_lower_bound_large {d : ℕ} (i₀ : Fin d) {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ioi 0)) {CF : ℝ}
    (hF_cond : ∀ ρ : SmoothPeriodic d, (∀ x, 0 < ρ x) →
      (∫ x in euclideanCell d, ρ x) = 1 →
      (∫ x in euclideanCell d, F (ρ x)) ≤
        CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x)) :
    ∃ Kneg : ℝ, 0 ≤ Kneg ∧ ∀ s : ℝ, 8 ≤ s → -Kneg ≤ F s := by
  let H : ℝ → ℝ := fun u => F u - (1 / 2 : ℝ) * u * F u
  have hH_cont : ContinuousOn H (Set.Ioi 0) :=
    hF_cont.sub ((continuousOn_const.mul continuousOn_id).mul hF_cont)
  obtain ⟨Mlow, hMlow⟩ := isCompact_Icc.bddAbove_image
    (continuous_abs.comp_continuousOn (hH_cont.mono fun u (hu : u ∈ Set.Icc (1 / 4 : ℝ) 1) =>
      show (0 : ℝ) < u by linarith [hu.1]))
  let Mlow' : ℝ := max Mlow 0
  have hMlow_nn : 0 ≤ Mlow' := le_max_right _ _
  refine ⟨max ((16 / 3 : ℝ) * (CF + Mlow' + 1)) 0, le_max_right _ _, fun s hs => ?_⟩
  by_cases hFs : 0 ≤ F s
  · linarith [le_max_right ((16 / 3 : ℝ) * (CF + Mlow' + 1)) 0]
  have hFs_neg : F s < 0 := lt_of_not_ge hFs
  have hs_pos : 0 < s := by linarith
  obtain ⟨Bs, hBs⟩ := isCompact_Icc.bddAbove_image
    (continuous_abs.comp_continuousOn (hH_cont.mono fun u (hu : u ∈ Set.Icc (1 / 4 : ℝ) s) =>
      show (0 : ℝ) < u by linarith [hu.1]))
  let Bs' : ℝ := max Bs 0
  have hBs'_nn : 0 ≤ Bs' := le_max_right _ _
  let η : ℝ := min (1 / (32 * s)) (1 / (2 * (Bs' + 1)))
  have hη_pos : 0 < η := lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity))
  have hη_s : η ≤ 1 / (32 * s) := min_le_left _ _
  let β : ℝ := 1 / 2 - 1 / (4 * s)
  let α : ℝ := β - η
  have h1_4s : 1 / (4 * s) ≤ 1 / 32 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have h1_32s : 1 / (32 * s) ≤ 1 / 256 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have h0α : 0 ≤ α := by dsimp [α, β]; linarith
  have hαβ : α < β := by dsimp [α]; linarith
  have hβ : β < 1 / 2 := by
    have : 0 < 1 / (4 * s) := div_pos one_pos (by positivity)
    dsimp [β]; linarith
  have hI := cosPlateau_integral_bounds h0α hαβ hβ
  set I : ℝ := ∫ r in (0 : ℝ)..1, cosPlateau α β r
  have hplat : 1 - 2 * β = 1 / (2 * s) := by dsimp [β]; ring
  have hI_lo : 1 / (2 * s) ≤ I := by linarith [hI.1, hplat]
  have hI_hi : I ≤ 1 / (2 * s) + 2 * η := by
    have : 1 - 2 * α = (1 - 2 * β) + 2 * η := by dsimp [α]; ring
    linarith [hI.2]
  have hsI_lo : 1 / 2 ≤ s * I := by
    have h1 := mul_le_mul_of_nonneg_left hI_lo hs_pos.le
    have h2 : s * (1 / (2 * s)) = 1 / 2 := by field_simp [hs_pos.ne']
    linarith
  have hsI_hi : s * I ≤ 9 / 16 := by
    have hηs_mul : s * η ≤ 1 / 32 := by
      have h1 := mul_le_mul_of_nonneg_left hη_s hs_pos.le
      have h2 : s * (1 / (32 * s)) = 1 / 32 := by field_simp [hs_pos.ne']
      linarith
    have h1 := mul_le_mul_of_nonneg_left hI_hi hs_pos.le
    have h2 : s * (1 / (2 * s) + 2 * η) = 1 / 2 + 2 * (s * η) := by
      rw [mul_add]
      have : s * (1 / (2 * s)) = 1 / 2 := by field_simp [hs_pos.ne']
      linarith
    linarith
  have hI_lt : I < 1 / 8 := by
    have : 1 / (2 * s) ≤ 1 / 16 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  let b : ℝ := (1 - s * I) / (1 - I)
  have hb_mem : b ∈ Set.Icc (1 / 4 : ℝ) 1 := by
    have hden : 0 < 1 - I := by linarith
    have hI_nn : 0 ≤ I := le_trans (div_nonneg zero_le_one (by positivity)) hI_lo
    exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_one hden).mpr (by linarith)⟩
  have hsb_nn : 0 ≤ s - b := by linarith [hb_mem.2, hs]
  let ψ : ℝ → ℝ := fun r => b + (s - b) * cosPlateau α β r
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    contDiff_const.add (contDiff_const.mul (cosPlateau_contDiff α β))
  have hψ_per : Function.Periodic ψ 1 := fun r => by simp [ψ, cosPlateau_periodic α β r]
  have hψ_pos : ∀ r, 0 < ψ r := fun r =>
    lt_of_lt_of_le (by linarith [hb_mem.1] : (0 : ℝ) < b)
      (by dsimp [ψ]; linarith [mul_nonneg hsb_nn (cosPlateau_nonneg α β r)])
  have hψ_mass : (∫ r in (0 : ℝ)..1, ψ r) = 1 := by
    have hi : IntervalIntegrable (cosPlateau α β) volume 0 1 :=
      (cosPlateau_contDiff α β).continuous.intervalIntegrable 0 1
    rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have h1I : 1 - I ≠ 0 := by linarith
    dsimp [b]; field_simp [h1I]; ring
  have hcond : (∫ r in (0 : ℝ)..1, H (ψ r)) ≤ CF :=
    cond_1d_of_cond_torus i₀ hF_cond hψ_smooth hψ_per hψ_pos hψ_mass hF_cont
  have hlow := cosPlateau_lower_bound_H hH_cont h0α hαβ hβ (by linarith [hb_mem.1]) hsb_nn
    (Bs := Bs') fun u hu => le_trans
      (hBs ⟨u, ⟨le_trans hb_mem.1 hu.1, by linarith [hu.2]⟩, rfl⟩) (le_max_left _ _)
  have hbase_eq : b + (s - b) = s := by ring
  rw [hbase_eq] at hlow
  have hHb : -(2 * α * Mlow') ≤ 2 * α * H b := by
    have h1 : |H b| ≤ Mlow' := le_trans (hMlow ⟨b, hb_mem, rfl⟩) (le_max_left Mlow 0)
    have h2 := mul_le_mul_of_nonneg_left (show -Mlow' ≤ H b by linarith [neg_abs_le (H b)])
      (show (0 : ℝ) ≤ 2 * α by linarith)
    rwa [mul_neg] at h2
  have hbase_le : 2 * α * Mlow' ≤ Mlow' :=
    mul_le_of_le_one_left hMlow_nn (by linarith)
  have htrans : 2 * (Bs' * (β - α)) ≤ 1 := by
    have hdiff : β - α = η := by dsimp [α]; ring
    rw [hdiff]
    have h1 : η * (2 * (Bs' + 1)) ≤ 1 :=
      (le_div_iff₀ (show (0 : ℝ) < 2 * (Bs' + 1) by positivity)).mp (min_le_right _ _)
    have h2 : 2 * (Bs' * η) + 2 * η = η * (2 * (Bs' + 1)) := by ring
    linarith
  have hplat_ge : (3 / 16 : ℝ) * (-F s) ≤ (1 - 2 * β) * H s := by
    rw [hplat]
    have heq : (1 / (2 * s)) * H s = (1 / 4 - 1 / (2 * s)) * (-F s) := by
      dsimp [H]; field_simp [hs_pos.ne']; ring
    have hcoeff : 3 / 16 ≤ 1 / 4 - 1 / (2 * s) := by
      have : 1 / (2 * s) ≤ 1 / 16 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcoeff (neg_nonneg.mpr hFs_neg.le)
  have hle1 : -F s ≤ (16 / 3 : ℝ) * (CF + Mlow' + 1) := by
    change _ ≤ ∫ r in (0 : ℝ)..1, H (ψ r) at hlow
    linarith
  have hle2 : -F s ≤ max ((16 / 3 : ℝ) * (CF + Mlow' + 1)) 0 := hle1.trans (le_max_left _ _)
  linarith

private theorem exists_weighted_coupling_bound {d : ℕ} (m0 : SmoothPeriodic d)
    (hm0_pos : ∀ x, 0 < m0 x) (hm0_mass : (∫ x in euclideanCell d, m0 x) = 1)
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Ioi 0)) {CF : ℝ}
    (hF_cond : ∀ ρ : SmoothPeriodic d, (∀ x, 0 < ρ x) →
      (∫ x in euclideanCell d, ρ x) = 1 →
      (∫ x in euclideanCell d, F (ρ x)) ≤
        CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x)) :
    ∃ C0 : ℝ, ∀ ρ : SmoothPeriodic d, (∀ x, 0 < ρ x) →
      (∫ x in euclideanCell d, ρ x) = 1 →
      (∫ x in euclideanCell d, m0 x * F (ρ x)) ≤
        C0 + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨CF, fun ρ hρ_pos hρ_mass => ?_⟩
    have hm0_const : ∀ x : EuclideanSpace ℝ (Fin 0), m0 x = m0 0 := fun x =>
      congrArg m0 (Subsingleton.elim x 0)
    have hm0_one : m0 0 = 1 := by
      have : (∫ x in euclideanCell 0, m0 x) = ∫ _x in euclideanCell 0, m0 0 :=
        setIntegral_congr_fun (measurableSet_euclideanCell 0) fun x _ => hm0_const x
      rwa [this, integral_cell_const 0 (m0 0)] at hm0_mass
    have heq : (∫ x in euclideanCell 0, m0 x * F (ρ x)) = ∫ x in euclideanCell 0, F (ρ x) :=
      setIntegral_congr_fun (measurableSet_euclideanCell 0) fun x _ => by
        rw [hm0_const x, hm0_one, one_mul]
    exact heq ▸ hF_cond ρ hρ_pos hρ_mass
  · let i₀ : Fin d := ⟨0, hd⟩
    obtain ⟨κ_raw, hκ_raw_pos, hκ_raw_le⟩ := exists_pos_lower_bound_of_periodic m0 hm0_pos
    let κ0 : ℝ := min κ_raw 1
    have hκ0_pos : 0 < κ0 := lt_min hκ_raw_pos zero_lt_one
    have hκ0_le_one : κ0 ≤ 1 := min_le_right _ _
    have hm0_ge : ∀ x, κ0 ≤ m0 x := fun x => le_trans (min_le_left _ _) (hκ_raw_le x)
    let M0 : ℝ := max (sSup (Set.range m0)) 4
    have hM0_ge4 : 4 ≤ M0 := le_max_right _ _
    have hm0_le : ∀ x, m0 x ≤ M0 := fun x =>
      (le_sSup_range_of_periodic m0.smooth.continuous m0.periodic x).trans (le_max_left _ _)
    obtain ⟨Kpos, hKpos_nn, hKpos⟩ := exists_upper_bound_small i₀ hF_cont hF_cond
    obtain ⟨Kneg, hKneg_nn, hKneg⟩ := exists_lower_bound_large i₀ hF_cont hF_cond
    obtain ⟨Kmid_raw, hKmid_raw⟩ := isCompact_Icc.bddAbove_image
      (continuous_abs.comp_continuousOn (hF_cont.mono fun s (hs : s ∈ Set.Icc κ0 (2 * M0)) =>
        show (0 : ℝ) < s by linarith [hs.1]))
    let Kmid : ℝ := max Kmid_raw 0
    have hKmid_nn : 0 ≤ Kmid := le_max_right _ _
    let A : ℝ := M0 * Kpos + 2 * M0 * Kmid
    have hpt : ∀ x, ∀ s > 0,
        m0 x * F s ≤ (A + ((1 / 2 : ℝ) * Kneg) * s) + (1 / 2 : ℝ) * (s * F s) := by
      intro x s hs
      have hm0x_pos : 0 < m0 x := hm0_pos x
      have hm0x_le : m0 x ≤ M0 := hm0_le x
      have hm0x_ge : κ0 ≤ m0 x := hm0_ge x
      have hA_nn : 0 ≤ A := by dsimp [A]; positivity
      by_cases hs1 : s ≤ κ0
      · by_cases hFs : F s ≤ 0
        · have h1 : m0 x * F s ≤ (1 / 2 : ℝ) * (s * F s) := by
            have : (1 / 2 : ℝ) * s ≤ m0 x := by linarith
            simpa [mul_assoc] using mul_le_mul_of_nonpos_right this hFs
          have h2 : 0 ≤ A + ((1 / 2 : ℝ) * Kneg) * s := by positivity
          linarith
        · have hFs_pos : 0 < F s := lt_of_not_ge hFs
          have h1 : m0 x * F s ≤ M0 * Kpos :=
            mul_le_mul hm0x_le (hKpos s ⟨hs, le_trans hs1 hκ0_le_one⟩) hFs_pos.le (by positivity)
          have h2 : 0 ≤ 2 * M0 * Kmid + ((1 / 2 : ℝ) * Kneg) * s + (1 / 2 : ℝ) * (s * F s) := by
            positivity
          dsimp [A]; linarith
      · by_cases hs2 : s ≤ 2 * M0
        · have hFs_abs : |F s| ≤ Kmid :=
            le_trans (hKmid_raw ⟨s, ⟨le_of_not_ge hs1, hs2⟩, rfl⟩) (le_max_left _ _)
          have h1 : m0 x * F s - (1 / 2 : ℝ) * (s * F s) ≤ (m0 x + (1 / 2 : ℝ) * s) * Kmid := by
            have hF1 : F s ≤ Kmid := (le_abs_self _).trans hFs_abs
            have hF2 : -Kmid ≤ F s := by linarith [neg_abs_le (F s)]
            have ha : m0 x * F s ≤ m0 x * Kmid := mul_le_mul_of_nonneg_left hF1 hm0x_pos.le
            have hb : -((1 / 2 : ℝ) * s * Kmid) ≤ (1 / 2 : ℝ) * (s * F s) := by
              have := mul_le_mul_of_nonneg_left hF2 (by positivity : 0 ≤ (1 / 2 : ℝ) * s)
              linarith
            linarith
          have h2 : (m0 x + (1 / 2 : ℝ) * s) * Kmid ≤ 2 * M0 * Kmid :=
            mul_le_mul_of_nonneg_right (by linarith) hKmid_nn
          have h3 : 0 ≤ M0 * Kpos + ((1 / 2 : ℝ) * Kneg) * s := by positivity
          dsimp [A]; linarith
        · by_cases hFs : 0 ≤ F s
          · have h1 : m0 x * F s ≤ (1 / 2 : ℝ) * (s * F s) := by
              have : m0 x ≤ (1 / 2 : ℝ) * s := by linarith [le_of_not_ge hs2]
              simpa [mul_assoc] using mul_le_mul_of_nonneg_right this hFs
            have h2 : 0 ≤ A + ((1 / 2 : ℝ) * Kneg) * s := by positivity
            linarith
          · have hFs_neg : F s < 0 := lt_of_not_ge hFs
            have hFs_lo : 0 ≤ F s + Kneg := by linarith [hKneg s (by linarith [le_of_not_ge hs2])]
            have h1 : m0 x * F s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0x_pos.le hFs_neg.le
            have h2 : 0 ≤ (1 / 2 : ℝ) * s * (F s + Kneg) :=
              mul_nonneg (by positivity) hFs_lo
            dsimp [A]; linarith
    refine ⟨A + (1 / 2 : ℝ) * Kneg, fun ρ hρ_pos hρ_mass => ?_⟩
    have hFρ_cont : Continuous (fun x => F (ρ x)) :=
      hF_cont.comp_continuous ρ.smooth.continuous fun x => hρ_pos x
    have hc1 : Continuous (fun x => A + ((1 / 2 : ℝ) * Kneg) * ρ x) :=
      continuous_const.add (continuous_const.mul ρ.smooth.continuous)
    have hc2 : Continuous (fun x => (1 / 2 : ℝ) * (ρ x * F (ρ x))) :=
      continuous_const.mul (ρ.smooth.continuous.mul hFρ_cont)
    have hc1b : Continuous (fun x => (1 / 2 : ℝ) * Kneg * ρ x) :=
      continuous_const.mul ρ.smooth.continuous
    have hmono := integral_cell_mono
      (fun x => m0 x * F (ρ x))
      (fun x => (A + ((1 / 2 : ℝ) * Kneg) * ρ x) + (1 / 2 : ℝ) * (ρ x * F (ρ x)))
      (m0.smooth.continuous.mul hFρ_cont) (hc1.add hc2) (fun x => hpt x (ρ x) (hρ_pos x))
    rw [integral_cell_add hc1 hc2, integral_cell_add continuous_const hc1b,
      integral_cell_const d A, integral_const_mul, hρ_mass, mul_one, integral_const_mul] at hmono
    exact hmono

/-! ### Proposition 6.6: Space-time Fubini, mass conservation, and first-order energy bound -/

private theorem integrable_cylinder_cell {d : ℕ} {a b : ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hH : Continuous (Function.uncurry H)) :
    Integrable (Function.uncurry H)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (euclideanCell d))) := by
  let H₀ : ℝ × (Fin d → ℝ) → ℝ := fun p => H p.1 (WithLp.toLp 2 p.2)
  have hH₀_cont : Continuous H₀ :=
    hH.comp (continuous_fst.prodMk
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp continuous_snd))
  have hK : IsCompact (Set.Icc a b ×ˢ Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hIntOn : IntegrableOn H₀ (Set.Ioc a b ×ˢ piCell d)
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    (hH₀_cont.continuousOn.integrableOn_compact hK).mono_set fun p hp =>
      ⟨Set.Ioc_subset_Icc_self hp.1, fun i _ => Set.Ioc_subset_Icc_self (hp.2 i)⟩
  have hIntProd : Integrable H₀
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (piCell d))) := by
    rwa [Measure.prod_restrict]
  have hmp : MeasurePreserving (Prod.map id (WithLp.toLp 2))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (piCell d)))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (euclideanCell d))) :=
    (MeasurePreserving.id (volume.restrict (Set.Ioc a b))).prod (toLp_cell_measurePreserving d)
  have hemb : MeasurableEmbedding (Prod.map (id : ℝ → ℝ) (WithLp.toLp 2 : (Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d))) :=
    MeasurableEmbedding.id.prodMap (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  exact (hmp.integrable_comp_emb hemb).mp hIntProd

private theorem intervalIntegrable_cell_slice {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hH : Continuous (Function.uncurry H)) :
    IntervalIntegrable (fun t => ∫ x in euclideanCell d, H t x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (integrable_cylinder_cell hH).integral_prod_left

private theorem integral_interval_cell_swap {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hH : Continuous (Function.uncurry H)) :
    (∫ t in a..b, ∫ x in euclideanCell d, H t x) =
      ∫ x in euclideanCell d, ∫ t in a..b, H t x := by
  have hInt := integrable_cylinder_cell (a := a) (b := b) hH
  calc (∫ t in a..b, ∫ x in euclideanCell d, H t x)
      = ∫ t in Set.Ioc a b, ∫ x in euclideanCell d, Function.uncurry H (t, x) := by
        rw [intervalIntegral.integral_of_le hab]; rfl
    _ = ∫ z, Function.uncurry H z
          ∂((volume.restrict (Set.Ioc a b)).prod (volume.restrict (euclideanCell d))) :=
        (integral_prod (Function.uncurry H) hInt).symm
    _ = ∫ x in euclideanCell d, ∫ t in Set.Ioc a b, Function.uncurry H (t, x) :=
        integral_prod_symm (Function.uncurry H) hInt
    _ = ∫ x in euclideanCell d, ∫ t in a..b, H t x := by
        refine setIntegral_congr_fun (measurableSet_euclideanCell d) fun x _ => ?_
        rw [intervalIntegral.integral_of_le hab]; rfl

private theorem continuous_time_deriv_uncurry {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => deriv (fun s => f s p.2) p.1) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => deriv (fun s => f s p.2) p.1) =
      fun p => fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨t, x⟩
    have hline : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (((hf.differentiable (by decide) (t, x)).hasFDerivAt).comp_hasDerivAt t hline).deriv
  rw [heq]
  exact (hf.continuous_fderiv (by decide)).clm_apply continuous_const

private theorem continuous_space_deriv_uncurry {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (i : Fin d) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => partialDeriv i (f p.1) p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => partialDeriv i (f p.1) p.2) =
      fun p => fderiv ℝ (Function.uncurry f) p (0, EuclideanSpace.single i 1) := by
    ext ⟨t, x⟩
    unfold partialDeriv
    have h1 := (hf.differentiable (by decide) (t, x)).hasFDerivAt
    have h2 := (hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
    exact congrArg (fun L => L (EuclideanSpace.single i 1)) (h1.comp x h2).fderiv
  rw [heq]
  exact (hf.continuous_fderiv (by decide)).clm_apply continuous_const

private theorem mass_conservation_slice {d : ℕ}
    {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m0 : SmoothPeriodic d} {ε T : ℝ}
    (hu_smooth : ContDiff ℝ ∞ (Function.uncurry u))
    (hm_smooth : ContDiff ℝ ∞ (Function.uncurry m))
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsPeriodic (u t))
    (hm_per : ∀ t ∈ Set.Icc 0 T, IsPeriodic (m t))
    (hm0_mass : (∫ x in euclideanCell d, m0 x) = 1)
    (hm_init : ∀ x, m 0 x = m0 x)
    (hFP : ∀ t ∈ Set.Icc 0 T, ∀ x,
      deriv (fun s => m s x) t -
        ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ x in euclideanCell d, m t x) = 1 := by
  have hswap := integral_interval_cell_swap ht.1
    (H := fun s x => deriv (fun r => m r x) s) (continuous_time_deriv_uncurry hm_smooth)
  have hslice_zero : ∀ s ∈ Set.uIcc 0 t,
      (∫ x in euclideanCell d, deriv (fun r => m r x) s) = 0 := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
    have hms : ContDiff ℝ ∞ (m s) := contDiff_slice_x hm_smooth s
    have hus : ContDiff ℝ ∞ (u s) := contDiff_slice_x hu_smooth s
    have hpt : (fun x => deriv (fun r => m r x) s) =
        fun x => ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (m s)) x) +
          ∑ i : Fin d, partialDeriv i (fun y => m s y * partialDeriv i (u s) y) x := by
      ext x; linarith [hFP s hsT x]
    rw [hpt]
    have hc1 : Continuous (fun x => ε * ∑ i : Fin d, partialDeriv i (partialDeriv i (m s)) x) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ =>
        partialDeriv_continuous (partialDeriv_contDiff hms i) i)
    have hc2 : Continuous (fun x =>
        ∑ i : Fin d, partialDeriv i (fun y => m s y * partialDeriv i (u s) y) x) :=
      continuous_finsetSum _ fun i _ =>
        partialDeriv_continuous (hms.mul (partialDeriv_contDiff hus i)) i
    rw [integral_cell_add hc1 hc2, integral_const_mul,
      integral_cell_finsetSum Finset.univ (fun i _ =>
        partialDeriv_continuous (partialDeriv_contDiff hms i) i),
      integral_cell_finsetSum Finset.univ (fun i _ =>
        partialDeriv_continuous (hms.mul (partialDeriv_contDiff hus i)) i)]
    have hz1 : ∀ i : Fin d, (∫ x in euclideanCell d, partialDeriv i (partialDeriv i (m s)) x) = 0 :=
      fun i => integral_partialDeriv_eq_zero (partialDeriv_contDiff hms i)
        ((hm_per s hsT).partialDeriv i) i
    have hz2 : ∀ i : Fin d,
        (∫ x in euclideanCell d, partialDeriv i (fun y => m s y * partialDeriv i (u s) y) x) = 0 :=
      fun i => integral_partialDeriv_eq_zero (hms.mul (partialDeriv_contDiff hus i))
        (fun k y => by
          dsimp only
          rw [hm_per s hsT k y, ((hu_per s hsT).partialDeriv i) k y]) i
    simp [hz1, hz2]
  have hlhs : (∫ s in (0 : ℝ)..t, ∫ x in euclideanCell d, deriv (fun r => m r x) s) = 0 := by
    rw [intervalIntegral.integral_congr hslice_zero, intervalIntegral.integral_zero]
  have hrhs : (∫ x in euclideanCell d, ∫ s in (0 : ℝ)..t, deriv (fun r => m r x) s) =
      (∫ x in euclideanCell d, m t x) - ∫ x in euclideanCell d, m0 x := by
    have hftc : ∀ x, (∫ s in (0 : ℝ)..t, deriv (fun r => m r x) s) = m t x - m0 x := by
      intro x
      have hmx : ContDiff ℝ ∞ (fun r => m r x) := contDiff_slice_t hm_smooth x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => (hmx.differentiable (by decide) r).hasDerivAt)
        ((hmx.continuous_deriv (by decide)).intervalIntegrable 0 t), hm_init x]
    simp_rw [hftc]
    exact integral_cell_sub (contDiff_slice_x hm_smooth t).continuous m0.smooth.continuous
  linarith

/-- Time-dependent first-order Lasry–Lions energy estimate (`GPV`, Proposition 6.6, p. 63).

Under the coupling condition `(6.4)` across smooth positive unit-mass periodic densities, there
exists a constant $C > 0$ depending only on the problem data $(V, u_T, m_0, F, C_F, \epsilon, T)$
such that every classical solution $(u, m)$ of `(6.2)`–`(6.3)` satisfies
$\int_0^T \int_{(0, 1]^d} \bigl((m + m_0)\frac{|Du|^2}{2} + m F(m)\bigr)\,dx\,dt \le C$.
By joint continuity on $[0, T] \times \mathbb{R}^d$ and Fubini's theorem, the time-outer integral
stated here equals the space-outer integral written in `GPV`. -/
theorem timeDependent_first_order_energy_bound {d : ℕ}
    (V uT m0 : SmoothPeriodic d) (F : ℝ → ℝ) (CF ε T : ℝ)
    (hε : 0 ≤ ε) (hT : 0 < T)
    (hm0_pos : ∀ x, 0 < m0 x)
    (hm0_mass : (∫ x in euclideanCell d, m0 x) = 1)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hF_cond : ∀ ρ : SmoothPeriodic d, (∀ x, 0 < ρ x) →
      (∫ x in euclideanCell d, ρ x) = 1 →
      (∫ x in euclideanCell d, F (ρ x)) ≤
        CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x)) :
    ∃ C > 0, ∀ (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ (Function.uncurry u) →
      ContDiff ℝ ∞ (Function.uncurry m) →
      (∀ t ∈ Set.Icc 0 T, IsPeriodic (u t)) →
      (∀ t ∈ Set.Icc 0 T, IsPeriodic (m t)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x, 0 < m t x) →
      (∀ x, u T x = uT x) →
      (∀ x, m 0 x = m0 x) →
      (∀ t ∈ Set.Icc 0 T, ∀ x,
        -deriv (fun s => u s x) t -
          ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2 + V x = F (m t x)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x,
        deriv (fun s => m s x) t -
          ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
          (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0) →
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        ((m t x + m0 x) * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2) +
          m t x * F (m t x))) ≤ C := by
  obtain ⟨C0, hC0⟩ := exists_weighted_coupling_bound m0 hm0_pos hm0_mass hF_cont hF_cond
  let MV : ℝ := sSup (Set.range fun y => |V y|)
  have hV_abs : ∀ y, |V y| ≤ MV := le_sSup_range_of_periodic V.smooth.continuous.abs
    (fun k y => by simp [V.periodic k y])
  let lap_uT : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y => ∑ i : Fin d, partialDeriv i (partialDeriv i uT) y
  have hlap_uT_cont : Continuous lap_uT :=
    continuous_finsetSum _ fun i _ => partialDeriv_continuous (partialDeriv_contDiff uT.smooth i) i
  have hlap_uT_per : IsPeriodic (fun y => |lap_uT y|) := fun k y => by
    dsimp [lap_uT]; congr 1
    exact Finset.sum_congr rfl fun i _ => ((uT.periodic.partialDeriv i).partialDeriv i) k y
  let Mlap : ℝ := sSup (Set.range fun y => |lap_uT y|)
  have hlap_uT_abs : ∀ y, |lap_uT y| ≤ Mlap :=
    le_sSup_range_of_periodic hlap_uT_cont.abs hlap_uT_per
  let gradSq_uT : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ i : Fin d, (partialDeriv i uT y) ^ 2
  have hgradSq_uT_cont : Continuous gradSq_uT :=
    continuous_finsetSum _ fun i _ => (partialDeriv_continuous uT.smooth i).pow 2
  have hgradSq_uT_per : IsPeriodic gradSq_uT := fun k y => by
    dsimp [gradSq_uT]
    exact Finset.sum_congr rfl fun i _ => by rw [(uT.periodic.partialDeriv i) k y]
  let Mgrad : ℝ := sSup (Set.range gradSq_uT)
  have hgradSq_uT_le : ∀ y, gradSq_uT y ≤ Mgrad :=
    le_sSup_range_of_periodic hgradSq_uT_cont hgradSq_uT_per
  let fisher_m0 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y => (∑ i : Fin d, (partialDeriv i m0 y) ^ 2) / m0 y
  have hfisher_cont : Continuous fisher_m0 :=
    (continuous_finsetSum _ fun i _ => (partialDeriv_continuous m0.smooth i).pow 2).div
      m0.smooth.continuous fun y => (hm0_pos y).ne'
  let Ifisher : ℝ := ∫ x in euclideanCell d, fisher_m0 x
  let S : ℝ := C0 + ε ^ 2 * Ifisher + ε * Mlap + Mgrad + 2 * MV
  let C : ℝ := max (2 * T * S) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro u m hu_smooth hm_smooth hu_per hm_per hm_pos hu_term hm_init hHJ hFP
  let clampT : ℝ → ℝ := fun t => max 0 (min T t)
  have hclamp_cont : Continuous clampT :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t, clampT t ∈ Set.Icc 0 T := fun t =>
    ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc 0 T, clampT t = t := fun t ht => by
    simp [clampT, min_eq_right ht.2, max_eq_right ht.1]
  have hFm_clamp_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      F (m (clampT p.1) p.2)) :=
    hF_cont.comp_continuous
      (hm_smooth.continuous.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_snd))
      fun p => hm_pos (clampT p.1) (hclamp_mem p.1) p.2
  let timeTerm : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x =>
    deriv (fun s => u s x) t * (m t x - m0 x) + (u t x - uT x) * deriv (fun s => m s x) t
  have htimeTerm_cont : Continuous (Function.uncurry timeTerm) :=
    ((continuous_time_deriv_uncurry hu_smooth).mul
      (hm_smooth.continuous.sub (m0.smooth.continuous.comp continuous_snd))).add
      ((hu_smooth.continuous.sub (uT.smooth.continuous.comp continuous_snd)).mul
        (continuous_time_deriv_uncurry hm_smooth))
  have htime_zero : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, timeTerm t x) = 0 := by
    rw [integral_interval_cell_swap hT.le htimeTerm_cont]
    have hx_zero : ∀ x, (∫ t in (0 : ℝ)..T, timeTerm t x) = 0 := by
      intro x
      let φ : ℝ → ℝ := fun s => (u s x - uT x) * (m s x - m0 x)
      have hφ_deriv : ∀ s, HasDerivAt φ (timeTerm s x) s := fun s =>
        ((((contDiff_slice_t hu_smooth x).differentiable (by decide) s).hasDerivAt).sub_const _).mul
          ((((contDiff_slice_t hm_smooth x).differentiable (by decide) s).hasDerivAt).sub_const _)
      have hφ'_cont : Continuous (fun s => timeTerm s x) :=
        htimeTerm_cont.comp (continuous_id.prodMk continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ_deriv s)
        (hφ'_cont.intervalIntegrable 0 T)]
      simp [φ, hu_term x, hm_init x]
    simp_rw [hx_zero]; simp
  let E : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x =>
    (m (clampT t) x + m0 x) * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2) +
      m (clampT t) x * F (m (clampT t) x)
  have hE_cont : Continuous (Function.uncurry E) := by
    have hm_cl : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => m (clampT p.1) p.2) :=
      hm_smooth.continuous.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
    have hdu : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        (∑ i : Fin d, (partialDeriv i (u p.1) p.2) ^ 2) / 2) :=
      (continuous_finsetSum _ fun i _ =>
        (continuous_space_deriv_uncurry hu_smooth i).pow 2).div_const 2
    exact ((hm_cl.add (m0.smooth.continuous.comp continuous_snd)).mul hdu).add
      (hm_cl.mul hFm_clamp_cont)
  have hslice : ∀ t ∈ Set.Icc 0 T,
      (∫ x in euclideanCell d, E t x) ≤ 2 * S - 2 * ∫ x in euclideanCell d, timeTerm t x := by
    intro t ht
    have hct : clampT t = t := hclamp_eq t ht
    have hut : ContDiff ℝ ∞ (u t) := contDiff_slice_x hu_smooth t
    have hmt : ContDiff ℝ ∞ (m t) := contDiff_slice_x hm_smooth t
    have hut_per : IsPeriodic (u t) := hu_per t ht
    have hmt_per : IsPeriodic (m t) := hm_per t ht
    have hmt_pos : ∀ x, 0 < m t x := hm_pos t ht
    have hmt_mass : (∫ x in euclideanCell d, m t x) = 1 :=
      mass_conservation_slice hu_smooth hm_smooth hu_per hm_per hm0_mass hm_init hFP ht
    let ρt : SmoothPeriodic d := ⟨m t, hmt, hmt_per⟩
    have hFm_cont_x : Continuous (fun x => F (m t x)) :=
      hF_cont.comp_continuous hmt.continuous hmt_pos
    have hibp_lap : ∀ i : Fin d,
        (∫ x in euclideanCell d,
          (-(m t x - m0 x) * partialDeriv i (partialDeriv i (u t)) x +
            (u t x - uT x) * partialDeriv i (partialDeriv i (m t)) x)) =
          -(∫ x in euclideanCell d, partialDeriv i m0 x * partialDeriv i (u t) x) -
            ∫ x in euclideanCell d, m t x * partialDeriv i (partialDeriv i uT) x := by
      intro i
      have h1 := periodic_cell_integration_by_parts (partialDeriv_contDiff hut i)
        (hmt.sub m0.smooth) (hut_per.partialDeriv i)
        (fun k x => by dsimp only; rw [hmt_per k x, m0.periodic k x]) i
      have h2 := periodic_cell_integration_by_parts (partialDeriv_contDiff hmt i)
        (hut.sub uT.smooth) (hmt_per.partialDeriv i)
        (fun k x => by dsimp only; rw [hut_per k x, uT.periodic k x]) i
      have h3 := periodic_cell_integration_by_parts hmt (partialDeriv_contDiff uT.smooth i)
        hmt_per (uT.periodic.partialDeriv i) i
      have hcA : Continuous (fun x =>
          -(m t x - m0 x) * partialDeriv i (partialDeriv i (u t)) x) :=
        (hmt.continuous.sub m0.smooth.continuous).neg.mul
          (partialDeriv_continuous (partialDeriv_contDiff hut i) i)
      have hcB : Continuous (fun x =>
          (u t x - uT x) * partialDeriv i (partialDeriv i (m t)) x) :=
        (hut.continuous.sub uT.smooth.continuous).mul
          (partialDeriv_continuous (partialDeriv_contDiff hmt i) i)
      rw [integral_cell_add hcA hcB]
      have hA_eq : (∫ x in euclideanCell d,
          -(m t x - m0 x) * partialDeriv i (partialDeriv i (u t)) x) =
          ∫ x in euclideanCell d, partialDeriv i (u t) x *
            (partialDeriv i (m t) x - partialDeriv i m0 x) := by
        have hcomm : (fun x => -(m t x - m0 x) * partialDeriv i (partialDeriv i (u t)) x) =
            fun x => -(partialDeriv i (partialDeriv i (u t)) x * (m t x - m0 x)) := by
          ext x; ring
        rw [hcomm, integral_neg, h1, neg_neg]
        simp_rw [partialDeriv_sub hmt m0.smooth i]
      have hB_eq : (∫ x in euclideanCell d,
          (u t x - uT x) * partialDeriv i (partialDeriv i (m t)) x) =
          -(∫ x in euclideanCell d, partialDeriv i (m t) x *
            (partialDeriv i (u t) x - partialDeriv i uT x)) := by
        have hcomm : (fun x => (u t x - uT x) * partialDeriv i (partialDeriv i (m t)) x) =
            fun x => partialDeriv i (partialDeriv i (m t)) x * (u t x - uT x) := by
          ext x; ring
        rw [hcomm, h2]
        simp_rw [partialDeriv_sub hut uT.smooth i]
      rw [hA_eq, hB_eq]
      have hsub1 : (fun x => partialDeriv i (u t) x *
          (partialDeriv i (m t) x - partialDeriv i m0 x)) =
          fun x => partialDeriv i (u t) x * partialDeriv i (m t) x -
            partialDeriv i m0 x * partialDeriv i (u t) x := by ext x; ring
      have hsub2 : (fun x => partialDeriv i (m t) x *
          (partialDeriv i (u t) x - partialDeriv i uT x)) =
          fun x => partialDeriv i (u t) x * partialDeriv i (m t) x -
            partialDeriv i (m t) x * partialDeriv i uT x := by ext x; ring
      have hc_du_dm : Continuous (fun x => partialDeriv i (u t) x * partialDeriv i (m t) x) :=
        (partialDeriv_continuous hut i).mul (partialDeriv_continuous hmt i)
      have hc_dm0_du : Continuous (fun x => partialDeriv i m0 x * partialDeriv i (u t) x) :=
        (partialDeriv_continuous m0.smooth i).mul (partialDeriv_continuous hut i)
      have hc_dm_duT : Continuous (fun x => partialDeriv i (m t) x * partialDeriv i uT x) :=
        (partialDeriv_continuous hmt i).mul (partialDeriv_continuous uT.smooth i)
      rw [hsub1, hsub2, integral_cell_sub hc_du_dm hc_dm0_du,
        integral_cell_sub hc_du_dm hc_dm_duT, h3]
      linarith
    have hibp_div : ∀ i : Fin d,
        (∫ x in euclideanCell d,
          (u t x - uT x) * partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) =
          -(∫ x in euclideanCell d, m t x * (partialDeriv i (u t) x) ^ 2) +
            ∫ x in euclideanCell d, m t x * partialDeriv i (u t) x * partialDeriv i uT x := by
      intro i
      have h := periodic_cell_integration_by_parts (hmt.mul (partialDeriv_contDiff hut i))
        (hut.sub uT.smooth)
        (fun k y => by dsimp only; rw [hmt_per k y, (hut_per.partialDeriv i) k y])
        (fun k y => by dsimp only; rw [hut_per k y, uT.periodic k y]) i
      have hcomm : (fun x => (u t x - uT x) *
          partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) =
          fun x => partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x *
            (u t x - uT x) := by ext x; ring
      rw [hcomm, h]
      simp_rw [partialDeriv_sub hut uT.smooth i]
      have hexp : (fun x => m t x * partialDeriv i (u t) x *
          (partialDeriv i (u t) x - partialDeriv i uT x)) =
          fun x => m t x * (partialDeriv i (u t) x) ^ 2 -
            m t x * partialDeriv i (u t) x * partialDeriv i uT x := by ext x; ring
      have hc_m_du2 : Continuous (fun x => m t x * (partialDeriv i (u t) x) ^ 2) :=
        hmt.continuous.mul ((partialDeriv_continuous hut i).pow 2)
      have hc_m_du_duT : Continuous (fun x =>
          m t x * partialDeriv i (u t) x * partialDeriv i uT x) :=
        (hmt.continuous.mul (partialDeriv_continuous hut i)).mul
          (partialDeriv_continuous uT.smooth i)
      rw [hexp, integral_cell_sub hc_m_du2 hc_m_du_duT]
      ring
    have hpt_id : ∀ x,
        (m t x + m0 x) * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2) +
          m t x * F (m t x) =
          m0 x * F (m t x) - timeTerm t x + (m t x - m0 x) * V x +
            ε * (∑ i : Fin d,
              (-(m t x - m0 x) * partialDeriv i (partialDeriv i (u t)) x +
                (u t x - uT x) * partialDeriv i (partialDeriv i (m t)) x)) +
            ∑ i : Fin d,
              ((u t x - uT x) * partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x +
                m t x * (partialDeriv i (u t) x) ^ 2) := by
      intro x
      have hu_t : deriv (fun s => u s x) t =
          -ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
            (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2 + V x - F (m t x) := by
        linarith [hHJ t ht x]
      have hm_t : deriv (fun s => m s x) t =
          ε * (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) +
            ∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x := by
        linarith [hFP t ht x]
      have hsum_lap : ∑ i : Fin d,
          (-(m t x - m0 x) * partialDeriv i (partialDeriv i (u t)) x +
            (u t x - uT x) * partialDeriv i (partialDeriv i (m t)) x) =
          -(m t x - m0 x) * (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
            (u t x - uT x) * ∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsum_div : ∑ i : Fin d,
          ((u t x - uT x) * partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x +
            m t x * (partialDeriv i (u t) x) ^ 2) =
          (u t x - uT x) *
            (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) +
            m t x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [timeTerm]
      rw [hu_t, hm_t, hsum_lap, hsum_div]
      ring
    have hEt_eq : (∫ x in euclideanCell d, E t x) =
        ∫ x in euclideanCell d,
          ((m t x + m0 x) * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2) +
            m t x * F (m t x)) := by
      dsimp [E]; simp_rw [hct]
    have hc_m0F : Continuous (fun x => m0 x * F (m t x)) := m0.smooth.continuous.mul hFm_cont_x
    have hc_tt : Continuous (fun x => timeTerm t x) :=
      htimeTerm_cont.comp (continuous_const.prodMk continuous_id)
    have hc_V : Continuous (fun x => (m t x - m0 x) * V x) :=
      (hmt.continuous.sub m0.smooth.continuous).mul V.smooth.continuous
    have hc_lap_i : ∀ i : Fin d, Continuous (fun x =>
        -(m t x - m0 x) * partialDeriv i (partialDeriv i (u t)) x +
          (u t x - uT x) * partialDeriv i (partialDeriv i (m t)) x) := fun i =>
      ((hmt.continuous.sub m0.smooth.continuous).neg.mul
        (partialDeriv_continuous (partialDeriv_contDiff hut i) i)).add
        ((hut.continuous.sub uT.smooth.continuous).mul
          (partialDeriv_continuous (partialDeriv_contDiff hmt i) i))
    have hc_div_i : ∀ i : Fin d, Continuous (fun x =>
        (u t x - uT x) * partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x +
          m t x * (partialDeriv i (u t) x) ^ 2) := fun i =>
      ((hut.continuous.sub uT.smooth.continuous).mul
        (partialDeriv_continuous (hmt.mul (partialDeriv_contDiff hut i)) i)).add
        (hmt.continuous.mul ((partialDeriv_continuous hut i).pow 2))
    have hc_lap : Continuous (fun x => ε * ∑ i : Fin d,
        (-(m t x - m0 x) * partialDeriv i (partialDeriv i (u t)) x +
          (u t x - uT x) * partialDeriv i (partialDeriv i (m t)) x)) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ => hc_lap_i i)
    have hc_div : Continuous (fun x => ∑ i : Fin d,
        ((u t x - uT x) * partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x +
          m t x * (partialDeriv i (u t) x) ^ 2)) :=
      continuous_finsetSum _ fun i _ => hc_div_i i
    have hc12 : Continuous (fun x => m0 x * F (m t x) - timeTerm t x) := hc_m0F.sub hc_tt
    have hc123 : Continuous (fun x => m0 x * F (m t x) - timeTerm t x + (m t x - m0 x) * V x) :=
      hc12.add hc_V
    have hc1234 : Continuous (fun x =>
        m0 x * F (m t x) - timeTerm t x + (m t x - m0 x) * V x +
          ε * ∑ i : Fin d,
            (-(m t x - m0 x) * partialDeriv i (partialDeriv i (u t)) x +
              (u t x - uT x) * partialDeriv i (partialDeriv i (m t)) x)) :=
      hc123.add hc_lap
    have hsum_lap_int : (∑ i : Fin d, ∫ x in euclideanCell d,
        (-(m t x - m0 x) * partialDeriv i (partialDeriv i (u t)) x +
          (u t x - uT x) * partialDeriv i (partialDeriv i (m t)) x)) =
        -(∫ x in euclideanCell d, ∑ i : Fin d, partialDeriv i m0 x * partialDeriv i (u t) x) -
          ∫ x in euclideanCell d, m t x * lap_uT x := by
      simp_rw [hibp_lap]
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← integral_cell_finsetSum Finset.univ
          (f := fun i x => partialDeriv i m0 x * partialDeriv i (u t) x)
          (fun i _ => (partialDeriv_continuous m0.smooth i).mul (partialDeriv_continuous hut i))]
      have hmul_sum : (fun x => m t x * lap_uT x) =
          fun x => ∑ i : Fin d, m t x * partialDeriv i (partialDeriv i uT) x := by
        ext x; dsimp [lap_uT]; rw [Finset.mul_sum]
      rw [hmul_sum, integral_cell_finsetSum Finset.univ
        (f := fun i x => m t x * partialDeriv i (partialDeriv i uT) x) (fun i _ =>
          hmt.continuous.mul (partialDeriv_continuous (partialDeriv_contDiff uT.smooth i) i))]
    have hsum_div_int : (∑ i : Fin d, ∫ x in euclideanCell d,
        ((u t x - uT x) * partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x +
          m t x * (partialDeriv i (u t) x) ^ 2)) =
        ∫ x in euclideanCell d,
          ∑ i : Fin d, m t x * partialDeriv i (u t) x * partialDeriv i uT x := by
      have hterm : ∀ i : Fin d, (∫ x in euclideanCell d,
          ((u t x - uT x) * partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x +
            m t x * (partialDeriv i (u t) x) ^ 2)) =
          ∫ x in euclideanCell d, m t x * partialDeriv i (u t) x * partialDeriv i uT x := by
        intro i
        have hcD1 : Continuous (fun x =>
            (u t x - uT x) * partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) :=
          (hut.continuous.sub uT.smooth.continuous).mul
            (partialDeriv_continuous (hmt.mul (partialDeriv_contDiff hut i)) i)
        have hcD2 : Continuous (fun x => m t x * (partialDeriv i (u t) x) ^ 2) :=
          hmt.continuous.mul ((partialDeriv_continuous hut i).pow 2)
        rw [integral_cell_add hcD1 hcD2, hibp_div i]
        ring
      simp_rw [hterm]
      exact (integral_cell_finsetSum Finset.univ
        (f := fun i x => m t x * partialDeriv i (u t) x * partialDeriv i uT x) (fun i _ =>
          (hmt.continuous.mul (partialDeriv_continuous hut i)).mul
            (partialDeriv_continuous uT.smooth i))).symm
    have hE_id : (∫ x in euclideanCell d, E t x) =
        (∫ x in euclideanCell d, m0 x * F (m t x)) -
          (∫ x in euclideanCell d, timeTerm t x) +
          (∫ x in euclideanCell d, (m t x - m0 x) * V x) +
          (-(ε * ∫ x in euclideanCell d,
              ∑ i : Fin d, partialDeriv i m0 x * partialDeriv i (u t) x) -
            ε * ∫ x in euclideanCell d, m t x * lap_uT x) +
          ∫ x in euclideanCell d,
            ∑ i : Fin d, m t x * partialDeriv i (u t) x * partialDeriv i uT x := by
      rw [hEt_eq]
      simp_rw [hpt_id]
      rw [integral_cell_add hc1234 hc_div,
        integral_cell_add hc123 hc_lap,
        integral_cell_add hc12 hc_V,
        integral_cell_sub hc_m0F hc_tt,
        integral_const_mul,
        integral_cell_finsetSum Finset.univ (fun i _ => hc_lap_i i),
        integral_cell_finsetSum Finset.univ (fun i _ => hc_div_i i),
        hsum_lap_int, hsum_div_int]
      ring
    have hb_F : (∫ x in euclideanCell d, m0 x * F (m t x)) ≤
        C0 + (1 / 2 : ℝ) * ∫ x in euclideanCell d, m t x * F (m t x) :=
      hC0 ρt hmt_pos hmt_mass
    have hb_V : (∫ x in euclideanCell d, (m t x - m0 x) * V x) ≤ 2 * MV := by
      have hptV : ∀ x, (m t x - m0 x) * V x ≤ (m t x + m0 x) * MV := fun x => by
        have h1 : V x ≤ MV := (le_abs_self _).trans (hV_abs x)
        have h2 : -MV ≤ V x := by linarith [neg_abs_le (V x), hV_abs x]
        have ha : m t x * V x ≤ m t x * MV := mul_le_mul_of_nonneg_left h1 (hmt_pos x).le
        have hb : -(m0 x * MV) ≤ m0 x * V x := by
          have := mul_le_mul_of_nonneg_left h2 (hm0_pos x).le; linarith
        linarith
      calc (∫ x in euclideanCell d, (m t x - m0 x) * V x)
          ≤ ∫ x in euclideanCell d, (m t x + m0 x) * MV :=
            integral_cell_mono _ _ hc_V
              ((hmt.continuous.add m0.smooth.continuous).mul continuous_const) hptV
        _ = ((∫ x in euclideanCell d, m t x) + ∫ x in euclideanCell d, m0 x) * MV := by
            rw [integral_mul_const, integral_cell_add hmt.continuous m0.smooth.continuous]
        _ = 2 * MV := by rw [hmt_mass, hm0_mass]; ring
    have hb_lap_uT : -(ε * ∫ x in euclideanCell d, m t x * lap_uT x) ≤ ε * Mlap := by
      have h1 : -(∫ x in euclideanCell d, m t x * lap_uT x) ≤ Mlap := by
        have hptL : ∀ x, -(m t x * lap_uT x) ≤ m t x * Mlap := fun x => by
          have h2 : -Mlap ≤ lap_uT x := by linarith [neg_abs_le (lap_uT x), hlap_uT_abs x]
          have := mul_le_mul_of_nonneg_left h2 (hmt_pos x).le
          linarith
        calc -(∫ x in euclideanCell d, m t x * lap_uT x)
            = ∫ x in euclideanCell d, -(m t x * lap_uT x) := (integral_neg _).symm
          _ ≤ ∫ x in euclideanCell d, m t x * Mlap :=
              integral_cell_mono _ _ (hmt.continuous.mul hlap_uT_cont).neg
                (hmt.continuous.mul continuous_const) hptL
          _ = Mlap := by rw [integral_mul_const, hmt_mass, one_mul]
      rw [show -(ε * ∫ x in euclideanCell d, m t x * lap_uT x) =
          ε * (-(∫ x in euclideanCell d, m t x * lap_uT x)) by ring]
      exact mul_le_mul_of_nonneg_left h1 hε
    have hb_m0_du : -(ε * ∫ x in euclideanCell d,
        ∑ i : Fin d, partialDeriv i m0 x * partialDeriv i (u t) x) ≤
        (1 / 4 : ℝ) * (∫ x in euclideanCell d,
          m0 x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) + ε ^ 2 * Ifisher := by
      have hptY : ∀ x, -(ε * ∑ i : Fin d, partialDeriv i m0 x * partialDeriv i (u t) x) ≤
          (1 / 4 : ℝ) * (m0 x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) +
            ε ^ 2 * fisher_m0 x := by
        intro x
        have hm0x : 0 < m0 x := hm0_pos x
        have hcoord : ∀ i : Fin d,
            -(ε * (partialDeriv i m0 x * partialDeriv i (u t) x)) ≤
              (1 / 4 : ℝ) * m0 x * (partialDeriv i (u t) x) ^ 2 +
                ε ^ 2 * (partialDeriv i m0 x) ^ 2 / m0 x := by
          intro i
          have hsq : 0 ≤ ((1 / 2 : ℝ) * m0 x * partialDeriv i (u t) x +
              ε * partialDeriv i m0 x) ^ 2 / m0 x := div_nonneg (sq_nonneg _) hm0x.le
          have hexp : ((1 / 2 : ℝ) * m0 x * partialDeriv i (u t) x +
              ε * partialDeriv i m0 x) ^ 2 / m0 x =
              (1 / 4 : ℝ) * m0 x * (partialDeriv i (u t) x) ^ 2 +
                ε ^ 2 * (partialDeriv i m0 x) ^ 2 / m0 x +
                ε * (partialDeriv i m0 x * partialDeriv i (u t) x) := by
            field_simp [hm0x.ne']; ring
          linarith
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcoord i
        have hl : (∑ i : Fin d, -(ε * (partialDeriv i m0 x * partialDeriv i (u t) x))) =
            -(ε * ∑ i : Fin d, partialDeriv i m0 x * partialDeriv i (u t) x) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        have hr : (∑ i : Fin d, ((1 / 4 : ℝ) * m0 x * (partialDeriv i (u t) x) ^ 2 +
            ε ^ 2 * (partialDeriv i m0 x) ^ 2 / m0 x)) =
            (1 / 4 : ℝ) * (m0 x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) +
              ε ^ 2 * fisher_m0 x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          dsimp [fisher_m0]
          have : (∑ i : Fin d, ε ^ 2 * (partialDeriv i m0 x) ^ 2 / m0 x) =
              ε ^ 2 * ((∑ i : Fin d, (partialDeriv i m0 x) ^ 2) / m0 x) := by
            rw [Finset.sum_div, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]; ring
        linarith
      have hcL : Continuous (fun x =>
          -(ε * ∑ i : Fin d, partialDeriv i m0 x * partialDeriv i (u t) x)) :=
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (partialDeriv_continuous m0.smooth i).mul (partialDeriv_continuous hut i))).neg
      have hcR1 : Continuous (fun x =>
          (1 / 4 : ℝ) * (m0 x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) :=
        continuous_const.mul (m0.smooth.continuous.mul
          (continuous_finsetSum _ fun i _ => (partialDeriv_continuous hut i).pow 2))
      have hcR2 : Continuous (fun x => ε ^ 2 * fisher_m0 x) := continuous_const.mul hfisher_cont
      calc -(ε * ∫ x in euclideanCell d,
            ∑ i : Fin d, partialDeriv i m0 x * partialDeriv i (u t) x)
          = ∫ x in euclideanCell d,
              -(ε * ∑ i : Fin d, partialDeriv i m0 x * partialDeriv i (u t) x) := by
            rw [← integral_const_mul, ← integral_neg]
        _ ≤ ∫ x in euclideanCell d,
              ((1 / 4 : ℝ) * (m0 x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) +
                ε ^ 2 * fisher_m0 x) :=
            integral_cell_mono _ _ hcL (hcR1.add hcR2) hptY
        _ = (1 / 4 : ℝ) * (∫ x in euclideanCell d,
              m0 x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) + ε ^ 2 * Ifisher := by
            rw [integral_cell_add hcR1 hcR2, integral_const_mul, integral_const_mul]
    have hb_m_du : (∫ x in euclideanCell d,
        ∑ i : Fin d, m t x * partialDeriv i (u t) x * partialDeriv i uT x) ≤
        (1 / 4 : ℝ) * (∫ x in euclideanCell d,
          m t x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) + Mgrad := by
      have hptY2 : ∀ x, (∑ i : Fin d, m t x * partialDeriv i (u t) x * partialDeriv i uT x) ≤
          (1 / 4 : ℝ) * (m t x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) + m t x * Mgrad := by
        intro x
        have hmtx : 0 < m t x := hmt_pos x
        have hcoord : ∀ i : Fin d,
            m t x * partialDeriv i (u t) x * partialDeriv i uT x ≤
              (1 / 4 : ℝ) * m t x * (partialDeriv i (u t) x) ^ 2 +
                m t x * (partialDeriv i uT x) ^ 2 := fun i => by
          have hsq : 0 ≤ m t x *
              ((1 / 2 : ℝ) * partialDeriv i (u t) x - partialDeriv i uT x) ^ 2 :=
            mul_nonneg hmtx.le (sq_nonneg _)
          have hexp : m t x *
              ((1 / 2 : ℝ) * partialDeriv i (u t) x - partialDeriv i uT x) ^ 2 =
              (1 / 4 : ℝ) * m t x * (partialDeriv i (u t) x) ^ 2 +
                m t x * (partialDeriv i uT x) ^ 2 -
                m t x * partialDeriv i (u t) x * partialDeriv i uT x := by ring
          linarith
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcoord i
        have hr : (∑ i : Fin d, ((1 / 4 : ℝ) * m t x * (partialDeriv i (u t) x) ^ 2 +
            m t x * (partialDeriv i uT x) ^ 2)) =
            (1 / 4 : ℝ) * (m t x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) +
              m t x * gradSq_uT x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          dsimp [gradSq_uT]; ring
        have hg_le : m t x * gradSq_uT x ≤ m t x * Mgrad :=
          mul_le_mul_of_nonneg_left (hgradSq_uT_le x) hmtx.le
        linarith
      have hcL : Continuous (fun x =>
          ∑ i : Fin d, m t x * partialDeriv i (u t) x * partialDeriv i uT x) :=
        continuous_finsetSum _ fun i _ =>
          (hmt.continuous.mul (partialDeriv_continuous hut i)).mul
            (partialDeriv_continuous uT.smooth i)
      have hcR1 : Continuous (fun x =>
          (1 / 4 : ℝ) * (m t x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) :=
        continuous_const.mul (hmt.continuous.mul
          (continuous_finsetSum _ fun i _ => (partialDeriv_continuous hut i).pow 2))
      have hcR2 : Continuous (fun x => m t x * Mgrad) := hmt.continuous.mul continuous_const
      calc (∫ x in euclideanCell d,
            ∑ i : Fin d, m t x * partialDeriv i (u t) x * partialDeriv i uT x)
          ≤ ∫ x in euclideanCell d,
              ((1 / 4 : ℝ) * (m t x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) +
                m t x * Mgrad) :=
            integral_cell_mono _ _ hcL (hcR1.add hcR2) hptY2
        _ = (1 / 4 : ℝ) * (∫ x in euclideanCell d,
              m t x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) + Mgrad := by
            rw [integral_cell_add hcR1 hcR2, integral_const_mul, integral_mul_const,
              hmt_mass, one_mul]
    have hc_du : Continuous (fun x => ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) :=
      continuous_finsetSum _ fun i _ => (partialDeriv_continuous hut i).pow 2
    have hE_split : (∫ x in euclideanCell d, E t x) =
        (1 / 2 : ℝ) * (∫ x in euclideanCell d, m t x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) +
          (1 / 2 : ℝ) * (∫ x in euclideanCell d,
            m0 x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) +
          ∫ x in euclideanCell d, m t x * F (m t x) := by
      have hexp : (fun x => (m t x + m0 x) * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2) +
          m t x * F (m t x)) =
          fun x => ((1 / 2 : ℝ) * (m t x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) +
            (1 / 2 : ℝ) * (m0 x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) +
            m t x * F (m t x) := by ext x; ring
      have hc1 : Continuous (fun x =>
          (1 / 2 : ℝ) * (m t x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) :=
        continuous_const.mul (hmt.continuous.mul hc_du)
      have hc2 : Continuous (fun x =>
          (1 / 2 : ℝ) * (m0 x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) :=
        continuous_const.mul (m0.smooth.continuous.mul hc_du)
      have hc12' : Continuous (fun x =>
          (1 / 2 : ℝ) * (m t x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) +
            (1 / 2 : ℝ) * (m0 x * ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) :=
        hc1.add hc2
      have hc3' : Continuous (fun x => m t x * F (m t x)) := hmt.continuous.mul hFm_cont_x
      rw [hEt_eq, hexp, integral_cell_add hc12' hc3',
        integral_cell_add hc1 hc2, integral_const_mul, integral_const_mul]
    dsimp only [S]
    linarith [hE_split, hE_id, hb_F, hb_V, hb_lap_uT, hb_m0_du, hb_m_du]
  have hE_congr : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
      ((m t x + m0 x) * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2) +
        m t x * F (m t x))) =
      ∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, E t x := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT.le] at ht
    dsimp [E]; rw [hclamp_eq t ht]
  rw [hE_congr]
  have hi_E : IntervalIntegrable (fun t => ∫ x in euclideanCell d, E t x) volume 0 T :=
    intervalIntegrable_cell_slice hT.le hE_cont
  have hi_tt : IntervalIntegrable (fun t => ∫ x in euclideanCell d, timeTerm t x) volume 0 T :=
    intervalIntegrable_cell_slice hT.le htimeTerm_cont
  have hint_le : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, E t x) ≤
      ∫ t in (0 : ℝ)..T, (2 * S - 2 * ∫ x in euclideanCell d, timeTerm t x) :=
    intervalIntegral.integral_mono_on hT.le hi_E
      (intervalIntegrable_const.sub (hi_tt.const_mul 2)) hslice
  have hrhs_eval : (∫ t in (0 : ℝ)..T, (2 * S - 2 * ∫ x in euclideanCell d, timeTerm t x)) =
      2 * T * S := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hi_tt.const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, htime_zero]
    simp; ring
  calc (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, E t x)
      ≤ 2 * T * S := by linarith
    _ ≤ C := le_max_left _ _

end

end MFG.TimeDependentExistence
