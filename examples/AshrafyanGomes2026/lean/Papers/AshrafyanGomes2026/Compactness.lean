/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.BDCompact
import Papers.AshrafyanGomes2026.BDNorm
import Papers.AshrafyanGomes2026.Poincare

/-!
# Compactness in `W^{1,1}` from bounds on `TD²`

The common core of Propositions 4.4 and 5.2 (lines 1000–1015 and 1263–1283 of
`main_lipschitz_final.tex`). A sequence `ψₙ` of `W^{1,1}(Ω)` with differences in `W^{1,1}_0(Ω)`,
bounded gradients in `L¹` and `|TD²ψₙ|(Ω)` bounded, has a subsequence converging in `W^{1,1}(Ω)`:
by equation (4.12) the fields `D^⊥ψₙ` are bounded in `BD(Ω)`, the compact embedding makes `Dψₙ`
converge in `L¹`, and Poincaré's inequality does the same for `ψₙ`.
-/

noncomputable section

namespace CrowdCollision

namespace Coerc

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {Ω : Set (ℝ × ℝ)}

theorem norm_toL1_eq_integral {μ : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hf : Integrable f μ) :
    ‖hf.toL1 f‖ = ∫ a, |f a| ∂μ := by
  rw [Integrable.norm_toL1_eq_lintegral_enorm f hf,
    ← integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

/-- A sequence of `L¹(Ω)` that is Cauchy for the `L¹` norm has an `L¹` limit. -/
theorem exists_l1_limit {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ n, IntegrableOn (f n) Ω)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∫ p in Ω, |f m p - f n p| < ε) :
    ∃ F, IntegrableOn F Ω ∧ Tendsto (fun n => ∫ p in Ω, |f n p - F p|) atTop (𝓝 0) := by
  let g : ℕ → Lp ℝ 1 (volume.restrict Ω) := fun n => (hf n).toL1 (f n)
  have hcs : CauchySeq g := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsub : Integrable (f m - f n) (volume.restrict Ω) := Integrable.sub (hf m) (hf n)
    have : g m - g n = hsub.toL1 (f m - f n) :=
      (Integrable.toL1_sub (f m) (f n) (hf m) (hf n)).symm
    rw [this, norm_toL1_eq_integral]
    exact hN m hm n hn
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcs
  have hFi : IntegrableOn (F : ℝ × ℝ → ℝ) Ω := L1.integrable_coeFn F
  refine ⟨F, hFi, ?_⟩
  have hd : ∀ n, dist (g n) F = ∫ p in Ω, |f n p - F p| := fun n => by
    rw [dist_eq_norm]
    have hFi' : Integrable (F : ℝ × ℝ → ℝ) (volume.restrict Ω) := hFi
    have hfn : Integrable (f n) (volume.restrict Ω) := hf n
    have hsub : Integrable (f n - (F : ℝ × ℝ → ℝ)) (volume.restrict Ω) := Integrable.sub hfn hFi'
    have : g n - F = hsub.toL1 (f n - (F : ℝ × ℝ → ℝ)) := by
      calc g n - F = hfn.toL1 (f n) - hFi'.toL1 F := by
            rw [Integrable.toL1_coeFn]
        _ = hsub.toL1 (f n - (F : ℝ × ℝ → ℝ)) := (Integrable.toL1_sub _ _ _ _).symm
    rw [this, norm_toL1_eq_integral]
    rfl
  rw [tendsto_iff_dist_tendsto_zero] at hF
  simpa only [hd] using hF

/-- **Compactness** in `W^{1,1}(Ω)`: see the module docstring. -/
theorem compactness_W11 (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {ψs : ℕ → ℝ × ℝ → ℝ}
    (hdiff : ∀ n m, MemW110 Ω (fun p => ψs n p - ψs m p))
    (hψ : ∀ n, IntegrableOn (ψs n) Ω) {M : ENNReal} (hM : M < ⊤)
    (hT : ∀ n, TD2Variation Ω (ψs n) ≤ M) {C : ℝ}
    (hg : ∀ n, ∃ g₁ g₂, IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧ HasWeakGrad Ω (ψs n) g₁ g₂ ∧
      ∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ψ, TendstoW11 Ω (fun n => ψs (φ n)) ψ := by
  choose g₁ g₂ i₁ i₂ hw hC using hg
  -- the fields `D^⊥ψₙ = (g₂ₙ, -g₁ₙ)` are bounded in BD
  have hbd : ∀ n, bdNorm Ω (g₂ n) (fun p => -g₁ n p) ≤
      ENNReal.ofReal C + ENNReal.ofReal (1 / √2) * M := fun n => by
    rw [(bdNorm_perpGrad hΩ (hψ n) (i₁ n) (i₂ n) (hw n)).2]
    exact add_le_add (ENNReal.ofReal_le_ofReal (hC n)) (by gcongr; exact hT n)
  have hCtop : ENNReal.ofReal C + ENNReal.ofReal (1 / √2) * M < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM⟩
  obtain ⟨φ, hφ, v₁, v₂, iv₁, iv₂, hlim⟩ :=
    bd_compact_plane hΩ hb hL (fun n => i₂ n) (fun n => (i₁ n).neg) hCtop hbd
  -- the gradients converge in `L¹`
  have hI : ∀ k, IntegrableOn (fun p => √((g₂ (φ k) p - v₁ p) ^ 2 +
      (-g₁ (φ k) p - v₂ p) ^ 2)) Ω := fun k =>
    integrableOn_sqrt ((i₂ (φ k)).sub iv₁) ((i₁ (φ k)).neg.sub iv₂)
  have hlim' : Tendsto (fun k => ∫ p in Ω, √((g₂ (φ k) p - v₁ p) ^ 2 +
      (-g₁ (φ k) p - v₂ p) ^ 2)) atTop (𝓝 0) := hlim
  have hE₁ : Tendsto (fun k => ∫ p in Ω, |g₁ (φ k) p - (-v₂ p)|) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg fun p => abs_nonneg _) (fun k => ?_) hlim'
    refine integral_mono_of_nonneg (Eventually.of_forall fun p => abs_nonneg _) (hI k)
      (Eventually.of_forall fun p => ?_)
    have : |g₁ (φ k) p - -v₂ p| = |-g₁ (φ k) p - v₂ p| := by
      rw [← abs_neg]; ring_nf
    change |g₁ (φ k) p - -v₂ p| ≤ _
    rw [this]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (g₂ (φ k) p - v₁ p)])
  have hE₂ : Tendsto (fun k => ∫ p in Ω, |g₂ (φ k) p - v₁ p|) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg fun p => abs_nonneg _) (fun k => ?_) hlim'
    refine integral_mono_of_nonneg (Eventually.of_forall fun p => abs_nonneg _) (hI k)
      (Eventually.of_forall fun p => ?_)
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (-g₁ (φ k) p - v₂ p)])
  -- Poincaré's inequality makes `ψₙ` Cauchy in `L¹`
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℝ × ℝ)
  have hR' : ∀ p ∈ Ω, |p.1| ≤ |R| := fun p hp => by
    have := mem_closedBall_zero_iff.1 (hR hp)
    exact (norm_fst_le p).trans (this.trans (le_abs_self R))
  have hpoin : ∀ k l, ∫ p in Ω, |ψs (φ k) p - ψs (φ l) p| ≤
      2 * |R| * ((∫ p in Ω, |g₁ (φ k) p - -v₂ p|) + ∫ p in Ω, |g₁ (φ l) p - -v₂ p|) := by
    intro k l
    have hgw := Relaxed.hasWeakGrad_sub (hψ (φ k)) (hψ (φ l)) (i₁ (φ k)) (i₂ (φ k))
      (i₁ (φ l)) (i₂ (φ l)) (hw (φ k)) (hw (φ l))
    have hs1 : IntegrableOn (fun p => g₁ (φ k) p - g₁ (φ l) p) Ω := (i₁ (φ k)).sub (i₁ (φ l))
    have hs2 : IntegrableOn (fun p => g₂ (φ k) p - g₂ (φ l) p) Ω := (i₂ (φ k)).sub (i₂ (φ l))
    refine (poincare_W110 hΩ (abs_nonneg R) hR' (hdiff (φ k) (φ l)) hs1 hs2 hgw).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ha : IntegrableOn (fun p => |g₁ (φ k) p - -v₂ p|) Ω := ((i₁ (φ k)).sub iv₂.neg).abs
    have hb' : IntegrableOn (fun p => |g₁ (φ l) p - -v₂ p|) Ω := ((i₁ (φ l)).sub iv₂.neg).abs
    calc ∫ p in Ω, |g₁ (φ k) p - g₁ (φ l) p|
        ≤ ∫ p in Ω, (|g₁ (φ k) p - -v₂ p| + |g₁ (φ l) p - -v₂ p|) := by
          refine integral_mono hs1.abs (ha.add hb') fun p => ?_
          calc |g₁ (φ k) p - g₁ (φ l) p| =
              |(g₁ (φ k) p - -v₂ p) - (g₁ (φ l) p - -v₂ p)| := by ring_nf
            _ ≤ |g₁ (φ k) p - -v₂ p| + |g₁ (φ l) p - -v₂ p| := abs_sub _ _
      _ = _ := integral_add ha hb'
  have hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∫ p in Ω, |ψs (φ m) p - ψs (φ n) p| < ε := by
    intro ε hε
    have hδ : 0 < ε / (4 * |R| + 1) := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hE₁) _ hδ
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hN m hm
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1 h2
    refine (hpoin m n).trans_lt ?_
    have h3 : (∫ p in Ω, |g₁ (φ m) p - -v₂ p|) + ∫ p in Ω, |g₁ (φ n) p - -v₂ p| <
        2 * (ε / (4 * |R| + 1)) := by linarith
    calc 2 * |R| * ((∫ p in Ω, |g₁ (φ m) p - -v₂ p|) + ∫ p in Ω, |g₁ (φ n) p - -v₂ p|)
        ≤ 2 * |R| * (2 * (ε / (4 * |R| + 1))) :=
          mul_le_mul_of_nonneg_left h3.le (by positivity)
      _ < ε := by
          rw [show 2 * |R| * (2 * (ε / (4 * |R| + 1))) = (4 * |R|) / (4 * |R| + 1) * ε by
            field_simp; ring]
          have : 4 * |R| / (4 * |R| + 1) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          nlinarith
  obtain ⟨F, hFi, hF⟩ := exists_l1_limit (fun k => hψ (φ k)) hcauchy
  -- the limit has weak gradient `(-v₂, v₁)`
  have hFw : HasWeakGrad Ω F (fun p => -v₂ p) v₁ := by
    intro χ hχ
    have hdχ := Relaxed.isTestFn_dx hχ
    have hdyχ := Relaxed.isTestFn_dy hχ
    obtain ⟨Cχ, hCχ⟩ := Relaxed.tf_bounded hχ
    obtain ⟨Cx, hCx⟩ := Relaxed.tf_bounded hdχ
    obtain ⟨Cy, hCy⟩ := Relaxed.tf_bounded hdyχ
    have t1 := Relaxed.tendsto_integral_mul hFi (fun k => hψ (φ k)) hF
      hdχ.1.continuous.aestronglyMeasurable hCx
    have t2 := Relaxed.tendsto_integral_mul hFi (fun k => hψ (φ k)) hF
      hdyχ.1.continuous.aestronglyMeasurable hCy
    have s1 := Relaxed.tendsto_integral_mul iv₂.neg (fun k => i₁ (φ k))
      (by simpa [sub_neg_eq_add, add_comm] using hE₁) hχ.1.continuous.aestronglyMeasurable hCχ
    have s2 := Relaxed.tendsto_integral_mul iv₁ (fun k => i₂ (φ k)) hE₂
      hχ.1.continuous.aestronglyMeasurable hCχ
    have e1 : (fun k => ∫ p in Ω, ψs (φ k) p * dx χ p) =
        fun k => -∫ p in Ω, g₁ (φ k) p * χ p := funext fun k => (hw (φ k) χ hχ).1
    have e2 : (fun k => ∫ p in Ω, ψs (φ k) p * dy χ p) =
        fun k => -∫ p in Ω, g₂ (φ k) p * χ p := funext fun k => (hw (φ k) χ hχ).2
    rw [e1] at t1
    rw [e2] at t2
    exact ⟨tendsto_nhds_unique t1 s1.neg, tendsto_nhds_unique t2 s2.neg⟩
  refine ⟨φ, hφ, F, fun k => g₁ (φ k), fun k => g₂ (φ k), fun p => -v₂ p, v₁,
    ⟨hFi, iv₂.neg, iv₁, hFw⟩, fun k => ⟨hψ (φ k), i₁ (φ k), i₂ (φ k), hw (φ k)⟩, ?_⟩
  have hsum : ∀ k, ∫ p in Ω, (|ψs (φ k) p - F p| + |g₁ (φ k) p - -v₂ p| + |g₂ (φ k) p - v₁ p|) =
      (∫ p in Ω, |ψs (φ k) p - F p|) + (∫ p in Ω, |g₁ (φ k) p - -v₂ p|) +
        ∫ p in Ω, |g₂ (φ k) p - v₁ p| := fun k => by
    have a1 : IntegrableOn (fun p => |ψs (φ k) p - F p|) Ω := ((hψ (φ k)).sub hFi).abs
    have a2 : IntegrableOn (fun p => |g₁ (φ k) p - -v₂ p|) Ω := ((i₁ (φ k)).sub iv₂.neg).abs
    have a3 : IntegrableOn (fun p => |g₂ (φ k) p - v₁ p|) Ω := ((i₂ (φ k)).sub iv₁).abs
    have a12 : IntegrableOn (fun p => |ψs (φ k) p - F p| + |g₁ (φ k) p - -v₂ p|) Ω := a1.add a2
    rw [integral_add a12 a3, integral_add a1 a2]
  simp only [hsum]
  simpa using (hF.add hE₁).add hE₂

end Coerc

end CrowdCollision
