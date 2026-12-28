/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The least upper bound lemma and the construction of a maximal element

Gomes and Üçer, Lemma `lub-lemma` (`main.tex` 1339-1346) and the order-theoretic part of the proof
of Theorem `maximal-u-exists`, Item (I) (`main.tex` 3260-3290).

* `runMax f n`: the running maximum `max (f 0) ... (f n)`.
* `exists_seq_sup` (**`lub-lemma`**): for a nonempty family `ℱ` of a.e.-measurable real functions on
  a finite measure space which is bounded above almost everywhere by one function, there is a
  sequence `f n ∈ ℱ` whose running maxima converge almost everywhere to a function `fs` with
  `g ≤ fs` almost everywhere for every `g ∈ ℱ`.
  The paper states the lemma without the upper bound; without it the limit `fs` can be `+∞` on a
  non-null set (for instance `ℱ = {x ↦ n | n ∈ ℕ}`), and the paper's `f*` is real valued. The
  bound is therefore an explicit hypothesis here; in the application it is a bound for the class
  `𝒮(m)`.
* `exists_max_element` (**the construction of `u*`**): from sets `𝒰 ⊆ 𝒮` of functions with
  `𝒰` closed under the maximum with an element of `𝒮` and under monotone
  almost-everywhere limits, one gets `u* ∈ 𝒰` dominating `𝒮` almost everywhere.
  Its hypotheses are closure properties of two sets of functions; they are the paper's Lemmas
  `max-of-subsolutions`, `hjb-sub-under-value` and `strong-ae-stable`, which are not proved here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.GomesUcer2026

noncomputable section

section Lub

variable {X : Type*} [MeasurableSpace X]

/-- The running maximum `max (f 0 x) ... (f n x)`. -/
def runMax (f : ℕ → X → ℝ) (n : ℕ) (x : X) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => f k x)

theorem le_runMax (f : ℕ → X → ℝ) {k n : ℕ} (h : k ≤ n) (x : X) : f k x ≤ runMax f n x :=
  Finset.le_sup' (fun k => f k x) (Finset.mem_range.2 (Nat.lt_succ_of_le h))

theorem runMax_mono (f : ℕ → X → ℝ) (x : X) : Monotone fun n => runMax f n x := by
  intro m n h
  refine Finset.sup'_le _ _ fun k hk => ?_
  exact le_runMax f (by have := Finset.mem_range.1 hk; omega) x

theorem runMax_zero (f : ℕ → X → ℝ) (x : X) : runMax f 0 x = f 0 x := by
  simp [runMax]

theorem runMax_succ (f : ℕ → X → ℝ) (n : ℕ) (x : X) :
    runMax f (n + 1) x = max (runMax f n x) (f (n + 1) x) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k hk => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hk) with h | rfl
    · exact (le_runMax f (Nat.lt_succ_iff.1 h) x).trans (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le (runMax_mono f x (Nat.le_succ n)) (le_runMax f le_rfl x)

variable {μ : Measure X} [IsFiniteMeasure μ]

/-- `g` is a finite maximum of members of `ℱ`. -/
def FinMax (ℱ : Set (X → ℝ)) (g : X → ℝ) : Prop :=
  ∃ (F : Finset (X → ℝ)) (hF : F.Nonempty), (↑F : Set (X → ℝ)) ⊆ ℱ ∧ g = F.sup' hF id

theorem FinMax.of_mem {ℱ : Set (X → ℝ)} {f : X → ℝ} (hf : f ∈ ℱ) : FinMax ℱ f :=
  ⟨{f}, Finset.singleton_nonempty f, by simpa using hf, by simp⟩

theorem FinMax.sup {ℱ : Set (X → ℝ)} {g f : X → ℝ} (hg : FinMax ℱ g) (hf : f ∈ ℱ) :
    FinMax ℱ (g ⊔ f) := by
  classical
  obtain ⟨F, hF, hsub, rfl⟩ := hg
  refine ⟨insert f F, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro h hh
    rcases Finset.mem_insert.1 hh with rfl | hh
    · exact hf
    · exact hsub hh
  · rw [Finset.sup'_insert]
    exact sup_comm _ _

theorem FinMax.aemeasurable {ℱ : Set (X → ℝ)} (hm : ∀ f ∈ ℱ, AEMeasurable f μ) {g : X → ℝ}
    (hg : FinMax ℱ g) : AEMeasurable g μ := by
  obtain ⟨F, hF, hsub, rfl⟩ := hg
  exact Finset.sup'_induction (p := fun h => AEMeasurable h μ) hF id
    (fun _ h1 _ h2 => h1.sup h2) fun f hf => hm f (hsub hf)

theorem FinMax.apply {ℱ : Set (X → ℝ)} {g : X → ℝ} (hg : FinMax ℱ g) :
    ∃ (F : Finset (X → ℝ)) (hF : F.Nonempty), (↑F : Set (X → ℝ)) ⊆ ℱ ∧
      ∀ x, g x = F.sup' hF (fun f => f x) := by
  obtain ⟨F, hF, hsub, rfl⟩ := hg
  exact ⟨F, hF, hsub, fun x => by simp [Finset.sup'_apply]⟩

/-- The `arctan`-integral used to compare functions that need not be integrable. -/
def atInt (μ : Measure X) (g : X → ℝ) : ℝ := ∫ x, Real.arctan (g x) ∂μ

theorem integrable_arctan {g : X → ℝ} (hg : AEMeasurable g μ) :
    Integrable (fun x => Real.arctan (g x)) μ := by
  refine Integrable.of_bound (C := Real.pi / 2)
    (Real.continuous_arctan.measurable.comp_aemeasurable hg).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

theorem atInt_mono {g h : X → ℝ} (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    (hgh : ∀ x, g x ≤ h x) : atInt μ g ≤ atInt μ h :=
  integral_mono (integrable_arctan hg) (integrable_arctan hh) fun x =>
    Real.arctan_strictMono.monotone (hgh x)

theorem atInt_le {g : X → ℝ} (hg : AEMeasurable g μ) : atInt μ g ≤ Real.pi / 2 * μ.real univ := by
  have h1 : atInt μ g ≤ ∫ _x, Real.pi / 2 ∂μ :=
    integral_mono (integrable_arctan hg) (integrable_const _) fun x =>
      (Real.arctan_lt_pi_div_two _).le
  simpa [mul_comm] using h1

/-- **Lemma `lub-lemma`** (`main.tex` 1339-1346), for a family bounded above almost everywhere. -/
theorem exists_seq_sup (ℱ : Set (X → ℝ)) (hne : ℱ.Nonempty)
    (hm : ∀ f ∈ ℱ, AEMeasurable f μ) (hB : ∃ B : X → ℝ, ∀ f ∈ ℱ, ∀ᵐ x ∂μ, f x ≤ B x) :
    ∃ (f : ℕ → X → ℝ) (fs : X → ℝ), (∀ n, f n ∈ ℱ) ∧ AEMeasurable fs μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => runMax f n x) atTop (𝓝 (fs x))) ∧
      ∀ g ∈ ℱ, ∀ᵐ x ∂μ, g x ≤ fs x := by
  classical
  obtain ⟨B, hB⟩ := hB
  obtain ⟨f0, hf0⟩ := hne
  -- the supremum of the `arctan`-integrals of the finite maxima
  set A : Set ℝ := atInt μ '' {g | FinMax ℱ g} with hA
  have hAne : A.Nonempty := ⟨atInt μ f0, f0, FinMax.of_mem hf0, rfl⟩
  have hAbdd : BddAbove A := by
    refine ⟨Real.pi / 2 * μ.real univ, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact atInt_le (hg.aemeasurable hm)
  set s := sSup A with hs
  have hle : ∀ g, FinMax ℱ g → atInt μ g ≤ s := fun g hg => le_csSup hAbdd ⟨g, hg, rfl⟩
  have hex : ∀ n : ℕ, ∃ g, FinMax ℱ g ∧ s - 1 / ((n : ℝ) + 1) < atInt μ g := by
    intro n
    have : s - 1 / ((n : ℝ) + 1) < s := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hAne this
    exact ⟨g, hg, hlt⟩
  choose g hg hgs using hex
  have hF : ∀ n, ∃ (F : Finset (X → ℝ)) (hF : F.Nonempty), (↑F : Set (X → ℝ)) ⊆ ℱ ∧
      ∀ x, g n x = F.sup' hF (fun f => f x) := fun n => (hg n).apply
  choose F hFne hFsub hFeq using hF
  -- a countable family of members of `ℱ` which carries all `g n`
  set G : Set (X → ℝ) := ⋃ n, (↑(F n) : Set (X → ℝ)) with hG
  have hGc : G.Countable := Set.countable_iUnion fun n => (F n).countable_toSet
  have hGsub : G ⊆ ℱ := Set.iUnion_subset fun n => hFsub n
  obtain ⟨f1, hf1⟩ := hFne 0
  have hGne : G.Nonempty := ⟨f1, Set.mem_iUnion.2 ⟨0, hf1⟩⟩
  obtain ⟨f, hf⟩ := hGc.exists_eq_range hGne
  have hfG : ∀ n, f n ∈ ℱ := fun n => hGsub (hf ▸ ⟨n, rfl⟩)
  have hMfin : ∀ N, FinMax ℱ (fun x => runMax f N x) := by
    intro N
    induction N with
    | zero =>
      have := FinMax.of_mem (hfG 0)
      convert this using 1
      funext x
      exact runMax_zero f x
    | succ N ih =>
      have := ih.sup (hfG (N + 1))
      convert this using 1
      funext x
      simp [runMax_succ]
  have hMmeas : ∀ N, AEMeasurable (fun x => runMax f N x) μ := fun N => (hMfin N).aemeasurable hm
  -- each `g n` lies below some running maximum
  have hgM : ∀ n, ∃ N, ∀ x, g n x ≤ runMax f N x := by
    intro n
    have hmem : ∀ h ∈ F n, ∃ i, f i = h := by
      intro h hh
      have : h ∈ G := Set.mem_iUnion.2 ⟨n, hh⟩
      rw [hf] at this
      exact this
    choose idx hidx using hmem
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range
      (((F n).attach).image (fun h : {h // h ∈ F n} => idx h.1 h.2))
    refine ⟨N, fun x => ?_⟩
    rw [hFeq n x]
    refine Finset.sup'_le _ _ fun h hh => ?_
    have hi : idx h hh ∈ Finset.range N :=
      hN (Finset.mem_image.2 ⟨⟨h, hh⟩, Finset.mem_attach _ _, rfl⟩)
    have := le_runMax f (Finset.mem_range.1 hi).le x
    rwa [hidx h hh] at this
  -- the `arctan`-integrals of the running maxima increase to `s`
  have hM_le : ∀ N, atInt μ (fun x => runMax f N x) ≤ s := fun N => hle _ (hMfin N)
  have hM_mono : Monotone fun N => atInt μ (fun x => runMax f N x) := fun N N' h =>
    atInt_mono (hMmeas N) (hMmeas N') fun x => runMax_mono f x h
  have hM_tend : Tendsto (fun N => atInt μ (fun x => runMax f N x)) atTop (𝓝 s) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun N =>
      lt_of_le_of_lt (hM_le N) ha⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < s - a by linarith)
    obtain ⟨N, hN⟩ := hgM n
    refine eventually_atTop.2 ⟨N, fun N' hN' => ?_⟩
    have h1 : atInt μ (g n) ≤ atInt μ (fun x => runMax f N x) :=
      atInt_mono ((hg n).aemeasurable hm) (hMmeas N) hN
    have h2 := hM_mono hN'
    have := hgs n
    linarith
  -- the a.e. limit
  have hbdd : ∀ᵐ x ∂μ, ∀ N, runMax f N x ≤ B x := by
    rw [ae_all_iff]
    intro N
    have : ∀ k, ∀ᵐ x ∂μ, f k x ≤ B x := fun k => hB _ (hfG k)
    have h2 : ∀ᵐ x ∂μ, ∀ k, f k x ≤ B x := ae_all_iff.2 this
    filter_upwards [h2] with x hx
    exact Finset.sup'_le _ _ fun k _ => hx k
  set fs : X → ℝ := fun x => ⨆ N, runMax f N x with hfs
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun N => runMax f N x) atTop (𝓝 (fs x)) := by
    filter_upwards [hbdd] with x hx
    exact tendsto_atTop_ciSup (runMax_mono f x) ⟨B x, by rintro _ ⟨N, rfl⟩; exact hx N⟩
  have hfsm : AEMeasurable fs μ :=
    aemeasurable_of_tendsto_metrizable_ae' hMmeas hlim
  -- `∫ arctan fs = s`
  have hlimInt : ∀ (φ : ℕ → X → ℝ) (ψ : X → ℝ), (∀ N, AEMeasurable (φ N) μ) →
      (∀ᵐ x ∂μ, Tendsto (fun N => φ N x) atTop (𝓝 (ψ x))) →
      Tendsto (fun N => atInt μ (φ N)) atTop (𝓝 (atInt μ ψ)) := by
    intro φ ψ hφ hψ
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.pi / 2) ?_
      (integrable_const _) ?_ ?_
    · intro N
      exact (Real.continuous_arctan.measurable.comp_aemeasurable (hφ N)).aestronglyMeasurable
    · intro N
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    · filter_upwards [hψ] with x hx
      exact (Real.continuous_arctan.tendsto _).comp hx
  have hfs_s : atInt μ fs = s :=
    tendsto_nhds_unique (hlimInt (fun N x => runMax f N x) fs hMmeas hlim) hM_tend
  refine ⟨f, fs, hfG, hfsm, hlim, fun g' hg' => ?_⟩
  have hg'm := hm g' hg'
  have hsup : Tendsto (fun N => atInt μ (fun x => runMax f N x ⊔ g' x)) atTop
      (𝓝 (atInt μ (fun x => fs x ⊔ g' x))) :=
    hlimInt (fun N x => runMax f N x ⊔ g' x) (fun x => fs x ⊔ g' x)
      (fun N => (hMmeas N).sup hg'm)
      (by filter_upwards [hlim] with x hx using hx.max tendsto_const_nhds)
  have hle2 : atInt μ (fun x => fs x ⊔ g' x) ≤ s :=
    le_of_tendsto' hsup fun N => hle _ ((hMfin N).sup hg')
  have hint1 := integrable_arctan hfsm
  have hint2 : Integrable (fun x => Real.arctan (fs x ⊔ g' x)) μ :=
    integrable_arctan (hfsm.sup hg'm)
  have hnn : 0 ≤ᵐ[μ] fun x => Real.arctan (fs x ⊔ g' x) - Real.arctan (fs x) :=
    Eventually.of_forall fun x => sub_nonneg.2
      (Real.arctan_strictMono.monotone (le_sup_left : fs x ≤ fs x ⊔ g' x))
  have hzero : ∫ x, (Real.arctan (fs x ⊔ g' x) - Real.arctan (fs x)) ∂μ = 0 := by
    rw [integral_sub hint2 hint1]
    have h1 : atInt μ (fun x => fs x ⊔ g' x) = ∫ x, Real.arctan (fs x ⊔ g' x) ∂μ := rfl
    have h2 : atInt μ fs = ∫ x, Real.arctan (fs x) ∂μ := rfl
    have h3 : 0 ≤ ∫ x, (Real.arctan (fs x ⊔ g' x) - Real.arctan (fs x)) ∂μ :=
      integral_nonneg_of_ae hnn
    rw [integral_sub hint2 hint1] at h3
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (hint2.sub hint1)).1 hzero
  filter_upwards [hae] with x hx
  have hx' : Real.arctan (fs x ⊔ g' x) = Real.arctan (fs x) := by
    simpa [sub_eq_zero] using hx
  have := Real.arctan_injective hx'
  exact le_sup_right.trans this.le

/-- **The construction of `u*`** (`main.tex` 3260-3290). Let `𝒰 ⊆ 𝒮` be sets of real functions
such that `𝒰` is nonempty, the members of `𝒮` are a.e. measurable and a.e. bounded above by one
function, `𝒰` is closed under `u ⊔ s` for `u ∈ 𝒰`, `s ∈ 𝒮`, and `𝒰` is
closed under limits, almost everywhere and with real values, of monotone sequences. Then some
`u* ∈ 𝒰` dominates every member of `𝒮` almost everywhere.

The paper's argument: `lub-lemma` for `𝒮`, then `v_n = max(u₀, u₁, …, u_n) ∈ 𝒰` increases to
`u*`. Closure of `𝒮` under `⊔` is not needed here; the paper uses it only to see `v_n ∈ 𝒮`. -/
theorem exists_max_element (U S : Set (X → ℝ)) (hUS : U ⊆ S) (hne : U.Nonempty)
    (hm : ∀ s ∈ S, AEMeasurable s μ) (hB : ∃ B : X → ℝ, ∀ s ∈ S, ∀ᵐ x ∂μ, s x ≤ B x)
    (hUmax : ∀ u ∈ U, ∀ s ∈ S, u ⊔ s ∈ U)
    (hUlim : ∀ (v : ℕ → X → ℝ) (w : X → ℝ), (∀ n, v n ∈ U) →
      (∀ x, Monotone fun n => v n x) →
      (∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (w x))) → w ∈ U) :
    ∃ ustar ∈ U, ∀ s ∈ S, ∀ᵐ x ∂μ, s x ≤ ustar x := by
  obtain ⟨u0, hu0⟩ := hne
  obtain ⟨f, fs, hfS, -, hlim, hdom⟩ := exists_seq_sup S ⟨u0, hUS hu0⟩ hm hB
  -- `v n = u₀ ⊔ f 0 ⊔ ⋯ ⊔ f n`
  set v : ℕ → X → ℝ := fun n x => max (u0 x) (runMax f n x) with hv
  have hvU : ∀ n, v n ∈ U := by
    intro n
    induction n with
    | zero =>
      have := hUmax u0 hu0 (f 0) (hfS 0)
      convert this using 1
      funext x
      simp [hv, runMax_zero]
    | succ n ih =>
      have := hUmax _ ih (f (n + 1)) (hfS (n + 1))
      convert this using 1
      funext x
      simp [hv, runMax_succ, max_assoc]
  have hvmono : ∀ x, Monotone fun n => v n x := fun x m n h =>
    max_le_max le_rfl (runMax_mono f x h)
  set w : X → ℝ := fun x => max (u0 x) (fs x) with hw
  have hwU : w ∈ U := hUlim v w hvU hvmono (by
    filter_upwards [hlim] with x hx
    exact (tendsto_const_nhds.max hx))
  refine ⟨w, hwU, fun s hs => ?_⟩
  filter_upwards [hdom s hs] with x hx
  exact hx.trans (le_max_right _ _)

end Lub

end

end Papers.GomesUcer2026
