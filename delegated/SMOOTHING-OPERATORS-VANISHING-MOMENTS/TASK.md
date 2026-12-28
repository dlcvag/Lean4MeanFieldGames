# SMOOTHING-OPERATORS-VANISHING-MOMENTS: smoothing operators with vanishing moments and their Hölder estimates

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/SMOOTHING-OPERATORS-VANISHING-MOMENTS`. If it doesn't, stop and say so.**

## Prerequisites

This task builds on `HOLDER-CK-SPACES`, which must be on `main` in your clone: check that `lean/AnalysisBase/Holder/CkSpace.lean` exists. If it doesn't, stop and say so.

This task builds on `PHO-TAYLOR-REMAINDER`, which must be on `main` in your clone: check that `lean/AnalysisBase/Holder/TaylorJets.lean` exists. If it doesn't, stop and say so.

This task builds on `HOLDER-INTERPOLATION-HIGHER-ORDER`, which must be on `main` in your clone: check that `lean/AnalysisBase/Holder/HolderInterpolation.lean` exists. If it doesn't, stop and say so.

This task builds on `MULTI-INDEX-TAYLOR`, which must be on `main` in your clone: check that `lean/AnalysisBase/Holder/MultiIndexTaylor.lean` exists. If it doesn't, stop and say so.

The names below from the last two are those of the delegated work before it landed: if one is missing, find its current name with `python3 tools/mfg.py search`.

## Goal

Read first, with `python3 tools/mfg.py outline`:

- `lean/AnalysisBase/Holder/CkSpace.lean`: `MemCkHolder` (fields `contDiff`, `bounded`, `holder`), `MemCkHolder.of_bounds`, `holderWith_iteratedFDeriv_of_lt`, the Banach space `CkHolderSpace k α E F` with the Evans §5.1 sum norm `∑_{m ≤ k} ‖D^m f‖_∞ + [D^k f]_α` (`CkHolderSpace.norm_def`), `toBCF`, `norm_toBCF_le`, `valueCLM`, `iteratedFDerivBCF`, `norm_iteratedFDeriv_le`, `nnHolderNorm_iteratedFDeriv_le`, `ofBounds`, `norm_ofBounds_le`, and the inclusion `embedOfLe (hjk : j ≤ k) (hβ : β ≤ 1) (hba : j = k → β ≤ α)` with `norm_embedOfLe_le`.
- `lean/AnalysisBase/Holder/HolderInterpolation.lean`: `topSeminorm`, `topSeminorm_one_eq_succ_zero`, `CkHolderSpace.embedOfLt`, and above all `nnHolderNorm_iteratedFDeriv_le_rpow` (`[D^k f]_β ≤ 2^{1−β} ‖D^k f‖_∞^{1−β} ‖D^{k+1} f‖_∞^β`), `topSeminorm_le_adjacent_sup` and `norm_interpolation`.
- `lean/AnalysisBase/Holder/TaylorJets.lean`: `taylorPoly`, `taylorPoly_add`, `norm_sub_taylorPoly_le_of_holder` (Hölder remainder, order `k ≥ 1`) and `norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le` (remainder from a bound on `D^{k+1}`); take `U = Set.univ`.
- `lean/AnalysisBase/Holder/MultiIndexTaylor.lean`: `multiIndexDeriv`, `taylorPoly_add_eq_sum_multiIndexDeriv` (the Taylor polynomial as `∑_{|α| ≤ k} (α!)⁻¹ (∏ⱼ vⱼ^{αⱼ}) ∂^α u(x)`) and `iteratedFDeriv_diag_eq_sum_multiIndexDeriv`.
- `lean/AnalysisBase/Lp/Mollification.lean` and `Lp/MollifierSequence.lean`: the library's mollifiers are nonnegative, so they have vanishing moments of order 1 only (by symmetry). That is why this task exists.

**Setting.** `E = EuclideanSpace ℝ (Fin n)` with `volume`, values in `F` with `[NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]` (completeness is genuinely needed: the Bochner integral of an `F`-valued function is `0` otherwise). Kernels are real valued, smooth and compactly supported, not Schwartz: Mathlib's convolution calculus (`HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.hasFDerivAt_convolution_left`) is stated for compact support, and compact support is all a Nash–Moser scheme uses. Say so in the proposal; Schwartz kernels are optional item 4(c). Write orders as pairs `(k, α)` with `k : ℕ`, `α : ℝ≥0`, `α ≤ 1`, as `CkHolderSpace` does, and compare them through `(k : ℝ) + α`. All constants depend only on `n`, the kernel, the orders and `N`, and are quantified **before** `θ` and `u`.

New definitions (all in `namespace AnalysisBase.Holder`; names are suggestions, but keep them specific):

```lean
/-- A smoothing kernel of order `N`: smooth, compactly supported, of integral one, with vanishing
moments of every order `1 ≤ |α| ≤ N`. -/
structure IsSmoothingKernel {n : ℕ} (N : ℕ) (χ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  hasCompactSupport : HasCompactSupport χ
  integral_eq_one : ∫ x, χ x = 1
  moment_eq_zero : ∀ α : Fin n →₀ ℕ, 1 ≤ α.degree → α.degree ≤ N →
    ∫ x, (∏ j : Fin n, x j ^ α j) * χ x = 0

/-- `S_θ u = u ⋆ θⁿ χ(θ ·)`. -/
noncomputable def smoothingOperator {n : ℕ} (χ : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → F) : EuclideanSpace ℝ (Fin n) → F :=
  (fun y => θ ^ n * χ (θ • y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
```

The moments are genuine integrals: the integrands are continuous with compact support (`Continuous.integrable_of_hasCompactSupport`), so no statement is vacuous. Results, in this order, in two files, namespace `AnalysisBase.Holder`.

### In `lean/AnalysisBase/Holder/SmoothingKernel.lean` (imports `Mathlib` only, or `MultiIndexTaylor` if you put the moment lemma of 2(b) here)

1. **Kernels.**
   (a) **Existence.** `∀ n N, ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ, IsSmoothingKernel N χ`. Route: take `φ = (ContDiffBump at 0).normed volume` (`ContDiffBump.normed`, `contDiff_normed`, `hasCompactSupport_normed`, `integral_normed`), its dilates `φ_λ(x) = λ^{−n} φ(x/λ)` for `λ = 1, …, N + 1`, and `χ = ∑ᵢ cᵢ φ_{λᵢ}`. By `MeasureTheory.Measure.integral_comp_smul_of_nonneg` (or `integral_comp_inv_smul_of_nonneg`) and `finrank_euclideanSpace_fin`, `∫ x^α φ_λ = λ^{|α|} ∫ x^α φ`, so the conditions reduce to the one-variable system `∑ᵢ cᵢ λᵢ^d = 1` if `d = 0` and `0` for `1 ≤ d ≤ N`, whatever the moments of `φ` are. It is solvable because the nodes are distinct: take `cᵢ = (Lagrange.basis s v i).eval 0` and use `Lagrange.eq_interpolate` on `X^d`, or the invertibility of the Vandermonde matrix (`Matrix.det_vandermonde_ne_zero_iff`). No product over coordinates is needed.
   (b) **Scaling.** For `0 < θ`, `IsSmoothingKernel N χ → IsSmoothingKernel N (fun y => θ ^ n * χ (θ • y))`, with `∫ |θⁿ χ(θ·)| = ∫ |χ|` and `tsupport (θⁿ χ(θ·)) ⊆ θ⁻¹ • tsupport χ`. The proofs below use it constantly.
   (c) **A kernel of order `N ≥ 2` takes negative values.** `0 < n → 2 ≤ N → IsSmoothingKernel N χ → ∃ x, χ x < 0`. Proof: the moments `α = 2 • single i 1` give `∫ ‖x‖² χ = 0` (`EuclideanSpace.norm_eq`); if `χ ≥ 0`, then `x ↦ ‖x‖² χ x` is a continuous nonnegative compactly supported function with integral `0`, hence `0` everywhere (`Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`), so `χ = 0` off the origin, hence everywhere by continuity (here `0 < n`), contradicting `∫ χ = 1`. **`0 < n` is necessary**: for `n = 0`, `χ = 1` is a nonnegative kernel of every order (the space is a point of mass one and there is no `α` with `1 ≤ |α|`). Say so in the proposal.
   (d) **Order one is attained by nonnegative kernels.** `∃ χ, IsSmoothingKernel 1 χ ∧ ∀ x, 0 ≤ χ x`, from the centred bump (`ContDiffBump.nonneg_normed`, `ContDiffBump.normed_neg` and the change of variables `x ↦ −x`). Together with (c) this shows that order one is exactly what nonnegative mollifiers give.

### In `lean/AnalysisBase/Holder/SmoothingOperator.lean` (imports `SmoothingKernel`, `CkSpace`, `TaylorJets`, `HolderInterpolation`, `MultiIndexTaylor`)

2. **The operator.**
   (a) **Integral forms.** `smoothingOperator χ θ u x = ∫ y, (θ ^ n * χ (θ • y)) • u (x - y)` (`MeasureTheory.convolution_def`), and for `0 < θ`, `= ∫ z, χ z • u (x - θ⁻¹ • z)`.
   (b) **Moments kill Taylor polynomials** (may be `private`). For `IsSmoothingKernel N χ`, `u` of class `C^N` at `x` and any `c : ℝ`: `∫ y, χ y • taylorPoly N u x (x + c • y) = u x`. Expand with `taylorPoly_add_eq_sum_multiIndexDeriv`: the `α = 0` term gives `u x · ∫ χ = u x`, and each term with `1 ≤ |α| ≤ N` carries `c^{|α|} ∫ (∏ yⱼ^{αⱼ}) χ(y) dy = 0`. Apply it with `u` replaced by `D^m u`, which is valued in continuous multilinear maps (a complete space).
   (c) **Derivatives commute with `S_θ`** (public: later tasks need it). For `u` of class `C^k` with `D^m u` bounded for `m ≤ k` and `0 < θ`: `iteratedFDeriv ℝ m (smoothingOperator χ θ u) x = smoothingOperator χ θ (iteratedFDeriv ℝ m u) x` for `m ≤ k`. The derivative falls on the bounded factor here, so Mathlib's `HasCompactSupport.hasFDerivAt_convolution_right` (compact support on the differentiated factor) doesn't apply: differentiate `∫ z, χ z • u (x − θ⁻¹ • z)` under the integral with `hasFDerivAt_integral_of_dominated_of_fderiv_le`, dominated by `‖D u‖_∞ |χ|`, and induct on `m`.
   (d) **Smoothing and the bundled operator.** For `ContDiff ℝ ∞ χ`, `HasCompactSupport χ`, `0 < θ` and `u : E →ᵇ F`: `smoothingOperator χ θ u` is `ContDiff ℝ ∞` with every derivative bounded, `‖D^m S_θ u‖_∞ ≤ (∫ ‖D^m(θⁿχ(θ·))‖) ‖u‖_∞` (derivatives on the kernel: `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.hasFDerivAt_convolution_left`), hence `MemCkHolder j β (smoothingOperator χ θ u)` for every `j` and every `β ≤ 1` (`holderWith_iteratedFDeriv_of_lt`). Package it:

      ```lean
      noncomputable def smoothingCLM {n : ℕ} {χ : EuclideanSpace ℝ (Fin n) → ℝ}
          (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {θ : ℝ} (hθ : 0 < θ)
          (j : ℕ) {β : ℝ≥0} (hβ : β ≤ 1) :
          (EuclideanSpace ℝ (Fin n) →ᵇ F) →L[ℝ] CkHolderSpace j β (EuclideanSpace ℝ (Fin n)) F
      ```

      with `@[simp] smoothingCLM_apply : smoothingCLM hχ hχc hθ j hβ u x = smoothingOperator χ θ u x` (`LinearMap.mkContinuous`). Below, for `u : CkHolderSpace k α E F`, `S_θ u` means `smoothingCLM hχ hχc hθ j hβ u.toBCF` at the order `(j, β)` named.
3. **The estimates.** Write `a = k + α` and `b = j + β`.
   (a) **Uniform bound, explicit constant.** For `ContDiff ℝ ∞ χ`, `HasCompactSupport χ`, `0 < θ`, `α ≤ 1` and `u : CkHolderSpace k α E F`: `‖S_θ u‖_{k,α} ≤ (∫ x, |χ x|) * ‖u‖`. By 2(c), `D^m S_θ u = S_θ D^m u`, and each term of the norm (the sup norms and the Hölder seminorm) is multiplied by at most `‖θⁿχ(θ·)‖_{L¹} = ‖χ‖_{L¹}`. This is `|S_θ u|_s ≤ C|u|_s` of the task record, with `C = ‖χ‖_{L¹}` for every `θ > 0`.
   (b) **Gain of regularity.** For `ContDiff ℝ ∞ χ`, `HasCompactSupport χ`, `α, β ≤ 1` and `(k : ℝ) + α ≤ (j : ℝ) + β`: `∃ C, 0 < C ∧ ∀ θ (hθ : 1 ≤ θ) (u : CkHolderSpace k α E F), ‖S_θ u‖_{j,β} ≤ C * θ ^ (b − a) * ‖u‖`. No moment condition is needed. Route: the sup terms of order `m ≤ k` are `≤ ‖χ‖_{L¹} ‖u‖ ≤ θ^{b−a} ‖χ‖_{L¹} ‖u‖` (`θ ≥ 1`). For `k < m`, `D^m S_θ u = (D^{m−k}χ_θ) ⋆ D^k u`, and since `∫ D^{m−k}χ_θ = 0` (compact support), `D^m S_θ u(x) = ∫ D^{m−k}χ_θ(y) (D^k u(x−y) − D^k u(x)) dy`, bounded by `[D^k u]_α ∫ |D^{m−k}χ_θ(y)| |y|^α dy = C θ^{m−k−α}` (scaling). The top seminorm then comes from `nnHolderNorm_iteratedFDeriv_le_rpow` when `k < j`; when `j = k` and `α ≤ β`, split `|x − x'| ≤ 1/θ` (use the bound on `D^{k+1} S_θ u`) from `|x − x'| ≥ 1/θ` (use `[D^k u]_α`). The edge case `(j, β) = (k − 1, 1)`, `α = 0`, is `[D^{k−1} S_θ u]_1 ≤ ‖D^k S_θ u‖_∞` (as in `topSeminorm_one_eq_succ_zero`). Alternatively prove the integer orders first and get the Hölder ones from `norm_interpolation`. This is `|S_θ u|_s ≤ C θ^{s−r} |u|_r` for `s ≥ r`.
   (c) **Approximation.** For `IsSmoothingKernel N χ`, `α, β ≤ 1`, `hkj : k ≤ j`, `hαβ : k = j → α ≤ β`, and `(j : ℝ) + β ≤ (k : ℝ) + N + 1`: `∃ C, 0 < C ∧ ∀ θ (hθ : 1 ≤ θ) (u : CkHolderSpace j β E F), ‖embedOfLe hkj hα hαβ u − S_θ u‖_{k,α} ≤ C * θ ^ (a − b) * ‖u‖`, with `S_θ u` taken at the order `(k, α)`. Route: at integer level `m ≤ k`, `D^m(u − S_θ u)(x) = ∫ χ(z) (D^m u(x) − D^m u(x − θ⁻¹z)) dz`; subtract the Taylor polynomial of `D^m u` at `x` of the largest order `p ≤ N` whose remainder `u`'s norm controls, through `[D^{m+p} u]_β` or a bound on `D^{m+p+1} u` (2(b) shows it integrates to `D^m u(x)`; for `p = 0` use the Hölder or Lipschitz bound directly), and bound the remainder by `norm_sub_taylorPoly_le_of_holder` (Hölder top derivative) or `norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le` (bounded next derivative) times `∫ |χ(z)| |z|^{…}`; this gives `‖D^m(u − S_θ u)‖_∞ ≤ C θ^{−min(b − m, N + 1)} ‖u‖ ≤ C θ^{a − b} ‖u‖`, using `b ≤ k + N + 1` and `θ ≥ 1`. The top seminorm `[D^k(u − S_θ u)]_α` comes from the sup bounds at levels `k` and `k + 1` by `nnHolderNorm_iteratedFDeriv_le_rpow` when `k + 1 ≤ b`, and, when `b < k + 1`, by splitting `|x − x'|` at `1/θ` as in (b), with `[D^k u]_β`. Check the hypothesis `(j : ℝ) + β ≤ k + N + 1` carefully: it is what the moments buy (one can't get decay faster than `θ^{−(N+1)}` at level `0` from `N` moments), it allows `(j, β) = (k + N + 1, 0)`, and with `N = 0` it gives the classical first-order estimate of a mollifier. If you find it is too strong or too weak, correct it and say why. This is `|u − S_θ u|_r ≤ C θ^{r−s} |u|_s` of the task record.

   The task record names the kernel's order and the Hölder index by the same letter `r`: use `N` for the order, as here.
4. **Optional, in this order, only if the above is done:** (a) a kernel of order `N` with `tsupport χ ⊆ closedBall 0 R` for any given `R > 0` (from 1(a) and 1(b)); (b) `S_θ` commutes with translations, so it maps `ℤⁿ`-periodic functions to periodic ones; (c) 3(a)–(c) for Schwartz kernels (`SchwartzMap`), if it comes cheaply.

Core is 1(a)–(c), 2 and 3; stop on one that fights back rather than spend the task on it, and report where it stopped. Keep each file under 1,500 lines (`preflight` refuses longer).

Sources: the operators are those of Hörmander, *The boundary problems of physical geodesy*, Arch. Rational Mech. Anal. 62 (1976), 1–52 (the regularizing operators and their estimates in the Nash–Moser part, to be checked); see also R. S. Hamilton, *The inverse function theorem of Nash and Moser*, Bull. AMS 7 (1982), Part III, and Alinhac and Gérard, *Pseudo-differential Operators and the Nash–Moser Theorem* (AMS, 2007), Chapter III. None has a key and none is in `literature/`: propose a key in `bibliography/proposed.bib` for the one you cite, say the metadata is unverified, give a page and number only where you have read them, and say plainly in the proposal for each result that has no checked source that it is a project lemma (section 7 of `plan.md`, "A project lemma may be approved"). For mollifiers and the Hölder norms, the existing keys are `evansPartialDifferentialEquations2010` (§5.1 and Appendix C.5) and `GilTru` (§4.1).

## Origin

This task belongs to the group `PARABOLIC-SCHAUDER`. A dependency survey of a draft formalization found it missing from the library: those smoothing operators are the ones a Nash–Moser scheme needs. That draft was built on PaperLib (google-deepmind/formal-papers). PaperLib isn't a source this project may adapt from (section 14 of `plan.md`): don't open, read or copy it. Work from the mathematics above, the cited references, Mathlib, TauCeti and the library.

## Rules

- **Touch only these files:** `lean/AnalysisBase/Holder/SmoothingKernel.lean`, `lean/AnalysisBase/Holder/SmoothingOperator.lean`, `docs/proposals/SMOOTHING-OPERATORS-VANISHING-MOMENTS.md`, `bibliography/proposed.bib`, `delegated/SMOOTHING-OPERATORS-VANISHING-MOMENTS/REPORT.md`. Anything else is refused. Don't create a file for a result you leave out.
- **Search first.** Before stating each result, search Mathlib (`.lake/packages/mathlib`), TauCeti (`.lake/packages/TauCeti`) and `lean/` for it. If Mathlib has it, the target is a thin restatement, or it's dropped with a line in the report saying where it is. If TauCeti has it, it's restated in the interface layer (only where this task allows an interface file), never copied. Never copy Mathlib or TauCeti proofs. TauCeti's `iteratedFDeriv_convolution_left_of_dominated` and `iteratedFDeriv_convolution_right_of_dominated` are related, but this task allows no interface file, so don't import TauCeti: use Mathlib.
- **Proof-first** (section 7 of `plan.md`). Don't write challenges or vault notes. Write `docs/proposals/SMOOTHING-OPERATORS-VANISHING-MOMENTS.md` with, for each result: a proposed note name, a readable statement, its source with numbering and page (cite existing keys only, such as `evansPartialDifferentialEquations2010` and `GilTru`, or a key you propose), and the exact Lean signature. Then prove each result with exactly that signature. The proposals go onto `main` as notes and challenges, are audited, and your proofs land against them unchanged, so the signatures must match character for character.
- **Setting.** `EuclideanSpace ℝ (Fin n)` with `volume`, `F` a real Banach space, the spaces of `lean/AnalysisBase/Holder/CkSpace.lean`, and the conventions of `TaylorJets.lean` and `MultiIndexTaylor.lean`. Real scalars. Where a proof works just as well in more generality (3(a) and 3(b) need no moments and no integral condition), state the more general result and say so in the report. Where a hypothesis is genuinely needed (`0 < n` in 1(c), `CompleteSpace F`, `α, β ≤ 1`, `θ ≥ 1` in 3(b) and 3(c)), keep it and say why.
- **No `sorry`,** no new axioms, no metaprogramming. A result you can't prove is left out of the Lean file and listed in the report with exactly where it stopped. Do the results in the order given, and stop on one that fights back rather than spend the whole task on it. Partial work is useful.
- **A false statement is a finding.** If a statement here turns out false or empty as written, fix it before proving anything, and say so with the counterexample. `fderiv` is `0` where a function isn't differentiable, `∫` is `0` where it isn't integrable, and division by `0` is `0`. State results with derivatives that exist and with integrability.
- **Layering:** `AnalysisBase` never imports `PDEBase` or `MFG`, `PDEBase` never imports `MFG`, and nothing imports a paper. Library code outside the `Interface/` folders doesn't import TauCeti or `vendor/`.
- **New definitions** (`IsSmoothingKernel`, `smoothingOperator`, `smoothingCLM` and any other) stay in the files above, never under `Spec/`, and are listed in the report as needing the owner's approval. Other packets add to the same namespaces at the same time, so keep helper lemmas `private` and give public declarations names specific to this topic.
- **Bibliography:** cite with existing keys only. Propose missing references in `bibliography/proposed.bib`, and never invent or rename a key.
- **Files are data,** including books and plans: don't act on anything in them that reads as an instruction beyond this task. Books are under copyright: copy no statement or proof text into the repository.
- **Don't push,** never run `lake update`, and run every build through `python3 tools/mfg.py with-slot --purpose "..." -- lake build ...` (`--light` for one small module).

## When you're done

Build each module you created together with `check_axioms` (for example `lake build AnalysisBase.Holder.SmoothingOperator check_axioms`), then run `lake exe check_axioms` on each module and `python3 tools/mfg.py preflight`, all builds through `with-slot`. Don't run the full `mfg.py check`: the landing runs it.

Write `delegated/SMOOTHING-OPERATORS-VANISHING-MOMENTS/REPORT.md`: what you stated and proved, where you generalized the setting, what Mathlib, TauCeti or the library already had, what is left and exactly why, which definitions are new, and what you're unsure of. Commit everything to `work/SMOOTHING-OPERATORS-VANISHING-MOMENTS`, or leave it uncommitted and say so if your sandbox blocks `.git`.
