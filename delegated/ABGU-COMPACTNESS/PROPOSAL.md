# ABGU-COMPACTNESS: proposal

Namespace `RankingMFPChallenge.Existence`, file `Existence/Compactness.lean`.

## Results

1. `CompactnessLimit T hT q m₀ mT ε ψ κ` (structure). The conclusion of Corollary 3.20
   (`cor:compactness`, l. 1305-1314): subsequence `phi`, constant `C` of the estimates with the
   uniform bounds along it, weak derivative identities of the sequence, the limit `lim` with
   derivative measures `νt`, `νx`, `L¹` and a.e. convergence, weak convergence of
   `ψ_t dz`, `ψ_x dz` against continuous compactly supported tests in `Ω`, and
   `0 ≤ νx A + ∫_{A ∩ Ω} φ⁰_x` for measurable `A`.
2. `exists_compactness_limit`: for `ε_k ∈ (0,1]`, `ε_k → 0`, and `ψ_k` admissible solving the
   regularized VI, `Nonempty (CompactnessLimit T hT q m₀ mT ε ψ hlower.κ)`.
   Signature:
   `(hH : HypothesisH H DpH) (hdata) (hg : HypothesisLGrowth H) (hlower : HypothesisLLowerBound H)
   (hT : 0 < T) (hq : hg.l + 1 ≤ q) (ε : ℕ → ℝ) (hε0 : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1)
   (hεlim : Tendsto ε atTop (𝓝 0)) (ψ : ℕ → W hT (ENNReal.ofReal q)) (hψ : ∀ k, ψ k ∈ admissibleSet ..)
   (hvi : ∀ k, ∀ w ∈ admissibleSet .., 0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) (ε k) (ψ k) (w - ψ k))`.
3. Helpers (prefix `compact_`): plane bridge (`compact_box_eq`, `compact_eLpNorm_plane`,
   `compact_integrable_plane`), `compact_ibp_t/x`, `compact_deriv_measures`, `compact_jordan_eq`,
   `compact_bv`, `compact_core` (bounded in BV, compactness).
