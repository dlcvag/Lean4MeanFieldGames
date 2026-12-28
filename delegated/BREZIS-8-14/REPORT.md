# Report: `BREZIS-8-14` — The Dual of Sobolev Spaces on an Interval

## 1. Summary of What Was Stated and Proved

All target declarations were proposed in `docs/proposals/BREZIS-8-14.md` and proved without `sorry`,
new axioms, or metaprogramming in `lean/AnalysisBase/Sobolev/IntervalDual.lean` (namespace
`AnalysisBase.Sobolev`), following Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations* (2011), Chapter 8, Sections 8.2–8.3 (PDF offset `+15`; printed pp. 219–220
correspond to PDF pp. 234–235):

1. **Bundled interval Sobolev spaces and zero-boundary equivalence (`Interval-Sobolev-Spaces`,
   Sections 8.2–8.3, printed pp. 202–203, 217):**
   - `IntervalJet I p`: `WithLp 1 (Lp ℝ p (volume.restrict I) × Lp ℝ p (volume.restrict I))`,
     carrying Brezis's `ℓ¹` sum norm `‖x‖ = ‖x.fst‖ + ‖x.snd‖`.
   - `intervalSobolevGraph I p`, `mem_intervalSobolevGraph_iff`, `isClosed_intervalSobolevGraph`,
     and `instCompleteSpaceIntervalSobolevGraph`: the closed Banach weak-derivative graph
     `W^{1,p}(I)` for `1 ≤ p ≤ ∞`.
   - `intervalSobolevZero I p`, `isClosed_intervalSobolevZero`,
     `instCompleteSpaceIntervalSobolevZero`, and `intervalSobolevZero_le_intervalSobolevGraph`: the
     closed Banach subspace `W_0^{1,p}(I) ≤ W^{1,p}(I)` defined as the closure of the span of
     compactly supported `C¹` test jets in `I`.
   - `mem_intervalSobolevZero_Ioo_iff` (Theorem 8.12 bridge, p. 217): on a bounded open interval
     `(a, b)` (`a < b`) with `1 ≤ p < ∞`, `x ∈ intervalSobolevZero (Set.Ioo a b) p` holds if and
     only if `x ∈ intervalSobolevGraph (Set.Ioo a b) p` and `x.fst` admits a continuous
     representative on `[a, b]` vanishing at `a` and `b`.

2. **Proposition 8.14 on general open intervals/sets (`Interval-Sobolev-Zero-Dual`, printed
   pp. 219–220):**
   - `intervalSobolevZero_strongDual_representation`: for any open set `I ⊆ ℝ` (including bounded
     open intervals `(a, b)`, half-lines `(a, ∞)` and `(-∞, b)`, and `ℝ`), `1 ≤ p < ∞`, and any
     `F : StrongDual ℝ (intervalSobolevZero I p)`, there exist
     `f₀, f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict I)` such that `f₀ * v.fst` and
     `f₁ * v.snd` are integrable on `I`, `F v = (∫ x in I, f₀ x * v.fst x) + ∫ x in I, f₁ x * v.snd x`
     for all `v ∈ W_0^{1,p}(I)`, and `‖F‖ = max ‖f₀‖ ‖f₁‖`.
   - `existsUnique_intervalSobolevZero_functional`: converse direction (`1 ≤ p ≤ ∞`), paralleling
     `lean/AnalysisBase/Sobolev/CylinderDual.lean`, showing every pair `(f₀, f₁)` in `L^{p'}(I)`
     determines a unique `F : StrongDual ℝ (intervalSobolevZero I p)` with `‖F‖ ≤ max ‖f₀‖ ‖f₁‖`.

3. **Proposition 8.14 bounded-interval specialization (`Interval-Sobolev-Zero-Dual-Bounded`,
   printed p. 220):**
   - `intervalSobolevZero_strongDual_representation_bounded`: on a bounded open interval `(a, b)`
     (`a < b`) with `1 ≤ p < ∞`, every `F : StrongDual ℝ (intervalSobolevZero (Set.Ioo a b) p)`
     admits a representer with `f₀ = 0`, i.e., `F v = ∫ x in Set.Ioo a b, f₁ x * v.snd x` for some
     `f₁ ∈ L^{p'}(a, b)`, with `IsLeast {M : ℝ | 0 ≤ M ∧ ∀ v, |F v| ≤ M * ‖v.snd‖} ‖f₁‖`
     (identifying `‖f₁‖` with the operator norm of `F` under the equivalent gradient norm
     `‖v'‖_{L^p(a, b)}`).

4. **Dual of `W^{1,p}(I)` (`Interval-Sobolev-Dual`, Section 8.3, Remark 21, printed p. 220, and
   task notes):**
   - `intervalSobolevGraph_strongDual_representation` and
     `existsUnique_intervalSobolevGraph_functional`: the identical dual representation, explicit
     integrability, norm identity `‖F‖ = max ‖f₀‖ ‖f₁‖`, and converse boundedness for
     `W^{1,p}(I)`.

---

## 2. What Mathlib and the Library Already Had

- **Mathlib (`.lake/packages/mathlib`):**
  - `exists_extension_norm_eq` (`Mathlib.Analysis.Normed.Module.HahnBanach`): norm-preserving
    Hahn–Banach extension from a subspace.
  - `WithLp.prod_norm_eq_of_L1` (`Mathlib.Analysis.Normed.Lp.ProdLp`): `ℓ¹` product norm
    `‖x‖ = ‖x.fst‖ + ‖x.snd‖`.
  - `Continuous.memLp_of_hasCompactSupport` and `integral_mul_deriv_eq_deriv_mul_of_integrable`:
    `L^q` membership and global integration by parts for compactly supported `C¹` functions.
  - Mathlib's `MemSobolev` / `BesselPotentialSpace` (`Mathlib.Analysis.Distribution.Sobolev`)
    concerns tempered distributions on whole Euclidean spaces and does not state Proposition 8.14.
- **Library (`lean/`):**
  - `AnalysisBase.Lp.exists_representer_of_sigmaFinite` (`lean/AnalysisBase/Lp/DualitySigmaFinite.lean`):
    Riesz representation `(L^p(μ))^* ≅ L^{p'}(μ)` with norm equality on any `σ`-finite measure
    space for `1 ≤ p < ∞` (including `p = 1, p' = ∞`).
  - `AnalysisBase.Sobolev.interval_sobolev_sup_bound` and `interval_sobolev_poincare`
    (`lean/AnalysisBase/Sobolev/IntervalEmbedding.lean`): existence of continuous representatives on
    `[a, b]` and Poincaré's inequality for functions vanishing at `{a, b}`.
  - `AnalysisBase.Sobolev.interval_sobolev_zero_boundary`
    (`lean/AnalysisBase/Sobolev/IntervalCalculus.lean`): equivalence on `(a, b)` (`1 ≤ p < ∞`)
    between vanishing endpoint values and approximation in `W^{1,p}(a, b)` by `C_c^1(a, b)`
    functions.
  - `lean/AnalysisBase/Sobolev/CylinderDual.lean`: forward construction and norm bound for
    coefficient-induced functionals on the cylinder Sobolev graph (does not prove the converse
    Hahn–Banach representation).
  - Neither `W_0^{1,p}(I)` nor `W^{1,p}(I)` existed on `main` as a bundled `NormedAddCommGroup`
    type; existing Chapter 8 interval files state Sobolev membership inline.

---

## 3. What Is Left and Why

Nothing is left unproved. Every clause of Proposition 8.14 (including `p = 1`, unbounded open
intervals, the exact norm identity, and the bounded-interval `f₀ = 0` specialization), as well as
Remark 21 (`(W^{1,p}(I))^*`) and the converse functional constructions, is stated and proved.

---

## 4. New Public Definitions (Needing Owner Approval)

The following three public definitions were added in `lean/AnalysisBase/Sobolev/IntervalDual.lean`
(none under `Spec/`):

1. `AnalysisBase.Sobolev.IntervalJet` (`abbrev`): `ℓ¹`-normed `L^p(I) × L^p(I)` ambient jet space.
2. `AnalysisBase.Sobolev.intervalSobolevGraph` (`def`): weak-derivative graph submodule `W^{1,p}(I)`.
3. `AnalysisBase.Sobolev.intervalSobolevZero` (`def`): zero-boundary Sobolev submodule `W_0^{1,p}(I)`.

---

## 5. Mathematical Notes and Uncertainties

- **Norm convention in the bounded-interval `f₀ = 0` clause:** When `I = (a, b)` is bounded and one
  takes `f₀ = 0` (`F(v) = ∫_a^b f₁ v'`), `‖f₁‖_{L^{p'}(a, b)}` equals the dual norm of `F` with
  respect to the equivalent gradient norm `‖v'‖_{L^p(a, b)}` (as in Brezis's proof on p. 220), NOT
  with respect to the sum norm `‖v‖_{L^p} + ‖v'‖_{L^p}`. For example, on `I = (0, 1)` with `p = 2`
  and `F(u) = -∫_0^1 u`, every `f₁ ∈ L^2(0, 1)` satisfying `∫_0^1 f₁ u' = -∫_0^1 u` on `H_0^1(0, 1)`
  has the form `f₁(x) = x + c`, so `‖f₁‖_{L^2} ≥ 1 / (2√3)`, whereas Poincaré's inequality gives
  `‖F‖_{(H_0^1, ‖·‖_2 + ‖·'‖_2)^*} ≤ 1 / (1 + π) < 1 / (2√3)`. Using `IsLeast` with respect to
  `‖v.snd‖` captures Brezis's exact statement without `sSup` junk values.
- **No remaining uncertainties.** All verification checks passed:
  - `lake build AnalysisBase.Sobolev.IntervalDual check_axioms` — passed.
  - `lake exe check_axioms AnalysisBase.Sobolev.IntervalDual` — `check_axioms: OK (246 declarations)`.
  - `python3 tools/mfg.py check` — `check_replay: OK (6908 declarations in 273 modules)`,
    `check_axioms: OK (6908 declarations)`, `coherence: 430 notes, 0 problems`.
