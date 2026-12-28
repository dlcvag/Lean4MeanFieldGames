Verdict: PASS
Rechecked on 19 December 2026; the Lean definitions are unchanged, and the vault note now explicitly documents the non-s-finite `P` degeneracy (`Measure.prod = 0` in Mathlib).

## Source & Premises Reconstruction

The source is B. Øksendal, *Stochastic Differential Equations* (6th edition, 2003 / 6th corrected printing 2013; `MR2001996`), Section 3.1, Definition 3.1.4, printed p. 25:
- For $0 \le S < T$, let $\mathcal{V} = \mathcal{V}(S, T)$ be the class of functions $f(t, \omega) : [0, \infty) \times \Omega \to \mathbb{R}$ such that:
  - (i) $(t, \omega) \mapsto f(t, \omega)$ is $\mathcal{B} \times \mathcal{F}$-measurable, where $\mathcal{B}$ denotes the Borel $\sigma$-algebra on $[0, \infty)$;
  - (ii) $f(t, \omega)$ is $\mathcal{F}_t$-adapted (Definition 3.1.3: $\omega \mapsto f(t, \omega)$ is $\mathcal{F}_t$-measurable for every $t \ge 0$);
  - (iii) $E\bigl[\int_S^T f(t, \omega)^2\,dt\bigr] < \infty$.
- Here $(\mathcal{F}_t)_{t \ge 0}$ is the completed Brownian filtration of Definition 3.1.2 (and in Section 3.3, a general filtration $\mathcal{H}_t$).

## Comparison: Vault Note vs. Lean Declarations

In `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean`, `vault/AnalysisBase/Stochastic/Ito-Class.md` documents:
- `timeVolume (S T : ℝ≥0) : Measure ℝ≥0 := (Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Icc S T)`
- `itoClass {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S T : ℝ≥0) : Submodule ℝ (Lp ℝ 2 ((timeVolume S T).prod P))` with carrier `{F | ∃ f : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry f) ∧ Adapted ℱ f ∧ F =ᵐ[(timeVolume S T).prod P] Function.uncurry f}`.

Both match the vault note and Øksendal Definition 3.1.4 under the recorded ruling ST2.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}`, `{mΩ : MeasurableSpace Ω}` (in `itoClass`) | source | Measurable sample space $(\Omega, \mathcal{F})$ of Definition 3.1.4. |
| `(ℱ : Filtration ℝ≥0 mΩ)` (in `itoClass`) | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST2) | Parameterized filtration covering both Definition 3.1.2 and Section 3.3. |
| `(P : Measure Ω)` (in `itoClass`) | source | Measure $P$ on $(\Omega, \mathcal{F})$ used for $L^2(dt \otimes P)$. |
| `(S T : ℝ≥0)` (in `timeVolume`, `itoClass`) | source | Interval endpoints $S, T \ge 0$ of $\mathcal{V}(S, T)$ (with `Icc S T = ∅` when $T < S$). |
| `carrier` condition `∃ f, Measurable (Function.uncurry f)` | source | Condition (i) of Definition 3.1.4: joint $\mathcal{B} \times \mathcal{F}$-measurability on $[0, \infty) \times \Omega$. |
| `carrier` condition `Adapted ℱ f` | source | Condition (ii) of Definition 3.1.4: $\mathcal{F}_t$-adaptedness for every $t \ge 0$. |
| `carrier` condition `F =ᵐ[(timeVolume S T).prod P] Function.uncurry f` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST2) | Identifies elements of `itoClass` as `L²(dt ⊗ P)` equivalence classes having a representative satisfying (i)–(ii); square-integrability (iii) is membership in `Lp ℝ 2`. |

## Definition Verdicts

1. **Body:** `Subtype.val : ℝ≥0 → ℝ` is a measurable embedding onto `Set.Ici 0`, so `timeVolume S T` is genuinely Lebesgue measure restricted to `[S, T]` on `ℝ≥0`. The `Submodule` axioms (`zero_mem'`, `add_mem'`, `smul_mem'`) hold cleanly for `itoClass` by closure of joint measurability, adaptedness, and a.e. equality under linear operations.
2. **Carrier or type:** `timeVolume S T : Measure ℝ≥0`, and `itoClass ℱ P S T : Submodule ℝ (Lp ℝ 2 ((timeVolume S T).prod P))`.
3. **Well-definedness independently of representatives:** `itoClass` is defined directly on `Lp` equivalence classes; two processes equal `(timeVolume S T).prod P`-a.e. represent the same class `F`, and values of `f` outside `[S, T]` do not affect membership (one can multiply `f` by `1_{[S, T]}(t)` without violating joint measurability or adaptedness).
4. **Characterization vs. consistency:** For s-finite $P$ (in particular, finite or $\sigma$-finite $P$, matching Øksendal's probability space), characterizes $\mathcal{V}(S, T)$ up to $dt \otimes P$-a.e. equivalence on `[S, T] × Ω` (for `S ≤ T`, and degenerate empty interval when `T < S`). Every function satisfying (i)–(iii) defines an element of `itoClass`, and every element of `itoClass` has a representative satisfying (i)–(iii). For non-s-finite $P$, Mathlib's `Measure.prod` is the zero measure, so `L²(dt ⊗ P)` and `itoClass` degenerate to the zero space (documented in the note's Statement and Fidelity sections; no library theorem uses this case).
5. **Dependence on arbitrary choices / junk values:** No `Classical.choose`. For non-s-finite `P`, `Measure.prod` falls back to `0` as noted in (4); for all s-finite `P` no junk value occurs.

## Mechanical Warnings

`mfg.py coherence` reports no warnings for `Ito-Class`.
