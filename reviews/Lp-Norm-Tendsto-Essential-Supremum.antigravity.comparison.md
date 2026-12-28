# Fidelity Audit: `Lp-Norm-Tendsto-Essential-Supremum`

- **Note:** `vault/AnalysisBase/Lp/Lp-Norm-Tendsto-Essential-Supremum.md`
- **Declaration:** `AnalysisBase.Lp.tendsto_eLpNorm_atTop` (`lean/AnalysisBase/Lp/ExponentTop.lean`, lines 23–26)
- **Challenge:** `Challenges.AnalysisBase.Lp.ExponentTop` (`Challenges/AnalysisBase/Lp/ExponentTop.lean`, lines 19–22; config `Challenges/AnalysisBase/Lp/ExponentTop.json`)
- **Fingerprint:** `bbd0ca84387630298717e9ad5380fb51f305661793f76cd20915df95681e50b1`
- **Source:** Project lemma (`sources: []`), restating `TauCeti.tendsto_eLpNorm_atTop` (`TauCeti/MeasureTheory/Function/Lp/TendstoExponentTop.lean`, line 119, revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`) via `AnalysisBase.Interface.LpExponentTop`; classical measure-theory result (cf. Folland, *Real Analysis*, 2nd ed., Ch. 6).
- **System / Worker:** `antigravity` / `antigravity-audit-1`

## Premises from source (before reading Lean)

This is a project lemma with no transcribed textbook source (`sources: []`), restating a standard measure-theoretic limit (and TauCeti's upstream theorem):

- **Ambient space and measure:** A measure space $(X, \mathcal{M}, \mu)$ with finite total measure $\mu(X) < \infty$. (Finite measure is necessary: for $f \equiv 1$ on $\mathbb{R}$ with Lebesgue measure, $\|f\|_{L^p} = \infty$ for all finite $p > 0$ whereas $\|f\|_{L^\infty} = 1$.)
- **Codomain:** A normed commutative additive group $F$ (more generally, any topological space with a continuous extended norm in TauCeti).
- **Function and measurability:** A function $f : X \to F$ that is almost everywhere strongly measurable with respect to $\mu$. (Measurability is necessary for `eLpNorm`: for a non-measurable Vitali set $E \subset [0, 1]$ with inner measure $0$ and outer measure $> 0$, $f = 1_E$ has lower Lebesgue integral $0$ hence $\|f\|_{L^p} = 0$ for all finite $p > 0$, while $\operatorname{ess\,sup}_\mu \|f\| = 1$.)
- **Quantifiers and limit:** As the finite real exponent $p \in [0, \infty)$ tends to $+\infty$ (strictly avoiding the degenerate filter `atTop` on $[0, \infty]$, which would be `pure ∞`), $\|f\|_{L^p(\mu)} \to \|f\|_{L^\infty(\mu)}$ in the extended nonnegative reals $[0, \infty]$. No $L^p$ or $L^\infty$ finiteness assumption on $f$ is required: both sides may be $+\infty$, and $\mu = 0$ works because both sides are $0$.

## Table of binders

`AnalysisBase.Lp.tendsto_eLpNorm_atTop` (identical in `Challenges/AnalysisBase/Lp/ExponentTop.lean` and `lean/AnalysisBase/Lp/ExponentTop.lean`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{α : Type u_1}` | `source` | Underlying set $X$ of the measure space $(X, \mu)$ in `## Statement` (and general measure space per `plan.md` section 14, where no geometry enters). |
| `{F : Type u_2}` | `source` | Codomain type $F$ of $f : X \to F$ in `## Statement`. |
| `[MeasurableSpace α]` | `source` | Measurable space structure on $X$. |
| `[NormedAddCommGroup F]` | `source` | Normed commutative additive group structure on $F$, matching `## Statement` (line 15); specialization of TauCeti's `[TopologicalSpace ε] [ContinuousENorm ε]`, explicitly disclosed in `## Fidelity` (lines 39–40). |
| `{μ : Measure α}` | `source` | Measure $\mu$ on $X$. |
| `[IsFiniteMeasure μ]` (`measure_univ_lt_top : μ Set.univ < ⊤`) | `source` | Finite measure hypothesis $\mu(X) < \infty$ in `## Statement` (line 15); necessary (fails for $f \equiv 1$ on $(\mathbb{R}, \mathrm{volume})$). |
| `{f : α → F}` | `source` | Function $f : X \to F$ in `## Statement`. |
| `(hf : AEStronglyMeasurable f μ)` | `source` | Almost-everywhere strong measurability of $f$ in `## Statement` (line 16); necessary (fails for $1_E$ on a Vitali set with inner measure $0$ and outer measure $> 0$). |

No `excess` binders or hypotheses.

## Constants and witnesses

- The conclusion `Tendsto (fun p : ℝ≥0 => eLpNorm f p μ) atTop (𝓝 (eLpNorm f ∞ μ))` introduces no existential constants or witnesses; it asserts exact convergence in `[0, ∞]`.

## Source against note

- No external paper/book theorem is transcribed (`sources: []`, project lemma); the note accurately documents the mathematical statement, its proof idea (Chebyshev lower bound on a positive-measure level set plus upper bound $\|f\|_{L^p} \le \|f\|_{L^\infty} \mu(X)^{1/p}$), the necessity of $\mu(X) < \infty$, and the upstream provenance:
  - Verified in `lake-manifest.json` that TauCeti is pinned at revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`.
  - Verified in `TauCeti/TauCeti/MeasureTheory/Function/Lp/TendstoExponentTop.lean` (line 119) that `TauCeti.tendsto_eLpNorm_atTop` takes `[MeasurableSpace α] [TopologicalSpace ε] [ContinuousENorm ε] [IsFiniteMeasure μ] (hf : AEStronglyMeasurable f μ)` and concludes `Tendsto (fun p : ℝ≥0 ↦ eLpNorm f p μ) atTop (𝓝 (eLpNorm f ∞ μ))`.
  - Verified that `lean/AnalysisBase/Lp/ExponentTop.lean` reaches TauCeti only through `lean/AnalysisBase/Interface/LpExponentTop.lean` (`AnalysisBase.Lp.Upstream.tendsto_eLpNorm_atTop`), respecting the layering and interface rules of `plan.md` section 14.
- Process observation (non-blocking for mathematical fidelity): this branch adds a new interface file `lean/AnalysisBase/Interface/LpExponentTop.lean` without an accompanying entry in `docs/SPEC_CHANGES.md`; the branch author should add a log entry there before landing if required by the landing gate.

## Note against Lean

- `Challenges/AnalysisBase/Lp/ExponentTop.lean` (lines 19–22) and `lean/AnalysisBase/Lp/ExponentTop.lean` (lines 23–26) have identical signatures and docstrings, and `Challenges/AnalysisBase/Lp/ExponentTop.json` targets `AnalysisBase.Lp.tendsto_eLpNorm_atTop` with the three standard permitted axioms (`propext`, `Quot.sound`, `Classical.choice`).
- **Critical filter check:** The exponent `p` ranges over `ℝ≥0` (nonnegative real numbers) along `Filter.atTop`, coerced via `ENNReal.ofNNReal` to finite extended nonnegative reals `ℝ≥0∞`. It does **not** run over `ℝ≥0∞` along `atTop` (which would collapse to `pure ∞` and make the statement vacuous). Thus `Tendsto (fun p : ℝ≥0 => eLpNorm f p μ) atTop (𝓝 (eLpNorm f ∞ μ))` states genuine convergence as finite $p \to +\infty$ in the order topology of `[0, ∞]`, covering both finite and infinite essential suprema.
- Every hypothesis and conclusion matches `## Statement` (lines 15–22) verbatim, including the remark that $p = 0$ (where `eLpNorm f 0 μ = 0`) plays no role in the `atTop` limit.
- General measure spaces and normed groups follow `plan.md` section 14 (no geometry enters, with clear identified use in converting uniform $L^p$ estimates into $L^\infty$ bounds).

## Vacuity and junk values

- **Satisfiability and non-triviality:**
  - Finite norm witness: $X = [0, 1]$ with restricted Lebesgue measure (`IsFiniteMeasure`), $F = \mathbb{R}$, $f(x) = x$; `eLpNorm f p = (p + 1)^{-1/p} → 1 = eLpNorm f ∞`.
  - Infinite essential supremum with finite $L^p$ norms: $f(x) = -\log x$ on $(0, 1]$ has finite $L^p$ norm $\Gamma(p + 1)^{1/p}$ for every finite $p > 0$ and tends to $+\infty = \|f\|_{L^\infty}$.
  - Zero measure ($\mu = 0$): `eLpNorm f p 0 = 0 = eLpNorm f ∞ 0`, so the limit holds without excluding $\mu = 0$.
- **Junk values:** `eLpNorm f 0 μ = 0` is a Mathlib convention at $p = 0$, which is eventually excluded by `Filter.atTop` on `ℝ≥0` (explicitly noted in `## Statement`, line 22). No division-by-zero or Bochner-integral junk issue arises because `eLpNorm` is defined via `lintegral` on `ℝ≥0∞`.

## Mechanical warnings

- `python3 tools/mfg.py coherence` on `feat/lp-norm-limit` reports `coherence: 1211 notes, 0 problems`.
- No zero-argument `Prop`-valued definition appears in the closure.

## Verdict

Verdict: PASS

`AnalysisBase.Lp.tendsto_eLpNorm_atTop` and its challenge `Challenges.AnalysisBase.Lp.ExponentTop` faithfully state the genuine finite-exponent limit $\lim_{p \to \infty} \|f\|_{L^p(\mu)} = \|f\|_{L^\infty(\mu)}$ in $[0, \infty]$ on finite measure spaces, match the note and upstream TauCeti statement accurately, have no excess hypotheses or vacuous filters, and pass coherence with zero warnings.
