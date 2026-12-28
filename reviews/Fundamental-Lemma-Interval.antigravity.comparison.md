Verdict: PASS

## Source reconstruction (`project-lemma`)

`Fundamental-Lemma-Interval` (`vault/AnalysisBase/FunctionalAnalysis/Fundamental-Lemma-Interval.md`) carries `sources: []` and the tag `project-lemma`. No printed source is cited (`plan.md` section 7, 22 November 2026 ruling): it states the standard fundamental lemma of the calculus of variations on $(0, T)$ (`T : ℝ`), adapted from a private paper package:

1. Pointwise-from-a.e. continuity lemma on $(0, t)$ (`eqOn_zero_of_ae_eq_zero_Ioo`): if $\Phi : \mathbb{R} \to E$ (for a normed additive commutative group $E$) is continuous on $(0, t)$ and vanishes almost everywhere on $(0, t)$ with respect to Lebesgue measure, then $\Phi(s) = 0$ for all $s \in (0, t)$.
2. Banach-valued fundamental lemma on $(0, T)$ (`eqOn_zero_of_integral_smul_eq_zero`): if $F$ is a real Banach space, $\Phi : \mathbb{R} \to F$ is continuous on $(0, T)$, and $\int_0^T \eta(t) \cdot \Phi(t)\, dt = 0$ for every $\eta \in C_c^\infty((0, T))$, then $\Phi(t) = 0$ for all $t \in (0, T)$.
3. Classical real form (`eqOn_zero_of_integral_mul_eq_zero`): if $h : \mathbb{R} \to \mathbb{R}$ is continuous and $\int_0^T \eta(t) h(t)\, dt = 0$ for every $C^\infty$ test function $\eta$ with $\eta(0) = \eta(T) = 0$, then $h(t) = 0$ for all $t \in (0, T)$.

## Proof sketch

1. `eqOn_zero_of_ae_eq_zero_Ioo`: Suppose for contradiction that $\Phi(s) \ne 0$ for some $s \in (0, t)$. Since `(0, t)` is open and $\Phi$ is continuous on `(0, t)`, there is an open ball $B(s, r) \subseteq (0, t)$ ($r > 0$) on which $\Phi(u) \ne 0$. Because $B(s, r)$ has positive Lebesgue measure ($2r > 0$), this contradicts `∀ᵐ u ∂volume, u ∈ Set.Ioo 0 t → Φ u = 0`.
2. `eqOn_zero_of_integral_smul_eq_zero`: Because `hΦ : ContinuousOn Φ (Ioo 0 T)`, $\Phi$ is locally integrable on the open set `Ioo 0 T`. For any smooth $\eta : \mathbb{R} \to \mathbb{R}$ with compact support and `tsupport η ⊆ Ioo 0 T`, the product `t ↦ η t • Φ t` is continuous and compactly supported inside `Ioo 0 T` (hence integrable on `[0, T]` and on `ℝ`, with no Bochner junk values), and its integral over `ℝ` agrees with the interval integral `∫ t in 0..T, η t • Φ t = 0` (if $T \le 0$, `Ioo 0 T = ∅` and the conclusion is vacuous-free trivial). Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` therefore gives `∀ᵐ t ∂volume, t ∈ Ioo 0 T → Φ t = 0`, and `eqOn_zero_of_ae_eq_zero_Ioo` promotes this to all $t \in (0, T)$. Notice `[CompleteSpace F]` matches "real Banach space" and guarantees Bochner completeness.
3. `eqOn_zero_of_integral_mul_eq_zero`: If `tsupport η ⊆ Ioo 0 T`, then $0 \notin \mathrm{tsupport}(\eta)$ and $T \notin \mathrm{tsupport}(\eta)$, so $\eta(0) = 0$ and $\eta(T) = 0$. Moreover `Continuous h` implies `ContinuousOn h (Ioo 0 T)`, and scalar multiplication on `ℝ` is multiplication, so the hypothesis `H` implies the hypothesis of `eqOn_zero_of_integral_smul_eq_zero`, yielding `∀ t ∈ Ioo 0 T, h t = 0`.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/FunctionalAnalysis/Fundamental-Lemma-Interval.md`):** States both the classical real form (`eqOn_zero_of_integral_mul_eq_zero`) and the Banach-valued generalization (`eqOn_zero_of_integral_smul_eq_zero`), notes the auxiliary lemma `eqOn_zero_of_ae_eq_zero_Ioo` in `## Why it matters` and front matter, and explicitly discloses that $T \le 0$ makes `(0, T)` empty so the conclusion holds trivially.
- **Challenge (`Challenges/AnalysisBase/FunctionalAnalysis/FundamentalLemmaInterval.lean:19-43`):** Declares `eqOn_zero_of_ae_eq_zero_Ioo`, `eqOn_zero_of_integral_smul_eq_zero`, and `eqOn_zero_of_integral_mul_eq_zero`.
- **Constants and witnesses:** No existential witnesses or hidden constants appear in any conclusion.
- **Match:** Exact match between note and Lean challenge statements.

## Vacuity, junk values, and coherence

- **Non-vacuity:** $T = 1$ with $h = 0$ (or $\Phi = 0$) satisfies every hypothesis and conclusion; conversely for $h \equiv 1$ on $T = 1$, a nonnegative smooth bump $\eta \ge 0$ supported in $(0, 1)$ with $\eta(1/2) = 1$ gives $\int_0^1 \eta(t)\, dt > 0$, showing `H` genuinely rules out nonzero functions.
- **Junk values:** For every smooth compactly supported $\eta$ in `(0, T)` and continuous $\Phi$ on `(0, T)`, `η • Φ` is continuous on $\mathbb{R}$ and integrable on `0..T` (since `[0, T]` is compact and continuous functions on compact intervals are interval-integrable; for `Continuous h`, `η * h` is also everywhere continuous). Thus Bochner integrals never return an non-integrable junk `0`.
- **Coherence:** No mechanical statement warnings (only the expected open-task warning on this unlanded branch).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | ruled (plan.md section 7) | Codomain type in `eqOn_zero_of_ae_eq_zero_Ioo`. |
| `[NormedAddCommGroup E]` | ruled (plan.md section 7) | Normed additive group structure on `E` in `eqOn_zero_of_ae_eq_zero_Ioo`. |
| `{t : ℝ}` | ruled (plan.md section 7) | Right endpoint of `(0, t)` in `eqOn_zero_of_ae_eq_zero_Ioo`. |
| `{Φ : ℝ → E}` | ruled (plan.md section 7) | Target function in `eqOn_zero_of_ae_eq_zero_Ioo`. |
| `(hΦ_cont : ContinuousOn Φ (Set.Ioo 0 t))` | ruled (plan.md section 7) | Continuity of $\Phi$ on `(0, t)` in `eqOn_zero_of_ae_eq_zero_Ioo`. |
| `(h_ae : ∀ᵐ s ∂volume, s ∈ Set.Ioo 0 t → Φ s = 0)` | ruled (plan.md section 7) | Almost-everywhere vanishing on `(0, t)` in `eqOn_zero_of_ae_eq_zero_Ioo`. |
| `{F : Type*}` | ruled (plan.md section 7) | Banach codomain type in `eqOn_zero_of_integral_smul_eq_zero`. |
| `[NormedAddCommGroup F]` | ruled (plan.md section 7) | Normed additive group structure on `F`. |
| `[NormedSpace ℝ F]` | ruled (plan.md section 7) | Real normed space structure on `F`. |
| `[CompleteSpace F]` | ruled (plan.md section 7) | Completeness of `F` ("real Banach space") for Bochner integral soundness. |
| `{T : ℝ}` | ruled (plan.md section 7) | Right endpoint of `(0, T)` in the interval-integral lemmas. |
| `{Φ : ℝ → F}` | ruled (plan.md section 7) | Target function in `eqOn_zero_of_integral_smul_eq_zero`. |
| `(hΦ : ContinuousOn Φ (Ioo 0 T))` | ruled (plan.md section 7) | Continuity of $\Phi$ on `(0, T)`. |
| `(H : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T → ∫ t in (0 : ℝ)..T, η t • Φ t = 0)` | ruled (plan.md section 7) | Vanishing against smooth test functions compactly supported in `(0, T)`. |
| `{h : ℝ → ℝ}` | ruled (plan.md section 7) | Real-valued target function in `eqOn_zero_of_integral_mul_eq_zero`. |
| `(hh : Continuous h)` | ruled (plan.md section 7) | Global continuity of $h$ matching the classical statement in `## Statement`. |
| `(H : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η 0 = 0 → η T = 0 → ∫ t in (0 : ℝ)..T, η t * h t = 0)` | ruled (plan.md section 7) | Vanishing against smooth test functions vanishing at `0` and `T`. |
