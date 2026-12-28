Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Section 3.3, Definition 3.3.2 and the paragraph immediately after it (printed pp. 34–35):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with a filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$ such that $B_t$ is a martingale with respect to $\mathcal{H}_t$ (condition (ii)' a) of Definition 3.3.2).
- For $f \in \mathcal{W}_{\mathcal{H}}$ (i.e. $f(t, \omega)$ is jointly $\mathcal{B} \times \mathcal{F}$-measurable, $\mathcal{H}_t$-adapted, and satisfies $P\bigl(\int_0^t f(s, \omega)^2\,ds < \infty\bigr) = 1$ for every $t$), for every $t > 0$ there exist step functions $f_n \in \mathcal{W}_{\mathcal{H}}$ such that
  $$\int_0^t \lvert f_n(s, \omega) - f(s, \omega)\rvert^2\,ds \longrightarrow 0 \quad \text{in probability (i.e. in measure w.r.t. } P\text{)}.$$
- Notice the source also uses the notation $\mathcal{W}_{\mathcal{H}}(S, T)$ for processes satisfying the same conditions on a general interval $[S, T]$ with $0 \le S \le T$.

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Ito-Class-W-Approximation.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/ElementaryApprox.lean` (`AnalysisBase.Stochastic.exists_elementary_tendsto_lintegral_sq_sub`)
- **Definitions reused:** `AnalysisBase.Stochastic.timeVolume` (Lebesgue measure on $[S, T]$ in `NNReal`) and `AnalysisBase.Stochastic.ElementaryGen ℱ S T` (generators $e(\omega) \mathbf{1}_{[a, b)}(t)$ with $S \le a \le b \le T$, $e$ bounded and $\mathcal{F}_a$-measurable).
- **Drop of Brownian martingale hypothesis:** The conclusion does not mention $B_t$ at all, so omitting condition (ii)' a) strictly strengthens the theorem (any process satisfying the three conditions in a general filtered finite measure space is approximated).
- **No Bochner junk values:** Both the hypothesis $\int_S^T f(t, \omega)^2\,dt < \infty$ a.e. and the integrand $\int_S^T (\varphi_n(t, \omega) - f(t, \omega))^2\,dt$ use the lower Lebesgue integral `∫⁻` of `ENNReal.ofReal (· ^ 2)` against `timeVolume S T`. Thus non-integrability cannot collapse an integral to $0$.
- **Arbitrary $S, T \in \mathbb{R}_{\ge 0}$:** If $S \ge T$, then `timeVolume S T = 0`, so every `∫⁻` is $0$ and the conclusion holds trivially for $\varphi_n = 0$ (no false claim). If $S < T$, the truncation proof in the note works verbatim.
- **Generalization to finite measure `P` (proof sketch):** For any finite measure $P$ (not just $P(\Omega) = 1$), the truncations $f_N = \max(-N, \min(N, f))$ are bounded by $N$, jointly measurable, and adapted, so $\int_{\Omega} \int_S^T f_N^2\,dt\,dP \le N^2 (T - S) P(\Omega) < \infty$, hence $f_N \in \mathcal{V}(S, T)$. Density of elementary processes in $L^2(\mathrm{timeVolume}(S, T) \otimes P)$ gives elementary $\varphi_N$ with $\int_\Omega \int_S^T (\varphi_N - f_N)^2\,dt\,dP \le (N+1)^{-2}$, so Markov's inequality yields convergence to $0$ in measure w.r.t. $P$. On the full-$P$-measure set where $\int_S^T f^2\,dt < \infty$, dominated convergence gives $\int_S^T (f_N - f)^2\,dt \to 0$ pointwise a.e.; since $P$ is finite, a.e. convergence implies convergence in measure. Finally, $(\varphi_N - f)^2 \le 2(\varphi_N - f_N)^2 + 2(f_N - f)^2$ and subadditivity of `∫⁻` give the result. (This works for any `[IsFiniteMeasure P]`; `P = 0` is trivial.)
- **Witnesses and dependencies:** The sequence $\varphi : \mathbb{N} \to (\mathrm{ElementaryGen}\ \mathcal{F}\ S\ T \to_0 \mathbb{R})$ may depend on $\mathcal{F}, P, S, T, f$, matching the source ("there exist step functions $f_n$" depending on $f$ and $t$). Each $\varphi_n$ is a finite linear combination of bounded $\mathcal{F}_a$-measurable elementary generators supported on $[a, b) \subseteq [S, T]$, so it lies in $\mathcal{V}(S, T) \subseteq \mathcal{W}(S, T)$.
- **Readability and faithfulness:** The note states all hypotheses cleanly and documents all deliberate differences (dropping (ii)' a), general $[S, T]$, finite measure $P$, `ElementaryGen`, and `∫⁻`).

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier for the Lean statement. |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ (Def. 3.3.2). |
| `{P : Measure Ω}` | source | Underlying measure on $(\Omega, \mathcal{F})$. |
| `[IsFiniteMeasure P]` | ruled (plan.md section 14) | Generalizes probability measure $P(\Omega) = 1$ to any finite measure; verified by proof sketch above (a.e. convergence implies convergence in measure for finite $P$, and bounded truncations are in $L^2(dt \otimes P)$). |
| `{S T : ℝ≥0}` | source | Interval endpoints $S, T \ge 0$ (Def. 3.3.2 writes $\mathcal{W}(S, T)$; omitting $S \le T$ is harmless because `timeVolume S T = 0` when $S \ge T$). |
| `{f : ℝ≥0 → Ω → ℝ}` | source | Process $f(t, \omega)$ to be approximated. |
| `(hfm : Measurable (Function.uncurry f))` | source | Condition (i) of Def. 3.3.2: joint $\mathcal{B} \times \mathcal{F}$-measurability. |
| `(hfa : Adapted ℱ f)` | source | Condition (ii)' b) of Def. 3.3.2: $\mathcal{H}_t$-adaptedness. |
| `(hf : ∀ᵐ ω ∂P, ∫⁻ t, ENNReal.ofReal (f t ω ^ 2) ∂(timeVolume S T) < ∞)` | source | Condition (iii)' of Def. 3.3.2: $P(\int_S^T f(t, \omega)^2\,dt < \infty) = 1$, using `∫⁻` to avoid Bochner junk values. |

### Fields of `ElementaryGen ℱ S T` (in the conclusion witness)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `a b : ℝ≥0`, `le_a : S ≤ a`, `a_le_b : a ≤ b`, `b_le : b ≤ T` | source | Subinterval $[a, b) \subseteq [S, T]$ for step functions (Øksendal (3.1.9)). |
| `e : Ω → ℝ`, `measurable_e : Measurable[ℱ a] e`, `bounded_e : ∃ C, ∀ ω, \lvert e ω \rvert ≤ C` | source | Coefficient $e(\omega)$ is $\mathcal{F}_a$-measurable and bounded (Øksendal (3.1.9), so each generator lies in $\mathcal{V}(S, T) \subseteq \mathcal{W}(S, T)$). |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
