Verdict: PASS

# Audit Comparison: Lp-Cutoff-Continuous-Approx

- **Note:** `vault/AnalysisBase/Lp/Lp-Cutoff-Continuous-Approx.md`
- **Lean declarations:** `AnalysisBase.Lp.continuous_infDist_cutoff`, `AnalysisBase.Lp.infDist_cutoff_nonneg`, `AnalysisBase.Lp.infDist_cutoff_le_one`, `AnalysisBase.Lp.infDist_cutoff_of_mem`, `AnalysisBase.Lp.eventually_infDist_cutoff_eq_zero`, `AnalysisBase.Lp.exists_continuous_tendsto_ae_eqOn_of_measure_zero`
- **Challenge:** `Challenges.AnalysisBase.Lp.CutoffContinuousApprox` (`Challenges/AnalysisBase/Lp/CutoffContinuousApprox.lean:18-56`)
- **Fingerprint:** `343cdf1680ae33cb5fdce1322f401954483fd10d5976e1898d5d049b7922d75c`
- **Source:** Project lemma (`project-lemma` tag in front matter, `sources: []`). No printed source states these results in this form (`plan.md` section 7, 22 November 2026 ruling).

## Source Reconstruction

The note carries the `project-lemma` tag in its front matter and `sources: []`, and its Fidelity section states plainly that no printed source states these results in this form: they are project lemmas of measure-theoretic approximation adapted from an earlier formalization in this project (`plan.md` section 7, 22 November 2026 ruling).

## Proof Sketch (`project-lemma` verification across all 6 declarations)

Let $c_k(x) = \max\bigl(0, 1 - (k + 1)\,\mathrm{infDist}(x, K)\bigr)$ on a pseudometric space $X$.
1. **`continuous_infDist_cutoff`:** The map $x \mapsto \mathrm{infDist}(x, K)$ is $1$-Lipschitz (indeed constant $0$ when $K = \emptyset$), hence continuous; scaling by $-(k+1)$, adding $1$, and taking $\max(0, \cdot)$ preserves continuity.
2. **`infDist_cutoff_nonneg` & `infDist_cutoff_le_one`:** Nonnegativity `0 ≤ c_k x` is immediate from `le_max_left`; since $\mathrm{infDist}(x, K) \ge 0$ and $(k + 1) \ge 0$, $1 - (k + 1)\,\mathrm{infDist}(x, K) \le 1$, so `c_k x ≤ 1`.
3. **`infDist_cutoff_of_mem`:** If $x \in K$, then $\mathrm{infDist}(x, K) = 0$, so $c_k(x) = \max(0, 1) = 1$.
4. **`eventually_infDist_cutoff_eq_zero`:** Suppose $K$ is closed and nonempty and $x \notin K$. Because $K$ is nonempty, $\mathrm{infDist}(x, K) = 0$ would imply $x \in \overline{K} = K$ even in a pseudometric space, contradicting $x \notin K$. Hence $\delta := \mathrm{infDist}(x, K) > 0$, so by the Archimedean property $(k + 1)\delta \ge 1$ and hence $c_k(x) = 0$ for all sufficiently large $k \in \mathbb{N}$.
5. **`exists_continuous_tendsto_ae_eqOn_of_measure_zero`:** Since $(X, \rho)$ is a pseudometric space with a finite Borel measure and $f$ is measurable with $0 \le f \le M$ everywhere, $f$ is in $L^1(\rho)$. By Mathlib's density of bounded continuous functions in $L^p$ for finite Borel measures on pseudometric spaces (`MemLp.exists_boundedContinuous_eLpNorm_sub_le`), there exists a sequence of bounded continuous functions $g_n \to f$ in $L^1(\rho)$, hence in measure, and thus a subsequence $g_{n_k} \to f$ $\rho$-a.e. Since $K$ is nonempty, pick $x_0 \in K$; then $0 \le f(x_0) \le M$ gives $M \ge 0$ (and $0 \le G(x_0) \le M_G$ gives $M_G \ge 0$). Define the continuous truncation $\tilde{g}_k(x) = \max(0, \min(g_{n_k}(x), M)) \in [0, M] \subseteq [0, \max(M, M_G)]$ and set
   $$F_k(x) = (1 - c_k(x))\,\tilde{g}_k(x) + c_k(x)\,G(x).$$
   Each $F_k$ is continuous as a combination of continuous functions; since $c_k(x) \in [0, 1]$ and $\tilde{g}_k(x), G(x) \in [0, \max(M, M_G)]$, we have $0 \le F_k(x) \le \max(M, M_G)$ everywhere. For $x \in K$, $c_k(x) = 1$ gives $F_k(x) = G(x)$. Since $\rho(K) = 0$, $\rho$-almost every $x \in X$ satisfies both $x \notin K$ and $g_{n_k}(x) \to f(x)$; for every such $x$, item 4 gives $c_k(x) = 0$ eventually, so $F_k(x) = \tilde{g}_k(x) \to \max(0, \min(f(x), M)) = f(x)$.

## Comparison

1. **Project-lemma compliance (`plan.md` section 7, 22 November 2026 ruling):**
   - Front matter carries `project-lemma`; Fidelity states plainly that no printed source states these results in this form; and the proof sketch above verifies every claim as written.
2. **Note against Lean:**
   - All 6 Lean declarations in `Challenges/AnalysisBase/Lp/CutoffContinuousApprox.lean:18-56` match items 1–3 of the Statement verbatim.
   - Both the Statement and Fidelity accurately record Mathlib's `infDist x ∅ = 0` convention (making `K.Nonempty` essential in items 2 and 3, and explaining why items 1 hold unconditionally).
   - Non-normalized finite Borel measure `ρ`, Borel measurability of `f`, boundedness of `f` and `G`, uniform bound `max M MG` in `n`, prescribed trace `F n x = G x` on `K`, and $\rho$-a.e. pointwise convergence match exactly.
3. **Constants, witnesses, vacuity, and junk values:**
   - **Constants and witnesses:** Existential sequence `F : ℕ → X → ℝ` in `exists_continuous_tendsto_ae_eqOn_of_measure_zero` has the explicit uniform range `[0, max M MG]` and trace `G` on `K`.
   - **Vacuity:** Non-vacuous, witnessed by $X = \mathbb{R}$, $\rho = \mathrm{volume}|_{(0, 1)}$, $K = \{0\}$, $f \equiv 1$, $M = 1$, $G \equiv 0$, $M_G = 0$ (and $F_n \equiv c_n \cdot 0 + (1 - c_n) \cdot 1$).
   - **Junk values:** Statement explicitly discloses `infDist x ∅ = 0`; `K.Nonempty` rules it out wherever needed (`eventually_infDist_cutoff_eq_zero`, `exists_continuous_tendsto_ae_eqOn_of_measure_zero`). No integrals, derivatives, suprema, or divisions appear.
4. **Coherence:** `mfg.py coherence` reports no mechanical warnings for `Lp-Cutoff-Continuous-Approx`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type*}`, `[MeasurableSpace X]` | typing | Ambient type and measurable space instance needed to state Borel measurability and measures. |
| `[PseudoMetricSpace X]`, `[BorelSpace X]` | ruled (plan.md section 7) | Pseudometric and Borel structure for `infDist` cutoffs and continuous approximation on `(X, ρ)`. |
| `(K : Set X)` / `{K : Set X}` | ruled (plan.md section 7) | Target set for the distance cutoff $c_k(x)$ in all 6 declarations. |
| `(k : ℕ)` | ruled (plan.md section 7) | Cutoff index $k \in \mathbb{N}$ in the cutoff lemmas. |
| `(x : X)` / `{x : X}` | ruled (plan.md section 7) | Evaluation point in the pointwise cutoff lemmas. |
| `(hx : x ∈ K)` | ruled (plan.md section 7) | Membership hypothesis in `infDist_cutoff_of_mem`. |
| `(hK : IsClosed K)`, `(hne : K.Nonempty)` | ruled (plan.md section 7) | Closedness and nonemptiness of `K` in `eventually_infDist_cutoff_eq_zero` and `exists_continuous_tendsto_ae_eqOn_of_measure_zero`. |
| `(hx : x ∉ K)` | ruled (plan.md section 7) | Complement condition ensuring `infDist x K > 0` in `eventually_infDist_cutoff_eq_zero`. |
| `(ρ : Measure X)`, `[IsFiniteMeasure ρ]` | ruled (plan.md section 7) | Finite Borel measure on $X$ in `exists_continuous_tendsto_ae_eqOn_of_measure_zero`. |
| `{f : X → ℝ}`, `(hf : Measurable f)`, `(hf0 : ∀ x, 0 ≤ f x)`, `{M : ℝ}`, `(hfM : ∀ x, f x ≤ M)` | ruled (plan.md section 7) | Bounded nonnegative Borel measurable target function $f$ in $0 \le f \le M$. |
| `(hρK : ρ K = 0)` | ruled (plan.md section 7) | Null-measure hypothesis on `K` so $c_k \to 0$ $\rho$-a.e. |
| `{G : X → ℝ}`, `(hG : Continuous G)`, `(hG0 : ∀ x, 0 ≤ G x)`, `{MG : ℝ}`, `(hGM : ∀ x, G x ≤ MG)` | ruled (plan.md section 7) | Bounded nonnegative continuous boundary trace $G$ on $K$ in $0 \le G \le M_G$. |
