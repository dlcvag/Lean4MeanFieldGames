Verdict: PASS

## Source reconstruction (`project-lemma`)

`Gronwall-Bounded-Backward` (`vault/AnalysisBase/TimeSpaces/Gronwall-Bounded-Backward.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

If $T < 0$, then `Icc 0 T` is empty and the conclusion is vacuously true. If $T = 0$, then `t = 0`, `Ioc 0 0` is empty so the integral is $0$, and `hφ_rec` at $t = 0$ yields $\varphi(0) \le C_0 = C_0 e^{K(0 - 0)}$. Assume $T \ge 0$. By induction on $n \in \mathbb{N}$, we prove for all $t \in [0, T]$ that
$$\varphi(t) \le C_0 \sum_{k=0}^{n-1} \frac{\bigl(K(T - t)\bigr)^k}{k!} + M \frac{\bigl(K(T - t)\bigr)^n}{n!}.$$
- **Base case ($n = 0$):** This is `hφ_le_M` ($\varphi(t) \le M$ for all $t \in [0, T]$; note that neither $\varphi \ge 0$ nor $M \ge 0$ is needed).
- **Inductive step ($n \to n + 1$):** For $t \in [0, T]$, `(t, T] ⊆ (0, T]`, so `φ` is integrable on `Ioc t T` by `hφ_int`. Moreover `(t, T] ⊆ [0, T]`, where the continuous function $s \mapsto C_0 \sum_{k=0}^{n-1} \frac{(K(T-s))^k}{k!} + M \frac{(K(T-s))^n}{n!}$ dominates $\varphi(s)$ and is integrable on `Ioc t T`. Because $K \ge 0$ (`hK`), monotonicity of the Lebesgue integral (`setIntegral_mono_on`) applies directly regardless of the signs of $\varphi$ and $M$:
$$\varphi(t) \le C_0 + K \int_t^T \left(C_0 \sum_{k=0}^{n-1} \frac{\bigl(K(T-s)\bigr)^k}{k!} + M \frac{\bigl(K(T-s)\bigr)^n}{n!}\right) ds = C_0 \sum_{k=0}^{n} \frac{\bigl(K(T-t)\bigr)^k}{k!} + M \frac{\bigl(K(T-t)\bigr)^{n+1}}{(n+1)!}.$$
Taking $n \to \infty$ for fixed $t \in [0, T]$, the partial sums converge to $C_0 e^{K(T-t)}$ while $M \frac{(K(T-t))^n}{n!} \to 0$ (for every real $M$), yielding $\varphi(t) \le C_0 e^{K(T-t)}$.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/TimeSpaces/Gronwall-Bounded-Backward.md`):** States the backward Grönwall bound for a bounded-above function integrable on $(0, T]$ satisfying $\varphi(t) \le C_0 + K \int_{(t, T]} \varphi$ on $[0, T]$ with $C_0, K \ge 0$, without assuming continuity or nonnegativity of $\varphi$.
- **Challenge (`Challenges/AnalysisBase/TimeSpaces/BoundedGronwall.lean:30-34`):** Declares `AnalysisBase.TimeSpaces.gronwall_bounded_backward {T C₀ K M : ℝ} {φ : ℝ → ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K) (hφ_int : IntegrableOn φ (Ioc 0 T)) (hφ_le_M : ∀ t ∈ Icc 0 T, φ t ≤ M) (hφ_rec : ∀ t ∈ Icc 0 T, φ t ≤ C₀ + K * ∫ s in Ioc t T, φ s) : ∀ t ∈ Icc 0 T, φ t ≤ C₀ * Real.exp (K * (T - t))`.
- **Match:** Exact match between note and challenge statement.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $T = 1, C_0 = 1, K = 1, M = e, \varphi(t) = e^{1 - t}$ (and signed $\varphi(t) = -1, M = -1, C_0 = 0, K = 1$).
- **Junk values:** `hφ_int : IntegrableOn φ (Ioc 0 T)` prevents the Bochner integral on `Ioc t T ⊆ Ioc 0 T` from evaluating to `0` by non-integrability junk.
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{T C₀ K M : ℝ}` | ruled (plan.md section 7) | Horizon `T`, initial bound `C₀`, rate `K`, and upper bound `M` in the `project-lemma`. |
| `{φ : ℝ → ℝ}` | ruled (plan.md section 7) | Time-dependent real scalar function (no continuity or sign assumption). |
| `(hC₀ : 0 ≤ C₀)` | ruled (plan.md section 7) | Nonnegativity of constant term `C₀`. |
| `(hK : 0 ≤ K)` | ruled (plan.md section 7) | Nonnegativity of integral coefficient `K` needed for integral monotonicity. |
| `(hφ_int : IntegrableOn φ (Ioc 0 T))` | ruled (plan.md section 7) | Integrability on `(0, T]` ensuring integrals on `(t, T]` are non-junk. |
| `(hφ_le_M : ∀ t ∈ Icc 0 T, φ t ≤ M)` | ruled (plan.md section 7) | Pointwise upper bound on `[0, T]` anchoring the Picard iteration. |
| `(hφ_rec : ∀ t ∈ Icc 0 T, φ t ≤ C₀ + K * ∫ s in Ioc t T, φ s)` | ruled (plan.md section 7) | Backward integral Grönwall hypothesis on `[0, T]`. |
