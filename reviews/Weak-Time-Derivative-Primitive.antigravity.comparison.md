Verdict: PASS

# Audit Comparison: Weak-Time-Derivative-Primitive

- **Note:** `vault/AnalysisBase/Sobolev/Weak-Time-Derivative-Primitive.md`
- **Lean declarations:** `AnalysisBase.Sobolev.ae_eq_primitive_of_weak`, `AnalysisBase.Sobolev.nonneg_of_ae_nonneg_of_continuousOn`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.WeakTimeDerivativePrimitive` (`Challenges/AnalysisBase/Sobolev/WeakTimeDerivativePrimitive.lean:21-34`)
- **Fingerprint:** `c4a2b1c3fc85605b106af9aeedb6cd9f98936b320189de466a4245174b75efcd`
- **Source:** Project lemma (`project-lemma` tag in front matter, `sources: []`). No printed source states these results in this form (`plan.md` section 7, 22 November 2026 ruling).

## Source Reconstruction

The note carries the `project-lemma` tag in its front matter and `sources: []`, and its Fidelity section states plainly that no printed source states these results in this form: they are project lemmas of one-variable calculus adapted from an earlier formalization in this project (`plan.md` section 7, 22 November 2026 ruling).

## Proof Sketch (`project-lemma` verification)

1. **`ae_eq_primitive_of_weak`:** Let $R(s) = F_0 + \int_{(0, s)} B(r)\,dr$. Notice that for any $s \in (0, T)$, $(0, s) \subseteq (0, T)$, so `B` is integrable on $(0, s)$ by `hB`. Let $c : \mathbb{R} \to \mathbb{R}$ be any smooth (hence $C^0$ / $C^1$) function with `HasCompactSupport c` and `tsupport c ⊆ Set.Ioo 0 T`. Define
   $$\zeta(s) = -\int_{(s, T)} c(t)\,dt = \int_T^s c(t)\,dt \qquad (s \in \mathbb{R}).$$
   Since $c$ is continuous and compactly supported inside $(0, T)$, $\zeta \in C^1(\mathbb{R})$ with `deriv ζ = c`, `HasCompactSupport (deriv ζ)`, `tsupport (deriv ζ) ⊆ Set.Ioo 0 T`, $\zeta(T) = 0$, and $\zeta(0) = -\int_{(0, T)} c(s)\,ds$. Moreover, $\zeta$ and $c = \zeta'$ are bounded and continuous on $\mathbb{R}$, so `hF` and `hB` imply that $c \cdot F$, $\zeta \cdot B$, and $(s, r) \mapsto c(s) B(r) \mathbf{1}_{0 < r < s}$ are integrable on $(0, T)$ and $(0, T) \times (0, T)$, respectively. Applying Fubini's theorem gives
   $$\int_{(0, T)} c(s) R(s)\,ds = F_0 \int_{(0, T)} c(s)\,ds + \int_{(0, T)} B(r)\Bigl(\int_{(r, T)} c(s)\,ds\Bigr)\,dr = -\zeta(0) F_0 - \int_{(0, T)} \zeta(r) B(r)\,dr.$$
   Adding this identity to hypothesis `h` for $\zeta$ yields
   $$\int_{(0, T)} c(s)\bigl(F(s) - R(s)\bigr)\,ds = 0$$
   for every compactly supported continuous/smooth test $c$ with support in $(0, T)$. By the fundamental lemma of the calculus of variations on the open set $(0, T)$ (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), $F(s) = R(s)$ for Lebesgue-a.e. $s \in (0, T)$.
2. **`nonneg_of_ae_nonneg_of_continuousOn`:** Suppose for contradiction that $F(t_0) < 0$ for some $t_0 \in [0, T]$. Since `hc : ContinuousOn F (Set.Icc 0 T)` and `hT : 0 < T`, there exists $\delta > 0$ such that $F(t) < 0$ for all $t \in [0, T] \cap (t_0 - \delta, t_0 + \delta)$. The intersection $U = (0, T) \cap (t_0 - \delta, t_0 + \delta)$ is a nonempty open interval (containing $t_0$ if $0 < t_0 < T$, $(0, \min(T, \delta))$ if $t_0 = 0$, and $(\max(0, T - \delta), T)$ if $t_0 = T$) because $0 < T$, hence has strictly positive Lebesgue measure. Yet $F < 0$ on $U \subseteq (0, T)$, contradicting `hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ F t`.

## Comparison

1. **Project-lemma compliance (`plan.md` section 7, 22 November 2026 ruling):**
   - Front matter carries `project-lemma`; Fidelity states plainly that no printed source states these results in this form; and the proof sketch above verifies both claims as written.
2. **Note against Lean:**
   - All parameters, hypotheses, and conclusions in `Challenges/AnalysisBase/Sobolev/WeakTimeDerivativePrimitive.lean:21-34` match items 1–2 of the Statement verbatim.
   - In `ae_eq_primitive_of_weak`, `tsupport (deriv ζ) ⊆ Set.Ioo 0 T` avoids the `HasCompactSupport` on restricted-measure trap, and `ContDiff ℝ 1 ζ` ensures `deriv ζ` is the true classical derivative.
   - In `nonneg_of_ae_nonneg_of_continuousOn`, `hT : 0 < T` rules out the degenerate singleton $[0, 0] = \{0\}$ (where $(0, 0) = \emptyset$ and `F(0) = -1` would be a counterexample) and matches the Statement (`Let T > 0`).
3. **Constants, witnesses, vacuity, and junk values:**
   - **Constants and witnesses:** No existential constants or witnesses appear.
   - **Vacuity:** Non-vacuous, witnessed by $T = 1$, $F \equiv 0$, $B \equiv 0$, and $F_0 = 0$.
   - **Junk values:** Both `F` and `B` are assumed `IntegrableOn ... (Ioo 0 T)`, and `ζ`, `deriv ζ` are continuous with `deriv ζ` compactly supported in `(0, T)`, so all integrals are of genuinely integrable functions and for $s \in (0, T)$ we have `Ioo 0 s ⊆ Ioo 0 T`; `deriv ζ` is never a default $0$ because `ContDiff ℝ 1 ζ` guarantees differentiability everywhere.
4. **Coherence:** `mfg.py coherence` reports no mechanical warnings for `Weak-Time-Derivative-Primitive`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{T : ℝ}` | ruled (plan.md section 7) | Terminal time $T$ in both declarations of the project lemma. |
| `(hT : 0 < T)` | ruled (plan.md section 7) | Positivity $T > 0$ (essential in item 2 so `(0, T)` meets every neighborhood of `[0, T]`). |
| `{F B : ℝ → ℝ}` | ruled (plan.md section 7) | Real-valued functions on $\mathbb{R}$ in `ae_eq_primitive_of_weak` (and `{F : ℝ → ℝ}` in item 2). |
| `{F0 : ℝ}` | ruled (plan.md section 7) | Prescribed initial value $F_0 \in \mathbb{R}$ at $t = 0$. |
| `(hF : IntegrableOn F (Ioo 0 T))`, `(hB : IntegrableOn B (Ioo 0 T))` | ruled (plan.md section 7) | Integrability of $F$ and $B$ on $(0, T)$, ensuring genuine Bochner integrals on $(0, T)$ and $(0, s)$. |
| `(h : ∀ ζ : ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport (deriv ζ) → tsupport (deriv ζ) ⊆ Ioo 0 T → ζ T = 0 → (∫ s in Ioo 0 T, deriv ζ s * F s + ζ s * B s) + ζ 0 * F0 = 0)` | ruled (plan.md section 7) | Weak time-derivative identity with initial boundary term $\zeta(0) F_0$ against $C^1$ tests vanishing at $T$ with compactly supported derivative inside $(0, T)$. |
| `(hc : ContinuousOn F (Icc 0 T))` | ruled (plan.md section 7) | Continuity of $F$ on the closed interval $[0, T]$ in `nonneg_of_ae_nonneg_of_continuousOn`. |
| `(hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ F t)` | ruled (plan.md section 7) | Almost everywhere nonnegativity of $F$ on $(0, T)$ in `nonneg_of_ae_nonneg_of_continuousOn`. |
