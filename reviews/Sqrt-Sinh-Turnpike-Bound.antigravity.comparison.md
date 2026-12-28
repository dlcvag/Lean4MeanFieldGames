Verdict: PASS

## Source & Premises Reconstruction

The note `vault/AnalysisBase/TimeSpaces/Sqrt-Sinh-Turnpike-Bound.md` is tagged `project-lemma` with `sources: []` (adapted from a private formalization of a paper by the author, per `plan.md`, section 7). Its statement defines the scope:
- Let $T > 0$, $\mu > 0$, let $I \subseteq \mathbb{R}$ be open with $[0, T] \subseteq I$, and let $u : \mathbb{R} \to \mathbb{R}$ be of class $C^2$ on $I$.
- Let $w : \mathbb{R} \to \mathbb{R}$.
- Assume on $[0, T]$: $u \ge 0$, $w \ge 0$, $(u')^2 \le 4 u w$, and $u'' \ge 2(w + \mu^2 u)$, where $u'$ and $u''$ denote the first and second derivatives of $u$.
- Then for $t \in [0, T]$:
  $$\sqrt{u(t)} \le \frac{\sinh(\mu(T - t))}{\sinh(\mu T)} \sqrt{u(0)} + \frac{\sinh(\mu t)}{\sinh(\mu T)} \sqrt{u(T)}.$$

## Comparison: Vault Note vs. Lean Declaration

In `Challenges/AnalysisBase/TimeSpaces/SinhComparison.lean`:
- `sqrt_sinh_turnpike_bound {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) {I : Set ℝ} (hI : IsOpen I) (hIT : Icc 0 T ⊆ I) {u w : ℝ → ℝ} (hu_cd : ContDiffOn ℝ 2 u I) (hu_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hw_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ w t) (hcs : ∀ t ∈ Icc 0 T, (deriv u t) ^ 2 ≤ 4 * u t * w t) (hode : ∀ t ∈ Icc 0 T, 2 * (w t + μ ^ 2 * u t) ≤ deriv (deriv u) t) : ∀ t ∈ Icc 0 T, Real.sqrt (u t) ≤ (Real.sinh (μ * (T - t)) / Real.sinh (μ * T)) * Real.sqrt (u 0) + (Real.sinh (μ * t) / Real.sinh (μ * T)) * Real.sqrt (u T)`

Every binder and hypothesis matches the vault note literally.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{T μ : ℝ}` | ruled (plan.md, section 7, project lemma) | Interval length $T$ and decay rate $\mu$ stated in the note. |
| `(hT : 0 < T)` | ruled (plan.md, section 7, project lemma) | Strict positivity $T > 0$ stated in the note; keeps $\sinh(\mu T) > 0$. |
| `(hμ : 0 < μ)` | ruled (plan.md, section 7, project lemma) | Strict positivity $\mu > 0$ stated in the note; keeps $\sinh(\mu T) > 0$. |
| `{I : Set ℝ}` | ruled (plan.md, section 7, project lemma) | Domain set $I \subseteq \mathbb{R}$ stated in the note. |
| `(hI : IsOpen I)` | ruled (plan.md, section 7, project lemma) | Openness of $I$ stated in the note; makes `ContDiffOn` derivatives genuine at $0$ and $T$. |
| `(hIT : Icc 0 T ⊆ I)` | ruled (plan.md, section 7, project lemma) | Inclusion $[0, T] \subseteq I$ stated in the note. |
| `{u w : ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Functions $u$ and $w$ stated in the note. |
| `(hu_cd : ContDiffOn ℝ 2 u I)` | ruled (plan.md, section 7, project lemma) | $C^2$ regularity of $u$ on $I$ stated in the note. |
| `(hu_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ u t)` | ruled (plan.md, section 7, project lemma) | Nonnegativity $u \ge 0$ on $[0, T]$ stated in the note; makes `Real.sqrt` genuine. |
| `(hw_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ w t)` | ruled (plan.md, section 7, project lemma) | Nonnegativity $w \ge 0$ on $[0, T]$ stated in the note. |
| `(hcs : ∀ t ∈ Icc 0 T, (deriv u t) ^ 2 ≤ 4 * u t * w t)` | ruled (plan.md, section 7, project lemma) | Cauchy-Schwarz style bound $(u')^2 \le 4 u w$ on $[0, T]$ stated in the note. |
| `(hode : ∀ t ∈ Icc 0 T, 2 * (w t + μ ^ 2 * u t) ≤ deriv (deriv u) t)` | ruled (plan.md, section 7, project lemma) | Differential inequality $u'' \ge 2(w + \mu^2 u)$ on $[0, T]$ stated in the note. |

## Vacuity, Junk Values, and Proof Sketch

- **Junk values:** `hI : IsOpen I`, `hIT : Icc 0 T ⊆ I`, and `hu_cd : ContDiffOn ℝ 2 u I` ensure `deriv u` and `deriv (deriv u)` are genuine derivatives on all of `[0, T]` (not zero-junk at endpoints). `hu_nonneg` ensures `Real.sqrt (u t)` is genuine (never `√(negative) = 0`). `hμ : 0 < μ` and `hT : 0 < T` ensure `Real.sinh (μ * T) > 0` (no division by zero).
- **Non-vacuity:** Non-vacuous; e.g., $u(t) = \cosh^2(\mu t)$ and $w(t) = \mu^2 \sinh^2(\mu t)$ satisfy $u \ge 0$, $w \ge 0$, $(u')^2 = 4 \mu^2 \cosh^2(\mu t)\sinh^2(\mu t) = 4 u w$, and $u'' = 2\mu^2(\cosh^2(\mu t) + \sinh^2(\mu t)) = 2(w + \mu^2 u)$.
- **Proof sketch:** For any $\delta > 0$, define $f_\delta(t) = \sqrt{u(t) + \delta^2}$. Since $u + \delta^2 \ge \delta^2 > 0$ on $[0, T]$ and $u$ is $C^2$ on open $I$, $f_\delta$ is $C^2$ on a neighborhood of $[0, T]$ with $f_\delta' = \frac{u'}{2 f_\delta}$ and
  $$f_\delta'' = \frac{2(u + \delta^2)u'' - (u')^2}{4(u + \delta^2)^{3/2}}.$$
  Using $(u')^2 \le 4 u w \le 4(u + \delta^2)w$ (as $w \ge 0$) and $u'' \ge 2(w + \mu^2 u)$ gives $2(u+\delta^2)u'' - (u')^2 \ge 4(u+\delta^2)\mu^2 u$, so $f_\delta'' \ge \mu^2 \frac{u}{f_\delta} \ge \mu^2 (f_\delta - \delta)$ (since $(f_\delta - \delta) f_\delta = u + \delta^2 - \delta \sqrt{u + \delta^2} \le u$ because $\delta \le \sqrt{u + \delta^2}$ when $u \ge 0$). Applying `sinh_turnpike_bound` (`[[Sinh-Turnpike-Bound]]`) to $V(t) = f_\delta(t) - \delta$ yields the bound for $\sqrt{u(t) + \delta^2} - \delta$, and letting $\delta \to 0^+$ yields the claim for $\sqrt{u(t)}$.
- **Mechanical warnings:** `mfg.py coherence` reports no warnings for this note.
