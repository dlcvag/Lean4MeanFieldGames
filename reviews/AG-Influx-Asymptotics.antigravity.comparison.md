# Fidelity Audit: `AG-Influx-Asymptotics`

Verdict: PASS
Rechecked on 21 December 2026; `CrowdCollision.influx_smallRadius` (`MainTheorems.lean:352-358`, `docs/SPEC_CHANGES.md`, 21 Dec 2026) combines the two previously audited targets `influx_asymptotics` and `tendsto_influx_div` verbatim as one conjunction with no change in hypotheses or conclusions.
Rechecked on 15 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §3, Assumption A1 (`ass:local_regularity`, lines 424–434) and Lemma 3.1 (`lem:Fr_asymptotics`, lines 443–484), with §2 conventions $a^+ := \max\{a, 0\}$, $a^- := \max\{-a, 0\}$ (line 384) and $e(\theta) := (\cos\theta, \sin\theta)$ (line 391).

- **Standing assumptions (§2, line 362):** $\Omega \subset \mathbb{R}^2$ is a bounded simply connected domain with Lipschitz boundary (in particular open).
- **Assumption A1 (`ass:local_regularity`, lines 424–434):**
  - $v \in C^{1,\alpha}_{\mathrm{loc}}(\Omega; \mathbb{R}^2)$,
  - $m \in C^{0,1}_{\mathrm{loc}}(\Omega)$,
  - $m \ge 0$ on $\Omega$,
  - for some $\alpha \in (0, 1]$.
- **Influx (lines 437–440):** For $x \in \Omega$ and $0 < r < \operatorname{dist}(x, \partial\Omega)$,
  $$F_r(x) := \int_{\partial B_r(x)} m(y)\bigl(-(v(y) - v(x)) \cdot \nu(y)\bigr)^+ \, ds = \int_0^{2\pi} m(x + r e(\theta))\bigl(-(v(x + r e(\theta)) - v(x)) \cdot e(\theta)\bigr)^+ r \, d\theta.$$
- **Conclusions of Lemma 3.1 (lines 444–451):**
  1. For every compact $K \Subset \Omega$, with $\rho_K = \frac{1}{2}\operatorname{dist}(K, \partial\Omega)$, there exists $C$ (depending on $K, \rho_K, v, m, \alpha$, uniform on $K$) such that for all $x \in K$ and $0 < r < \rho_K$,
     $$\left|F_r(x) - r^2 m(x) \int_0^{2\pi} \bigl(e(\theta)^\top Dv(x) e(\theta)\bigr)^- \, d\theta\right| \le C r^{2+\alpha}.$$
  2. Consequently, for every $x \in \Omega$,
     $$\lim_{r \downarrow 0} \frac{F_r(x)}{\pi r^2} = \frac{m(x)}{\pi} \int_0^{2\pi} \bigl(e(\theta)^\top Dv(x) e(\theta)\bigr)^- \, d\theta.$$

## 2. Table of binders and hypotheses

The note now names the single headline theorem `CrowdCollision.influx_smallRadius`, which is the conjunction of the former `influx_asymptotics` and `tendsto_influx_div`, using the project structure `CrowdCollision.LocalRegularity` (6 fields) and definitions `influx`, `influxDensity`. Every binder, hypothesis, and field of `LocalRegularity` is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` (both theorems) | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(hΩ : IsOpen Ω)` (both theorems) | `standing` | Openness of $\Omega$ (§2, line 362; strictly weaker than bounded simply connected Lipschitz domain). |
| `{m : ℝ × ℝ → ℝ}` (both theorems) | `source` | Crowd density $m$ (Assumption A1, line 429). |
| `{v : ℝ × ℝ → ℝ × ℝ}` (both theorems) | `source` | Velocity field $v$ (Assumption A1, line 427). |
| `{α : ℝ≥0}` (both theorems) | `source` | Hölder exponent $\alpha$ (Assumption A1, line 433). |
| `(hA1 : LocalRegularity Ω m v α)` (both theorems) | `source` | Bundled Assumption A1 (`ass:local_regularity`, lines 424–434); its six fields are itemized below. |
| `LocalRegularity.alpha_pos : 0 < α` | `source` | $\alpha > 0$ (Assumption A1, line 433). |
| `LocalRegularity.alpha_le_one : α ≤ 1` | `source` | $\alpha \le 1$ (Assumption A1, line 433). |
| `LocalRegularity.contDiffOn : ContDiffOn ℝ 1 v Ω` | `source` | $v \in C^1(\Omega; \mathbb{R}^2)$, part of $v \in C^{1,\alpha}_{\mathrm{loc}}(\Omega; \mathbb{R}^2)$ (Assumption A1, line 427). |
| `LocalRegularity.holder : ∀ K ⊆ Ω, IsCompact K → ∃ C, HolderOnWith C α (fderiv ℝ v) K` | `source` | Local $\alpha$-Hölder continuity of $Dv$ on compact subsets of $\Omega$ (Assumption A1, line 427; sup-norm and Euclidean norm on $\mathbb{R} \times \mathbb{R}$ are equivalent). |
| `LocalRegularity.lipschitz : ∀ K ⊆ Ω, IsCompact K → ∃ C, LipschitzOnWith C m K` | `source` | Local Lipschitz continuity of $m \in C^{0,1}_{\mathrm{loc}}(\Omega)$ on compact subsets of $\Omega$ (Assumption A1, line 429). |
| `LocalRegularity.nonneg : ∀ x ∈ Ω, 0 ≤ m x` | `source` | Nonnegativity $m \ge 0$ on $\Omega$ (Assumption A1, line 431). |
| `{K : Set (ℝ × ℝ)}` (`influx_asymptotics`) | `source` | Compact subset $K \Subset \Omega$ (Lemma 3.1, line 448). |
| `(hKΩ : K ⊆ Ω)` (`influx_asymptotics`) | `source` | $K \subseteq \Omega$ (Lemma 3.1, line 448). |
| `(hK : IsCompact K)` (`influx_asymptotics`) | `source` | Compactness of $K$ (Lemma 3.1, line 448). |
| `{ρ : ℝ}` (`influx_asymptotics`) | `source` | Uniformity radius bound $\rho$ (Lemma 3.1, lines 448 and 455). |
| `(hρ : 0 < ρ)` (`influx_asymptotics`) | `source` | Positivity of $\rho$ (Lemma 3.1, line 448). |
| `(hKρ : Metric.cthickening ρ K ⊆ Ω)` (`influx_asymptotics`) | `source` | Closed $\rho$-neighborhood of $K$ contained in $\Omega$ (generalizes $\rho_K = \frac{1}{2}\operatorname{dist}_{\mathrm{Eucl}}(K, \partial\Omega)$ from lines 448 and 455–458; since $\operatorname{dist}_{\mathrm{Eucl}}(z, x) \le \sqrt{2}\operatorname{dist}_{\sup}(z, x)$ and $\sqrt{2}/2 < 1$, $\rho_K$ satisfies `Metric.cthickening ρ_K K ⊆ Ω`, and this formulation also covers $\Omega = \mathbb{R}^2$). |
| `{x : ℝ × ℝ}` (`tendsto_influx_div`) | `source` | Evaluation point $x \in \Omega$ (Lemma 3.1, line 444). |
| `(hx : x ∈ Ω)` (`tendsto_influx_div`) | `source` | Membership $x \in \Omega$ (Lemma 3.1, line 444). |

## 3. Constants and witnesses in the conclusion

In `influx_asymptotics`, the existential constant `C : ℝ` is quantified outside `∀ x ∈ K, ∀ r, 0 < r → r < ρ`, so it is uniform in $x \in K$ and $r \in (0, \rho)$ and may depend only on $\Omega, m, v, \alpha, K, \rho$, matching Lemma 3.1 (lines 448 and 483). `tendsto_influx_div` has no existential constants.

## 4. Source against note

- Every premise of Assumption A1 and Lemma 3.1 is faithfully captured, with $\Omega$ generalized to any open subset of $\mathbb{R}^2$ and the uniformity radius generalized from $\rho_K = \frac{1}{2}\operatorname{dist}(K, \partial\Omega)$ to any $\rho > 0$ with `Metric.cthickening ρ K ⊆ Ω` (which strictly subsumes $\rho_K$ because $\sqrt{2}/2 < 1$).
- Both the uniform asymptotic bound (`eq:Fr_asymptotics`) and the pointwise limit $\lim_{r \downarrow 0} F_r(x)/(\pi r^2)$ are stated and proved.

## 5. Note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Influx-Asymptotics.md`, the headline challenge signature `influx_smallRadius` in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:352-358`, and its proof in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean` (combining `influx_asymptotics` and `tendsto_influx_div` from `Influx.lean`) agree completely.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $\Omega = \mathbb{R}^2$, $m \equiv 1$, $v(x, y) = (-x, -y)$, $\alpha = 1$).
- **Junk values:** Since $\Omega$ is open and $v \in C^1(\Omega)$, `fderiv ℝ v x` is the genuine Fréchet derivative at every $x \in \Omega$. For $x \in K$ and $0 < r < \rho$ with `Metric.cthickening ρ K ⊆ Ω`, the circle $x + r e(\theta)$ lies inside `Metric.cthickening ρ K ⊆ Ω` (as $\max(|\cos\theta|, |\sin\theta|) \le 1$), so $m$ and $v$ are continuous on it and the interval integrals in `influx` and `influxDensity` are genuine. Since $r > 0$, `r ^ (2 + (α : ℝ))` is genuine.
- **Definitions:** `influx`, `influxDensity`, `ePlane`, `dotPlane`, and `LocalRegularity` match §2–3 verbatim.
- **Readability:** Clean and natural.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1859 notes, 0 problems` and no warnings for `AG-Influx-Asymptotics`.
