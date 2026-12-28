Verdict: PASS

Note: `Power-Convexity-Criterion` (`vault/AnalysisBase/Convex/Power-Convexity-Criterion.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states this form).
Challenge: `Challenges/AnalysisBase/Convex/PowerLogCriteria.lean` (`AnalysisBase.Convex.convexOn_rpow_of_mul_deriv2_ge`, `AnalysisBase.Convex.concaveOn_rpow_of_mul_deriv2_ge`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states it in this form, the comparison checks the note's `## Statement` against both Lean declarations together with a proof sketch:
- Premises stated in `vault/AnalysisBase/Convex/Power-Convexity-Criterion.md`:
  - $T \ge 0$, $I \subseteq \mathbb{R}$ open with $[0, T] \subseteq I$;
  - $F : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $I$ with $F(t) > 0$ for all $t \in I$;
  - $a \in \mathbb{R}$ satisfies $F(t)F''(t) + (a - 1)F'(t)^2 \ge 0$ for all $t \in (0, T)$.
- Conclusions:
  - if $a \ge 0$ (`convexOn_rpow_of_mul_deriv2_ge`), then $t \mapsto F(t)^a$ is convex on $[0, T]$;
  - if $a \le 0$ (`concaveOn_rpow_of_mul_deriv2_ge`), then $t \mapsto F(t)^a$ is concave on $[0, T]$.
- **Proof sketch:** If $T = 0$, $[0, T] = \{0\}$ is a singleton, so both convexity and concavity hold trivially. For $T > 0$, since $I$ is open containing $[0, T]$ and $F > 0$ is $C^2$ on $I$, the power $g(t) = F(t)^a$ is $C^2$ on $I$ (hence continuous on $[0, T]$ and twice differentiable on $I \supseteq (0, T)$) with $g''(t) = a F(t)^{a - 2}(F(t)F''(t) + (a - 1)F'(t)^2)$ by `Second-Derivative-Of-Rpow`. Since $F(t)^{a - 2} > 0$, $g''(t) \ge 0$ on $(0, T)$ when $a \ge 0$ (giving `ConvexOn ℝ (Icc 0 T) g`) and $g''(t) \le 0$ on $(0, T)$ when $a \le 0$ (giving `ConcaveOn ℝ (Icc 0 T) g`).

## Binders and hypotheses

Both declarations share the binders below except for the sign of `a` (`0 ≤ a` in `convexOn_rpow_of_mul_deriv2_ge` and `a ≤ 0` in `concaveOn_rpow_of_mul_deriv2_ge`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{T a : ℝ}` | ruled (plan.md, section 7, project lemma) | Interval upper endpoint $T$ and power exponent $a$ in `## Statement` |
| `(_hT : 0 ≤ T)` | ruled (plan.md, section 7, project lemma) | Matches $T \ge 0$ in `## Statement` |
| `(ha : 0 ≤ a)` / `(ha : a ≤ 0)` | ruled (plan.md, section 7, project lemma) | Splits the convexity ($a \ge 0$) and concavity ($a \le 0$) cases of `## Statement` across the two theorems |
| `{I : Set ℝ}` | ruled (plan.md, section 7, project lemma) | Open ambient interval/set $I \subseteq \mathbb{R}$ |
| `(hI : IsOpen I)` | ruled (plan.md, section 7, project lemma) | Matches $I$ open |
| `(hIT : Icc 0 T ⊆ I)` | ruled (plan.md, section 7, project lemma) | Matches $[0, T] \subseteq I$ |
| `{F : ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Function $F : \mathbb{R} \to \mathbb{R}$ |
| `(hF_cd : ContDiffOn ℝ 2 F I)` | ruled (plan.md, section 7, project lemma) | Matches $F \in C^2(I)$ |
| `(hF_pos : ∀ t ∈ I, 0 < F t)` | ruled (plan.md, section 7, project lemma) | Matches $F > 0$ on $I$ |
| `(hineq : ∀ t ∈ Ioo 0 T, 0 ≤ F t * deriv (deriv F) t + (a - 1) * (deriv F t) ^ 2)` | ruled (plan.md, section 7, project lemma) | Matches $F(t)F''(t) + (a - 1)F'(t)^2 \ge 0$ for all $t \in (0, T)$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** `convexOn_rpow_of_mul_deriv2_ge` states `ConvexOn ℝ (Icc 0 T) (fun t ↦ (F t) ^ a)` and `concaveOn_rpow_of_mul_deriv2_ge` states `ConcaveOn ℝ (Icc 0 T) (fun t ↦ (F t) ^ a)`, covering every $a \in \mathbb{R}$ cleanly.
- **Junk values:** On open `I ⊇ Icc 0 T`, `hF_cd` ensures `deriv F t` and `deriv (deriv F) t` are genuine derivatives, and `hF_pos` ensures `F t > 0` so `(F t) ^ a` is smooth for all $a \in \mathbb{R}$.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $F(t) = 1 + t$ on $I = (0, \infty)$, $T = 1$, $a = 2$ for convexity and $a = -1$ with $F(t) = e^t$ or concave power cases).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Power-Convexity-Criterion`.
