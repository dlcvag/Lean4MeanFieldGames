Verdict: PASS

Note: `Material-Derivative-Divergence-Commutator` (`vault/AnalysisBase/Domains/Material-Derivative-Divergence-Commutator.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states it in this form).
Challenge: `Challenges/AnalysisBase/Domains/TorusVectorCalculus.lean` (`AnalysisBase.Domains.matDeriv_divVec`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states this identity in the present form, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/AnalysisBase/Domains/Material-Derivative-Divergence-Commutator.md`:
  - $I \subseteq \mathbb{R}$ is open;
  - $v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$ is $C^2$ on $I \times \mathbb{R}^d$;
  - $t \in I$ and $x \in \mathbb{R}^d$.
- Conclusion:
  $$D_t(\operatorname{div} v)(t, x) = \operatorname{div}(D_t v)(t, x) - \operatorname{tr}\bigl((Dv(t, x))^2\bigr).$$
- **Proof sketch:** Since $v \in C^2(I \times \mathbb{R}^d)$ on open $I \times \mathbb{R}^d$, all first and second space/time partial derivatives of every component $v_i$ exist and mixed second derivatives commute. Thus
  $$\operatorname{div}(D_t v) = \sum_{i=1}^d \partial_i\Bigl(\partial_t v_i + \sum_{j=1}^d v_j \partial_j v_i\Bigr) = \partial_t\Bigl(\sum_{i=1}^d \partial_i v_i\Bigr) + \sum_{i,j=1}^d \partial_i v_j \, \partial_j v_i + \sum_{j=1}^d v_j \partial_j\Bigl(\sum_{i=1}^d \partial_i v_i\Bigr) = D_t(\operatorname{div} v) + \operatorname{tr}\bigl((Dv)^2\bigr).$$

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md, section 7, project lemma) | Spatial dimension $d$ of `EuclideanSpace ℝ (Fin d)` in `## Statement` |
| `{v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}` | ruled (plan.md, section 7, project lemma) | Velocity field $v$ on $\mathbb{R} \times \mathbb{R}^d$ |
| `{I : Set ℝ} (hI : IsOpen I)` | ruled (plan.md, section 7, project lemma) | Open time set $I \subseteq \mathbb{R}$ |
| `(hv : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | Matches $v \in C^2(I \times \mathbb{R}^d)$ |
| `{t : ℝ} (ht : t ∈ I) (x : EuclideanSpace ℝ (Fin d))` | ruled (plan.md, section 7, project lemma) | Evaluation point $(t, x) \in I \times \mathbb{R}^d$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** States `matDeriv (fun τ y => divVec (v τ) y) v t x = divVec (matDerivVec v v t) x - (jac v t x * jac v t x).trace`, matching `## Statement` identically.
- **Junk values:** On open `I ×ˢ univ`, `hv : ContDiffOn ℝ 2` makes all first and second derivatives (`dtVec`, `partialDeriv`, `divVec`, `jac`, `matDeriv`, `matDerivVec`) genuine classical derivatives without zero fallbacks.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $d = 1$, $v(t, x) = x_1^2/2$ or $v(t, x) = (\sin(2\pi x_1), 0, \dots)$).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Material-Derivative-Divergence-Commutator`.
