# Fidelity audit: Caratheodory-Measurable-Version

Rechecked on 4 December 2026; the statement is unchanged.

**Note:** `vault/AnalysisBase/Lp/Caratheodory-Measurable-Version.md`
**Lean:** `AnalysisBase.Lp.exists_measurable_ae_eq_of_caratheodory`
**Challenge:** `Challenges.AnalysisBase.Lp.CaratheodoryVersion`
**Auditor:** `antigravity` (`antigravity-audit-1`)

## Premises first (from the source)

**Source:** Ekeland–Temam, *Convex Analysis and Variational Problems* (SIAM Classics, 1999; `literature/books/foundations/EkelandTemam1999.pdf`), Chapter VIII, §1, Definition 1.1 (printed p. 232), Definition 1.2 and Proposition 1.1 (printed p. 234).

From the source:
- **Standing assumptions of Ch. VIII §1:** $\Omega \subseteq \mathbb{R}^n$ is an open set equipped with Lebesgue measure; $B \subseteq \mathbb{R}^p$ is a Borel subset.
- **Definition 1.2 (Carathéodory function):** A mapping $f : \Omega \times B \to \overline{\mathbb{R}}$ is a Carathéodory function if:
  - (1.6) for almost all $x \in \Omega$, $f(x, \cdot)$ is continuous on $B$;
  - (1.7) for all $a \in B$, $f(\cdot, a)$ is (Lebesgue) measurable on $\Omega$.
- **Definition 1.1 (normal integrand):** $f : \Omega \times B \to \overline{\mathbb{R}}$ is a normal integrand if:
  - (1.1) for almost all $x \in \Omega$, $f(x, \cdot)$ is lower semicontinuous on $B$;
  - (1.2) there exists a Borel function $\tilde{f} : \Omega \times B \to \overline{\mathbb{R}}$ such that $\tilde{f}(x, \cdot) = f(x, \cdot)$ for almost all $x \in \Omega$.
- **Proposition 1.1:** Every Carathéodory function is a normal integrand. Since continuity implies lower semicontinuity, the non-trivial content is (1.2): existence of a jointly Borel $\tilde{f} : \Omega \times B \to \overline{\mathbb{R}}$ such that $\tilde{f}(x, \cdot) = f(x, \cdot)$ (as functions on $B$) for almost all $x \in \Omega$.

## Proof sketch of the generalized statement (`plan.md` section 14)

The Lean statement generalizes the source from $(\Omega, \text{Leb})$, Borel $B \subseteq \mathbb{R}^p$, and $\overline{\mathbb{R}}$ to an arbitrary measure space $(X, \mu)$, any separable metrizable space $S$ whose $\sigma$-algebra contains the open sets (`OpensMeasurableSpace S`), and any pseudo-metrizable Borel space $\beta$ with a distinguished point `0 : β`.

Proof sketch:
- If $S$ is empty, `Function.uncurry f` has empty domain, so $g = f$ is trivially jointly measurable and equals $f$ everywhere.
- Otherwise, since $S$ is second-countable, it has a countable dense subset $D \subseteq S$. For each $d \in D$, `hmeas d` yields a measurable function $F_d : X \to \beta$ and a measurable $\mu$-null set $N_d$ such that $f(x, d) = F_d(x)$ for all $x \notin N_d$. Likewise `hcont` yields a measurable $\mu$-null set $N_c$ such that $f(x, \cdot)$ is continuous for all $x \notin N_c$.
- Set $N = N_c \cup \bigcup_{d \in D} N_d$. Because $D$ is countable, $N$ is measurable and $\mu(N) = 0$.
- Define $g(x, s) = 0$ if $x \in N$ and $g(x, s) = f(x, s)$ if $x \notin N$. Then:
  1. For all $x \notin N$, $g(x, \cdot) = f(x, \cdot)$ on $S$, so $g(x, \cdot) = f(x, \cdot)$ for $\mu$-a.e. $x$.
  2. For every $x \in X$, $g(x, \cdot)$ is continuous (constant $0$ on $N$, equal to continuous $f(x, \cdot)$ off $N$).
  3. For each $d \in D$, $g(\cdot, d)$ equals $0$ on $N$ and $F_d$ off $N$, hence is measurable.
  4. For arbitrary $s \in S$, choose $d_n \in D$ with $d_n \to s$ (using metrizability of $S$). For every $x \in X$, $g(x, d_n) \to g(x, s)$ by continuity of $g(x, \cdot)$. Because $\beta$ is pseudo-metrizable with its Borel $\sigma$-algebra, the pointwise limit $g(\cdot, s)$ is measurable.
  5. Finally, a function $g : X \times S \to \beta$ that is measurable in $x$ for every $s$ and continuous in $s$ for every $x$, with $S$ separable metrizable and `OpensMeasurableSpace S` and $\beta$ pseudo-metrizable Borel, is jointly measurable for the product $\sigma$-algebra (approximating $s \mapsto g(x, s)$ via a measurable partition induced by balls around $D$ of radius $1/n$, and taking the pointwise limit as $n \to \infty$, which is Mathlib's `measurable_uncurry_of_continuous_of_measurable`).

## Table of binders

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type u_1}` | `typing` | Base space type |
| `{S : Type u_2}` | `typing` | Parameter space type |
| `{β : Type u_3}` | `typing` | Target space type |
| `[MeasurableSpace X]` | `typing` | Measurable structure on `X` |
| `[TopologicalSpace β]` | `typing` | Topology on `β` |
| `[TopologicalSpace.PseudoMetrizableSpace β]` | `ruled` | Generalization of $\overline{\mathbb{R}}$ in Ekeland–Temam Ch. VIII §1 Prop. 1.1 under `plan.md` section 14 (verified by proof sketch above) |
| `[MeasurableSpace β]` | `typing` | Measurable structure on `β` |
| `[BorelSpace β]` | `standing` | Borel $\sigma$-algebra on the target (as on $\overline{\mathbb{R}}$ in Ekeland–Temam) |
| `[TopologicalSpace S]` | `typing` | Topology on `S` |
| `[TopologicalSpace.MetrizableSpace S]` | `ruled` | Generalization of Borel $B \subseteq \mathbb{R}^p$ under `plan.md` section 14 (verified by proof sketch above) |
| `[SecondCountableTopology S]` | `ruled` | Generalization of Borel $B \subseteq \mathbb{R}^p$ (separability) under `plan.md` section 14 (verified by proof sketch above) |
| `[MeasurableSpace S]` | `typing` | Measurable structure on `S` |
| `[OpensMeasurableSpace S]` | `ruled` | Generalization of Borel $B \subseteq \mathbb{R}^p$ under `plan.md` section 14 (verified by proof sketch above) |
| `[Zero β]` | `ruled` | Generalization of $\overline{\mathbb{R}}$ (which has $0$) under `plan.md` section 14; used only as the value of `g` on the null set $N$ (verified by proof sketch above) |
| `{μ : MeasureTheory.Measure X}` | `ruled` | Generalization of Lebesgue measure on $\Omega \subseteq \mathbb{R}^n$ to a general measure under `plan.md` section 14 (verified by proof sketch above) |
| `{f : X → S → β}` | `source` | Mapping $f : \Omega \times B \to \overline{\mathbb{R}}$ (curried in Lean) |
| `hmeas : ∀ (s : S), AEMeasurable (fun x => f x s) μ` | `source` | Ekeland–Temam (1.7): for every $s$, $x \mapsto f(x, s)$ is Lebesgue measurable (a.e. measurable for the general measure $\mu$) |
| `hcont : ∀ᵐ (x : X) ∂μ, Continuous (f x)` | `source` | Ekeland–Temam (1.6): for a.e. $x$, $s \mapsto f(x, s)$ is continuous |

## Comparison and checks

- **Source against note:** The note's Fidelity section accurately identifies Ekeland–Temam Ch. VIII §1 Def. 1.1 (p. 232) and Prop. 1.1 (p. 234), states that the theorem extracts the jointly measurable version (1.2) without the lower semicontinuity part of normality, and explicitly lists every generalization (`X`, `μ`, `S`, `β`, `Zero β`, `AEMeasurable`). Note that for Lebesgue measure on $\Omega \subseteq \mathbb{R}^n$ and $B \subseteq \mathbb{R}^p$ with $\beta = \overline{\mathbb{R}}$, the Lean theorem recovers (1.2) of Proposition 1.1 verbatim (and `Zero β` could even be weakened to `Nonempty β` or dropped by case-splitting on emptiness, though it is strictly weaker than the source's $\overline{\mathbb{R}}$ and covers every target space in the project).
- **Note against Lean:** Every binder, hypothesis, and conclusion matches `AnalysisBase.Lp.exists_measurable_ae_eq_of_caratheodory` in `Challenges/AnalysisBase/Lp/CaratheodoryVersion.lean`. In particular, `∀ᵐ x ∂μ, g x = f x` is function equality on `S` (one null set independent of `s`), matching Ekeland–Temam's $\tilde{f}(x, \cdot) = f(x, \cdot)$ for almost all $x \in \Omega$ and the note's "for $\mu$-almost every $x$, $g(x,s) = f(x,s)$ for every $s \in S$".
- **Constants and witnesses:** The conclusion asserts `∃ g : X → S → β`, depending on `f` and `μ`, matching the source's $\tilde{f}$.
- **Vacuity:** Non-vacuous (`X = S = β = ℝ`, `μ = volume`, `f x s = 0`, `g = f`).
- **Junk values:** None.
- **Readability and generality:** Standard measure-theoretic hypotheses at the natural generality of `plan.md` section 14, with an identified use in `GomesUcer2026` (`Papers.GomesUcer2026.exists_measurable_version_H`).
- **Mechanical warnings (`mfg.py coherence`):** None for `Caratheodory-Measurable-Version`.

Verdict: PASS
