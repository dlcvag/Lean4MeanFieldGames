# Audit comparison: `Lipschitz-Outer-Normal-Existence`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, rev. ed. (2015), §4.2–4.3 and §5.8 (`literature/books/foundations/EvansGariepy2015.pdf`).
- **Premises in source:** A bounded open set $\Omega \subseteq \mathbb{R}^{n+1}$ ($n \ge 0$) with Lipschitz boundary.
- **Conclusion in source:** There exists a measurable vector field $\nu : \mathbb{R}^{n+1} \to \mathbb{R}^{n+1}$ with $\|\nu(x)\| = 1$ for $\mathcal{H}^n$-a.e. $x \in \partial\Omega$ such that the divergence theorem $\int_\Omega \operatorname{div} \varphi\,dx = \int_{\partial\Omega} \varphi \cdot \nu\,d\mathcal{H}^n$ holds for every $\varphi \in C_c^1(\mathbb{R}^{n+1}; \mathbb{R}^{n+1})$.

## Binder table

Target declaration: `AnalysisBase.Domains.exists_isOuterUnitNormal_of_lipschitz` in `Challenges.AnalysisBase.Domains.OuterNormal`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | ruled | Ambient Euclidean dimension $n + 1 \ge 1$ matching `HasLipschitzBoundary` and `plan.md` section 14. |
| `{Ω : Set (Ambient (n + 1))}` | source | Bounded open Lipschitz domain $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hΩ : IsOpen Ω)` | source | Openness of $\Omega$. |
| `(hb : Bornology.IsBounded Ω)` | source | Boundedness of $\Omega$. |
| `(hL : HasLipschitzBoundary Ω)` | source | Lipschitz boundary regularity of $\Omega$. |

## Statement, witnesses, and fidelity check

- **Note vs. Lean/Challenge:** `AnalysisBase.Domains.exists_isOuterUnitNormal_of_lipschitz` in `Challenges/AnalysisBase/Domains/OuterNormal.lean` matches the note's generated signature verbatim.
- **Witnesses:** The existential normal field `ν : Ambient (n + 1) → Ambient (n + 1)` depends on `(n, Ω)` and satisfies `IsOuterUnitNormal Ω ν` (measurable, unit length a.e. wrt `boundaryMeasure Ω`, and divergence theorem with integrability for every `φ ∈ C_c^1`).
- **Vacuity and junk values:** Satisfiable by $\Omega = B(0, 1)$ (with $\nu(x) = x / \|x\|$ on $\partial B(0, 1)$) or $\Omega = \emptyset$. No unguarded derivatives, integrals, or divisions appear.
- **Coherence warnings:** None for `Lipschitz-Outer-Normal-Existence`.

## Verdict

Theorem verdict: **PASS**. The statement faithfully formalizes existence of the outer unit normal and the divergence theorem on bounded Lipschitz domains with no excess hypotheses.
