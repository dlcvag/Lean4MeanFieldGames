# Fidelity audit of `Lipschitz-Domain-Extension`

## Premises from the source

- **Evans and Gariepy (2015), §4.4, Theorem 4.7 (pp. 158–159)**:
  - Standing assumption (§4.1): $U \subseteq \mathbb{R}^d$ ($d \ge 1$) is open.
  - Hypotheses: $U$ is bounded, $\partial U$ is Lipschitz, $1 \le p < \infty$, and $U \Subset V$ (i.e., $V$ is open with $\overline{U} \subseteq V$).
  - Conclusion: There exists a bounded linear operator $E : W^{1,p}(U) \to W^{1,p}(\mathbb{R}^d)$ such that $Ef = f$ on $U$ and $\operatorname{spt}(Ef) \subset V$ for all $f \in W^{1,p}(U)$.
- **Evans (2010), §5.4, Theorem 1 (p. 268)**:
  - Hypotheses: $U$ bounded open with $C^1$ boundary, $V$ bounded open with $U \Subset V$, $1 \le p \le \infty$.
  - Conclusion: Same bounded linear extension operator $E : W^{1,p}(U) \to W^{1,p}(\mathbb{R}^d)$ with $\|Eu\|_{W^{1,p}(\mathbb{R}^d)} \le C(p, U, V) \|u\|_{W^{1,p}(U)}$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $U \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $U$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary $\partial U$ (Evans–Gariepy Theorem 4.7). |
| `{V : Set (Ambient (n + 1))}`, `(hVo : IsOpen V)` | `source` | Open neighbourhood $V$ of $\overline{U}$ (dropping Evans's unneeded boundedness of $V$). |
| `(hV : closure (Ω : Set (Ambient (n + 1))) ⊆ V)` | `source` | $U \Subset V$. |
| `(p : ℝ≥0∞)`, `[Fact (1 ≤ p)]` | `source` | Exponent $1 \le p \le \infty$, matching Evans §5.4 Theorem 1 (and extending Evans–Gariepy to $p = \infty$). |

## Theorem verdicts (constants and witnesses)

- The existential witness `ext : W1p volume Ω p →L[ℝ] W1p volume ⊤ p` is quantified outside `∀ u`, so both `ext` and its operator norm `‖ext‖` depend only on `n, Ω, V, p` and not on `u`, matching Evans §5.4 Theorem 1 and Evans–Gariepy Theorem 4.7.

## Source vs. note vs. Lean

- Source against note: Accurately states the extension theorem on bounded Lipschitz domains for all $1 \le p \le \infty$. The Fidelity section carefully explains the subtle distinction between vanishing a.e. outside $V$ and having support in $V$, and shows how applying the theorem to an intermediate $V_0$ with $\overline{\Omega} \subseteq V_0 \Subset V$ recovers essential support in $V$.
- Note against Lean: `exists_extensionL_of_hasLipschitzBoundary` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzExtension` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure and no missing links for `Lipschitz-Domain-Extension`. (It prints a task-lease warning `LIPSCHITZ-SOBOLEV-EXTENSION is lease lapsed`, unrelated to statement fidelity.)

Verdict: PASS
