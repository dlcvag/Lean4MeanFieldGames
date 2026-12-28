# Fidelity audit of `Lipschitz-Domain-Morrey`

## Premises from the source

- **Evans (2010), §5.6.2, Theorem 5 (p. 283)**:
  - Hypotheses: $U \subseteq \mathbb{R}^d$ ($d \ge 1$) is a bounded open set with $C^1$ boundary, $d < p \le \infty$, $u \in W^{1,p}(U)$.
  - Conclusion: $u$ has a version $u^* \in C^{0,\gamma}(\overline{U})$ for $\gamma = 1 - d/p$ (with $\gamma = 1$ when $p = \infty$), satisfying $\|u^*\|_{C^{0,\gamma}(\overline{U})} \le C \|u\|_{W^{1,p}(U)}$, where $C$ depends only on $p, d, U$.
  - Note: Item 2 also covers the 1D endpoint $d = 1$ ($n = 0$), $p = 1$ ($W^{1,1} \hookrightarrow L^\infty$), which is not in Evans's Theorem 5.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $U \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $U$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `ruled` | `plan.md` section 14 ("Several sources" / "The setting"): relaxes Evans's $C^1$ boundary to Lipschitz boundary; see proof sketch below. |
| `{p : ℝ≥0∞}` | `source` | Sobolev exponent $p \le \infty$. |
| `[Fact (1 ≤ p)]` | `typing` | Required to form `W1p volume Ω p` (implied by $n + 1 < p$ in item 1; `source` in item 2 when $n = 0$). |
| `(hp : ((n + 1 : ℕ) : ℝ≥0∞) < p)` in item 1 | `source` | Evans's $d < p \le \infty$. |
| `(hp : ((n + 1 : ℕ) : ℝ≥0∞) < p ∨ n = 0)` in item 2 | `ruled` | `plan.md` section 14 ("Endpoints"): includes the 1D endpoint $n = 0, p = 1$ ($W^{1,1} \hookrightarrow L^\infty$); see proof sketch below. |

## Proof sketch for the `plan.md` section 14 generalizations

1. **Lipschitz boundary:** Using the bounded linear extension operator $E : W^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^{n+1})$ (`Lipschitz-Domain-Extension`), Evans's proof of Theorem 5 applies verbatim to Lipschitz domains, yielding a globally defined $C^{0, 1-(n+1)/p}(\mathbb{R}^{n+1})$ representative $u^*$ of $Eu$ with sup and Hölder norms bounded by $C \|Eu\|_{W^{1,p}(\mathbb{R}^{n+1})} \le C' \|u\|_{W^{1,p}(\Omega)}$.
2. **1D endpoint ($n = 0, p = 1$):** Extending $u \in W^{1,1}(\Omega)$ to $Eu \in W^{1,1}(\mathbb{R})$ supported in a bounded interval, approximating by $\varphi_k \in C_c^\infty(\mathbb{R})$, and using $\|\varphi_k\|_\infty \le \|\varphi_k'\|_{L^1(\mathbb{R})}$ gives $\|u\|_{L^\infty(\Omega)} \le \|Eu\|_{L^\infty(\mathbb{R})} \le C \|u\|_{W^{1,1}(\Omega)}$.

## Theorem verdicts (constants and witnesses)

- In `exists_holder_ae_eq_value_of_hasLipschitzBoundary`, `C : ℝ≥0` is quantified outside `∀ u`, so `C` depends only on `n, Ω, p` and not on `u`, matching Evans §5.6.2 Theorem 5. The representative `f` is quantified inside `∀ u`, as in the source.
- In `exists_eLpNorm_top_le_of_hasLipschitzBoundary`, `C : ℝ≥0∞` (`C ≠ ⊤`) is quantified outside `∀ u`, so `C` depends only on `n, Ω, p` and not on `u`.

## Source vs. note vs. Lean

- Source against note: Accurately states both results, noting in Fidelity the Lipschitz-boundary generalization, the global representative on $\mathbb{R}^{n+1}$, the 1D $p = 1$ endpoint in item 2, and the exact evaluation of the Hölder exponent at $p = \infty$.
- Note against Lean: Both `exists_holder_ae_eq_value_of_hasLipschitzBoundary` and `exists_eLpNorm_top_le_of_hasLipschitzBoundary` match the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzMorrey` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball). No junk values: for `n + 1 < p ≤ ∞`, `((1 : ℝ≥0∞) - (n + 1) / p).toNNReal` equals `1 - (n + 1) / p` for finite `p` and `1` for `p = ⊤`.

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `Lipschitz-Domain-Morrey`.

Verdict: PASS
