# Fidelity audit of `Lipschitz-Domain-Sobolev-Embedding`

## Premises from the source

- **Evans (2010), §5.6.1, Theorem 2 (p. 279)**:
  - Hypotheses: $U \subseteq \mathbb{R}^d$ ($d \ge 1$) is a bounded open set with $C^1$ boundary, $1 \le p < d$, $p^* = \frac{dp}{d - p}$ (equivalently $\frac{1}{p^*} + \frac{1}{d} = \frac{1}{p}$ with $p^* < \infty$).
  - Conclusion: $W^{1,p}(U) \subset L^{p^*}(U)$ with $\|u\|_{L^{p^*}(U)} \le C \|u\|_{W^{1,p}(U)}$ for all $u \in W^{1,p}(U)$, where $C$ depends only on $p, d, U$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $U \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $U$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `ruled` | `plan.md` section 14 ("Several sources"): relaxes Evans's $C^1$ boundary to Lipschitz boundary; see proof sketch below. |
| `{p pstar : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Exponents $p \ge 1$ and $p^*$. |
| `(hpstar : pstar ≠ ⊤)` | `source` | Encodes $p < n + 1$ together with `hexp` (for $n \ge 1$, $p^* = \infty$ corresponds to $p = n + 1$, where $W^{1,n+1} \not\subseteq L^\infty$; the 1D endpoint $n = 0, p = 1, p^* = \infty$ is proved separately in `Lipschitz-Domain-Morrey`). |
| `(hexp : pstar⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = p⁻¹)` | `source` | Sobolev conjugate relation $\frac{1}{p^*} + \frac{1}{n+1} = \frac{1}{p}$. |

## Proof sketch for the `plan.md` section 14 generalization (Lipschitz boundary)

Given $u \in W^{1,p}(\Omega)$, the bounded linear extension operator $E : W^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^{n+1})$ (`Lipschitz-Domain-Extension`) produces $Eu \in W^{1,p}(\mathbb{R}^{n+1})$ agreeing with $u$ on $\Omega$. Applying the whole-space Gagliardo–Nirenberg–Sobolev inequality to $Eu$ gives $\|u\|_{L^{p^*}(\Omega)} \le \|Eu\|_{L^{p^*}(\mathbb{R}^{n+1})} \le C_0 \|\nabla Eu\|_{L^p(\mathbb{R}^{n+1})} \le C_0 \|E\| \|u\|_{W^{1,p}(\Omega)}$.

## Theorem verdicts (constants and witnesses)

- The existential constant `C : ℝ≥0∞` (with `C ≠ ⊤`) is quantified outside `∀ u`, so `C` depends only on `n, Ω, p, pstar` and not on `u`, matching Evans §5.6.1 Theorem 2.

## Source vs. note vs. Lean

- Source against note: Matches Evans §5.6.1 Theorem 2 accurately, with the Lipschitz-boundary generalization, dimension $n + 1$, and norm equivalence recorded in Fidelity.
- Note against Lean: `exists_eLpNorm_le_of_hasLipschitzBoundary` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzExtension` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball in $\mathbb{R}^2$, $n = 1, p = 1, p^* = 2$). No junk values (`pstar ≠ ⊤` and `hexp` imply `1 ≤ p < n + 1` and `p < pstar < ⊤`).

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `Lipschitz-Domain-Sobolev-Embedding`.

Verdict: PASS
