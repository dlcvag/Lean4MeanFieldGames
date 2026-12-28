# Fidelity Comparison: `Torus-Rellich-Subsequence`

Verdict: PASS

Rechecked on 8 December 2026; the statement is unchanged.

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Evans2010`, Section 5.7, Theorem 1 (p. 286) and Remark on p. 289 ($W^{1,p}(U) \Subset L^p(U)$ for $1 \le p < \infty$), and `@Brezis2011`, Theorem 9.16 (pp. 285–286: Rellich–Kondrachov compactness), adapted to the compact $d$-torus $\mathbb{T}^d$ per Decision D1 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, finite exponent $1 \le p < \infty$, and a bounded sequence $(u_n)_{n \in \mathbb{N}}$ in $W^{1,p}(\mathbb{T}^d)$:
  - **Conclusion**: There exist a limit $f \in L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})$ and a strictly increasing index map $\varphi : \mathbb{N} \to \mathbb{N}$ such that $\text{value}(u_{\varphi(n)}) \to f$ strongly in $L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Torus dimension $d$. |
| `{p : ENNReal}` | `source` | Lebesgue exponent $p$. |
| `[Fact (1 ≤ p)]` | `source` | Lower bound $1 \le p$. |
| `(hp : p ≠ ⊤)` | `source` | Finite exponent $1 \le p < \infty$ (`@Evans2010`, §5.7, Theorem 1 & Remark, pp. 286–289). |
| `{u : ℕ → ↥(Torus.W1p d p)}` | `source` | Sequence $(u_n)_{n \in \mathbb{N}}$ in $W^{1,p}(\mathbb{T}^d)$. |
| `(hu : Bornology.IsBounded (Set.range u))` | `source` | Boundedness of $(u_n)$ in the $W^{1,p}(\mathbb{T}^d)$ norm. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Existential witnesses `f : Lp ℝ p (torusMeasure d)` and `φ : ℕ → ℕ` depend on $d, p, u$, matching the sequential compactness statement.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Torus.W1p`, `AnalysisBase.Sobolev.Torus.value`: previously audited and verified (`Torus-Sobolev-Space`).
  - `AnalysisBase.Domains.torusMeasure`: previously audited and verified (`Torus-Measure`).
  - `Bornology.IsBounded`, `StrictMono`, `Filter.Tendsto`, `MeasureTheory.Lp`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Non-vacuous for all $d$, $1 \le p < \infty$, and bounded sequences $u$.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/TorusRellich.lean` is the declaration file itself (status `Queued`).

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-Rellich-Subsequence`.
