# Fidelity Comparison: `Torus-Rellich-Compactness`

Verdict: PASS

Rechecked on 8 December 2026; the statement is unchanged.

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Evans2010`, Section 5.7, Theorem 1 (p. 286) and Remark on p. 289 ($W^{1,p}(U) \Subset L^p(U)$ for $1 \le p < \infty$), and `@Brezis2011`, Theorem 9.16 (pp. 285–286), adapted to the compact $d$-torus $\mathbb{T}^d$ per Decision D1 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, finite exponent $1 \le p < \infty$, and a bounded subset $S \subset W^{1,p}(\mathbb{T}^d)$:
  - **Conclusion**: The image $\text{value}(S) \subset L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})$ is relatively compact, i.e., its closure `closure (Torus.value '' s)` is compact in $L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Torus dimension $d$. |
| `{p : ENNReal}` | `source` | Lebesgue exponent $p$. |
| `[Fact (1 ≤ p)]` | `source` | Lower bound $1 \le p$. |
| `(hp : p ≠ ⊤)` | `source` | Finite exponent $1 \le p < \infty$ (`@Evans2010`, §5.7, Theorem 1 & Remark, pp. 286–289). |
| `{s : Set ↥(Torus.W1p d p)}` | `source` | Subset $S \subset W^{1,p}(\mathbb{T}^d)$. |
| `(hs : Bornology.IsBounded s)` | `source` | Boundedness of $S$ in the $W^{1,p}(\mathbb{T}^d)$ norm. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal implication (`IsCompact (closure (Torus.value '' s))`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Torus.W1p`, `AnalysisBase.Sobolev.Torus.value`: previously audited and verified (`Torus-Sobolev-Space`).
  - `Bornology.IsBounded`, `IsCompact`, `closure`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Non-vacuous for all $d$, $1 \le p < \infty$, and bounded $s \subset W^{1,p}(\mathbb{T}^d)$.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/TorusRellich.lean` is the declaration file itself (status `Queued`).

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-Rellich-Compactness`.
