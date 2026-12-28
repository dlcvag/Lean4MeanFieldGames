# Fidelity Comparison: `Torus-Rellich-Strong-Value-Weak-Gradient-Subsequence`

Verdict: PASS

Rechecked on 8 December 2026; the statement is unchanged.

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Proposition 9.1 (p. 264: reflexivity of $W^{1,p}$ for $1 < p < \infty$), Theorem 3.18 (p. 69: Eberlein–Šmulian / weak sequential compactness in reflexive spaces), and Theorem 9.16 (pp. 285–286: Rellich–Kondrachov compactness), combined with `@Evans2010`, Section 5.7, Theorem 1 (pp. 286–289), adapted to the compact $d$-torus $\mathbb{T}^d$ per Decision D1 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, reflexive exponent $1 < p < \infty$, and a bounded sequence $(u_n)_{n \in \mathbb{N}}$ in $W^{1,p}(\mathbb{T}^d)$:
  - **Conclusion**: There exist a limit $v \in W^{1,p}(\mathbb{T}^d)$ and a strictly increasing index map $\varphi : \mathbb{N} \to \mathbb{N}$ such that $u_{\varphi(n)} \to v$ strongly in $L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})$ and, for every coordinate $i \in \{1, \dots, d\}$, $D_i u_{\varphi(n)} \rightharpoonup D_i v$ weakly in $L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Torus dimension $d$. |
| `{p : ENNReal}` | `source` | Lebesgue exponent $p$. |
| `[Fact (1 ≤ p)]` | `typing` | Typeclass required for `Torus.W1p d p` (subsumed by `1 < p`). |
| `(hp : 1 < p)` | `source` | Strict lower bound $1 < p$ required for reflexivity of $W^{1,p}(\mathbb{T}^d)$. |
| `(hp_top : p ≠ ⊤)` | `source` | Finite exponent $p < \infty$ required for reflexivity of $W^{1,p}(\mathbb{T}^d)$. |
| `{u : ℕ → ↥(Torus.W1p d p)}` | `source` | Sequence $(u_n)_{n \in \mathbb{N}}$ in $W^{1,p}(\mathbb{T}^d)$. |
| `(hu : Bornology.IsBounded (Set.range u))` | `source` | Boundedness of $(u_n)$ in the $W^{1,p}(\mathbb{T}^d)$ norm. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Existential witnesses `v : Torus.W1p d p` and `φ : ℕ → ℕ` are chosen BEFORE the universal quantifiers `∀ (i : Fin d) (F : StrongDual ℝ (Lp ℝ p (torusMeasure d)))`, ensuring a single subsequence $\varphi$ works simultaneously for strong $L^p$ convergence of the values and weak $L^p$ convergence of every gradient coordinate against every continuous linear functional $F$.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Torus.W1p`, `AnalysisBase.Sobolev.Torus.value`, `AnalysisBase.Sobolev.Torus.gradient`: previously audited and verified (`Torus-Sobolev-Space`).
  - `AnalysisBase.Domains.torusMeasure`: previously audited and verified (`Torus-Measure`).
  - `Bornology.IsBounded`, `StrictMono`, `Filter.Tendsto`, `StrongDual`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Non-vacuous for all $d$, $1 < p < \infty$, and bounded sequences $u$.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/TorusRellich.lean` is the declaration file itself (status `Queued`).

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-Rellich-Strong-Value-Weak-Gradient-Subsequence`.
