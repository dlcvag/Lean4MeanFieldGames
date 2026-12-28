# Fidelity Comparison: `Torus-Smooth-Chain-Rule`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@EvansGariepy2015`, Section 4.2.2, Theorem 4.4(ii) and finite-measure remark, p. 153 (chain rule for $F \circ u$ with $F \in C^1(\mathbb{R})$, $\sup |F'| < \infty$, and $u \in W^{1,p}$ for $1 \le p < \infty$, specialized to $F \in C^\infty(\mathbb{R})$ on the finite-measure torus $\mathbb{T}^d$ per Decision D1 in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, finite exponent $1 \le p < \infty$, coordinate index $i \in \{1, \dots, d\}$, a Sobolev function $u \in W^{1,p}(\mathbb{T}^d, \mu_{\mathbb{T}^d})$, and a smooth function $F \in C^\infty(\mathbb{R})$ with $|F'(t)| \le C$ for all $t \in \mathbb{R}$:
  - **Conclusion**: The composite function $x \mapsto F(u(x))$ has weak coordinate derivative $D_i(F \circ u)(x) = F'(u(x)) \, D_i u(x)$ on $\mathbb{T}^d$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Torus dimension $d$. |
| `{p : ENNReal}` | `source` | Lebesgue exponent $p$. |
| `[Fact (1 ≤ p)]` | `source` | Lower bound $1 \le p$. |
| `(hp : p ≠ ⊤)` | `source` | Finite exponent $p < \infty$ (`@EvansGariepy2015`, §4.2.2, Theorem 4.4, p. 153: "Fix $1 \le p < \infty$"). |
| `(u : W1p d p)` | `ruled` | Element of the torus Sobolev graph $W^{1,p}(\mathbb{T}^d)$; ruled in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` (Decision D1). |
| `u.val : Ambient d p` | `source` | Pair `(value u, gradient u)` in $L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$. |
| `u.property : u.val ∈ weakGradientGraph d p` | `source` | Membership in the weak-gradient graph. |
| `{F : ℝ → ℝ}` | `source` | Outer scalar function $F$. |
| `(hF : ContDiff ℝ (↑⊤) F)` | `ruled` | $C^\infty$ regularity of $F$; ruled in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` (Decision D1). |
| `{C : NNReal}` | `source` | Uniform derivative bound constant $C \ge 0$. |
| `(hC : ∀ t, ‖deriv F t‖₊ ≤ C)` | `source` | Uniform bound $|F'(t)| \le C$ for all $t \in \mathbb{R}$. |
| `(i : Fin d)` | `source` | Coordinate index $i \in \{1, \dots, d\}$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal implication (`HasWeakDeriv i ...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Torus.W1p`, `AnalysisBase.Sobolev.Torus.value`, `AnalysisBase.Sobolev.Torus.gradient`: previously audited and verified (`Torus-Sobolev-Space`).
  - `AnalysisBase.Domains.HasWeakDeriv`: previously audited and verified (`Torus-Weak-Derivative`).
  - `ContDiff`, `deriv`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Since `hF : ContDiff ℝ ∞ F`, $F$ is differentiable everywhere on $\mathbb{R}$, so `deriv F` never evaluates to the non-differentiable junk value `0`. Moreover, `HasWeakDeriv` includes explicit `Integrable` clauses for $F \circ u$ and $(F' \circ u) D_i u$.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/TorusLattice.lean` has the identical signature for `hasWeakDeriv_comp_smooth`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-Smooth-Chain-Rule`.
