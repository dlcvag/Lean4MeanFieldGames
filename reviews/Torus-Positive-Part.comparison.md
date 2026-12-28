# Fidelity Comparison: `Torus-Positive-Part`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@EvansGariepy2015`, Section 4.2.2, Theorem 4.4(iii), p. 153 (weak derivative of the positive part $u^+ = \max(u, 0)$ for $u \in W^{1,p}$ with $1 \le p < \infty$), adapted to the $d$-torus $\mathbb{T}^d$ per Decision D1 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, finite exponent $1 \le p < \infty$, coordinate index $i \in \{1, \dots, d\}$, and a Sobolev function $u \in W^{1,p}(\mathbb{T}^d, \mu_{\mathbb{T}^d})$:
  - **Conclusion**: The positive part $x \mapsto \max(u(x), 0)$ has weak coordinate derivative $D_i(\max(u, 0))(x) = \mathbf{1}_{\{u > 0\}}(x) \, D_i u(x)$ on $\mathbb{T}^d$.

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
| `(i : Fin d)` | `source` | Coordinate index $i \in \{1, \dots, d\}$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal implication (`HasWeakDeriv i ...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Torus.W1p`, `AnalysisBase.Sobolev.Torus.value`, `AnalysisBase.Sobolev.Torus.gradient`: previously audited and verified (`Torus-Sobolev-Space`).
  - `AnalysisBase.Domains.HasWeakDeriv`: previously audited and verified (`Torus-Weak-Derivative`).
- **Vacuity & junk-value check**: `HasWeakDeriv` includes explicit `Integrable` clauses for the function and its weak derivative on $\mathbb{T}^d$, ensuring no Bochner integral defaults to `0` by non-integrability.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/TorusLattice.lean` has the identical signature for `hasWeakDeriv_posPart`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-Positive-Part`.
