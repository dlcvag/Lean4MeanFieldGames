# Fidelity Comparison: `Torus-Weak-Gradient-Zero-On-Zero-Set`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@evansgariepy2015` (§4.2.2, Theorem 4.4(iv), p. 153, proof p. 155) and `@Brezis2011` (Remark 9.4, p. 269), adapted to the periodic torus $\mathbb{T}^d$:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$.
  - Finite integrability exponent $p \in [1, \infty)$ (`p : ℝ≥0∞` with $1 \le p$ and $p \neq \infty$).
  - Sobolev element $u \in W^{1,p}(\mathbb{T}^d)$ (`u : W1p d p`) and coordinate $i \in \mathrm{Fin}\,d$.
- **Conclusion:**
  For every coordinate $i \in \mathrm{Fin}\,d$, the weak partial derivative $\partial_i u$ vanishes almost everywhere on the zero level set $\{x \in \mathbb{T}^d : u(x) = 0\}$:
  $$\text{for }\mu_d\text{-a.e. } x \in \mathbb{T}^d, \quad u(x) = 0 \implies \partial_i u(x) = 0.$$

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p \in [1, \infty)$. |
| `[Fact (1 ≤ p)]` | `source` | Lower bound $1 \le p$ in `@evansgariepy2015`, Theorem 4.4 ($1 \le p < \infty$). |
| `(hp : p ≠ ⊤)` | `source` | Finiteness condition $p < \infty$ in `@evansgariepy2015`, Theorem 4.4 ($1 \le p < \infty$). |
| `(u : W1p d p)` | `ruled` | Element of the torus Sobolev space $W^{1,p}(\mathbb{T}^d)$, per owner decision D3 in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`. |
| `(i : Fin d)` | `source` | Spatial coordinate index. |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states Stampacchia's zero-set locality property $D_i u = 0$ a.e. on $\{u = 0\}$ for $u \in W^{1,p}(\mathbb{T}^d)$ and $1 \le p < \infty$, accurately citing `@evansgariepy2015`, §4.2.2, Theorem 4.4(iv) (p. 153).
- **Note vs. Lean / Challenge:** The theorem `AnalysisBase.Sobolev.TorusLattice.gradient_eq_zero_on_zero` in `lean/AnalysisBase/Sobolev/TorusLattice.lean` matches the challenge declaration in `Challenges/AnalysisBase/Sobolev/TorusLattice.lean` token-for-token and matches the mathematical statement in the note.
- **Constants and Witnesses:** There are no existential constants or witnesses.
- **Vacuity, Junk Values, and Definitions:**
  - The conclusion `∀ᵐ x ∂torusMeasure d, value u x = 0 → gradient i u x = 0` is invariant under replacing `value u` and `gradient i u` by any other a.e. representatives of their `Lp` equivalence classes, so it is well-defined and independent of representatives.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `gradient_eq_zero_on_zero`.
