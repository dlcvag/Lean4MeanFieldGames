# Fidelity Comparison: `Torus-Sobolev-Weak-Subsequence`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Brezis2011` (Theorem 3.18, p. 69, combined with Proposition 9.1, p. 264), adapted to the periodic torus $\mathbb{T}^d$:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$.
  - Exponent $p \in (1, \infty)$ (`p : ℝ≥0∞` with $1 < p$ and $p \neq \infty$).
  - Sequence $(u_n)_{n \in \mathbb{N}}$ in $W^{1,p}(\mathbb{T}^d)$.
- **Hypothesis:**
  - The sequence $(u_n)_{n \in \mathbb{N}}$ is norm-bounded in $W^{1,p}(\mathbb{T}^d)$ (`Bornology.IsBounded (Set.range u)`).
- **Conclusion:**
  There exist a weak limit $v \in W^{1,p}(\mathbb{T}^d)$ and a strictly increasing index map $\varphi : \mathbb{N} \to \mathbb{N}$ such that for every continuous linear functional $F \in (W^{1,p}(\mathbb{T}^d))^*$, $F(u_{\varphi(n)}) \to F(v)$ as $n \to \infty$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p \in (1, \infty)$. |
| `[Fact (1 ≤ p)]` | `typing` | Typeclass instance needed for `W1p d p` and `Lp ℝ p (torusMeasure d)` to carry their normed space structure; redundant with `hp : 1 < p`. |
| `(hp : 1 < p)` | `source` | Strict lower bound $p > 1$ required for reflexivity and weak sequential compactness. |
| `(hp_top : p ≠ ⊤)` | `source` | Finiteness condition $p < \infty$ required for reflexivity and weak sequential compactness. |
| `{u : ℕ → W1p d p}` | `ruled` | Sequence in the torus Sobolev space $W^{1,p}(\mathbb{T}^d)$, per owner decision D3 in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`. |
| `(hu : Bornology.IsBounded (Set.range u))` | `source` | Norm-boundedness of the sequence $(u_n)_{n \in \mathbb{N}}$ in $W^{1,p}(\mathbb{T}^d)$. |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states that for $1 < p < \infty$, every norm-bounded sequence in $W^{1,p}(\mathbb{T}^d)$ over normalized Haar measure has a strictly increasing subsequence converging weakly in $W^{1,p}(\mathbb{T}^d)$ to a Sobolev element $v$. The note accurately cites `@Brezis2011`, Theorem 3.18 (p. 69) and Proposition 9.1 (p. 264), and gives an explicit counterexample showing that weak sequential compactness fails at $p = \infty$ for $d \ge 1$.
- **Note vs. Lean / Challenge:** The theorem `AnalysisBase.Sobolev.Torus.exists_subseq_weakly_tendsto` in `lean/AnalysisBase/Sobolev/Torus.lean` matches the challenge declaration in `Challenges/AnalysisBase/Sobolev/Torus.lean` token-for-token and matches the mathematical statement in the note.
- **Constants and Witnesses:** The existential witnesses `v : W1p d p` and `φ : ℕ → ℕ` are quantified AFTER the sequence `u` and its boundedness hypothesis `hu`, and `φ` is unified across all functionals `F : StrongDual ℝ (W1p d p)` (`∃ v φ, StrictMono φ ∧ ∀ F, ...`), preventing the trap where `φ` depends on `F`.
- **Vacuity, Junk Values, and Definitions:**
  - `Bornology.IsBounded (Set.range u)` in the normed space `W1p d p` is equivalent to $\sup_n \|u_n\|_{W^{1,p}} < \infty$.
  - `atTop` on `ℕ` is `NeBot`, and `StrongDual ℝ (W1p d p)` is the full continuous dual space, so no vacuity or junk values occur.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `exists_subseq_weakly_tendsto`.
