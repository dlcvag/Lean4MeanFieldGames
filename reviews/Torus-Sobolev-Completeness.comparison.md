# Fidelity Comparison: `Torus-Sobolev-Completeness`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Brezis2011` (Proposition 9.1, p. 264) and `@Evans2010` (§5.2.3, Theorem 2, p. 262), adapted to the periodic torus $\mathbb{T}^d$:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$.
  - Exponent $p \in [1, \infty]$ (`p : ℝ≥0∞` with $1 \le p$).
- **Conclusions:**
  1. The graph of the weak gradient operator (pairs $(u, g) \in L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$ satisfying the weak derivative pairing in each coordinate $i \in \{1, \dots, d\}$) is a norm-closed linear subspace of the Banach space $L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$.
  2. Equipped with the induced graph norm, the Sobolev space $W^{1,p}(\mathbb{T}^d)$ is a complete normed space (Banach space).

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `(d : ℕ)` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `(p : ℝ≥0∞)` | `source` | Integrability exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Standard Banach-space exponent condition $1 \le p \le \infty$ required for $L^p(\mathbb{T}^d)$ and $W^{1,p}(\mathbb{T}^d)$ to be normed spaces. |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states both that `weakGradientGraph d p` is closed in $L^p(\mathbb{T}^d) \times L^p(\mathbb{T}^d)^d$ (`Ambient d p`) equipped with the maximum product norm, and that $W^{1,p}(\mathbb{T}^d)$ (`W1p d p`) is therefore complete for all $1 \le p \le \infty$. The note explicitly documents the equivalence of the inherited product maximum norm with the textbook sum norm (and per owner decision D3 in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Note vs. Lean / Challenge:** Both declarations in `lean/AnalysisBase/Sobolev/Torus.lean` (`weakGradientGraph_closed` and the `CompleteSpace (W1p d p)` instance `instCompleteSpaceSubtypeAmbientMemSubmoduleRealW1p`) match the challenge declarations in `Challenges/AnalysisBase/Sobolev/Torus.lean` and the mathematical statement in the note.
- **Constants and Witnesses:** Neither declaration involves existential constants; `IsClosed` and `CompleteSpace` are topological/uniform space properties matching the source.
- **Vacuity, Junk Values, and Definitions:**
  - `weakGradientGraph d p` is the intersection over all $i \in \mathrm{Fin}\,d$ and $\varphi \in \mathrm{SmoothPeriodic}\,d$ of the kernels of continuous linear functionals on `Ambient d p` defined via `ContinuousLinearMap.lpPairing`, which is shown in `mem_weakGradientGraph_iff` to be equivalent to `∀ i, HasWeakDeriv i u.1 (u.2 i)`.
  - `W1p d p` is non-empty (containing all smooth periodic functions via `ofSmooth` and constants via `const`), so neither `IsClosed` nor `CompleteSpace` is vacuous.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
