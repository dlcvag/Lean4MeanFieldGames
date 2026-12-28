# Fidelity Comparison: `Torus-Sobolev-Strong-Weak-Closure`

Verdict: PASS

Rechecked on 8 December 2026; the statement is unchanged.

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Brezis2011` (Proposition 9.1, p. 264, and Proposition 8.1, proof (a), pp. 203–204), adapted to the periodic torus $\mathbb{T}^d$:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$.
  - Exponent $p \in [1, \infty]$ (`p : ℝ≥0∞` with $1 \le p$).
  - Sequence $(u_n)_{n \in \mathbb{N}}$ in $W^{1,p}(\mathbb{T}^d)$, limit value $f \in L^p(\mathbb{T}^d)$, and candidate weak partial derivatives $g_1, \dots, g_d \in L^p(\mathbb{T}^d)$.
- **Hypotheses:**
  - Strong convergence of values in $L^p(\mathbb{T}^d)$: $\mathrm{value}(u_n) \to f$ in $L^p(\mathbb{T}^d)$ as $n \to \infty$.
  - Weak convergence of coordinate gradients in $L^p(\mathbb{T}^d)$: for every coordinate $i \in \mathrm{Fin}\,d$ and every continuous linear functional $F \in (L^p(\mathbb{T}^d))^*$, $F(\mathrm{gradient}_i(u_n)) \to F(g_i)$ as $n \to \infty$.
- **Conclusion:**
  There exists a Sobolev element $v \in W^{1,p}(\mathbb{T}^d)$ such that $\mathrm{value}(v) = f$ and $\mathrm{gradient}_i(v) = g_i$ for every $i \in \mathrm{Fin}\,d$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Standard Sobolev exponent condition $1 \le p \le \infty$ required for $L^p(\mathbb{T}^d)$ and $W^{1,p}(\mathbb{T}^d)$ to be normed spaces. |
| `{u : ℕ → W1p d p}` | `ruled` | Sequence in the torus Sobolev space $W^{1,p}(\mathbb{T}^d)$, per owner decision D3 in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`. |
| `{f : Lp ℝ p (torusMeasure d)}` | `source` | Strong $L^p(\mathbb{T}^d)$ limit of the values $\mathrm{value}(u_n)$. |
| `{g : Fin d → Lp ℝ p (torusMeasure d)}` | `source` | Weak $L^p(\mathbb{T}^d)$ limits of the coordinate gradients $\mathrm{gradient}_i(u_n)$. |
| `(hf : Tendsto (fun n => value (u n)) atTop (𝓝 f))` | `source` | Strong $L^p(\mathbb{T}^d)$ convergence $\mathrm{value}(u_n) \to f$. |
| `(hg : ∀ i (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))), Tendsto (fun n => F (gradient i (u n))) atTop (𝓝 (F (g i))))` | `source` | Weak convergence $\mathrm{gradient}_i(u_n) \rightharpoonup g_i$ in $L^p(\mathbb{T}^d)$ for every coordinate $i \in \mathrm{Fin}\,d$. |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note accurately states the strong-value / weak-gradient graph closure property in $W^{1,p}(\mathbb{T}^d)$ for $1 \le p \le \infty$, citing `@Brezis2011`, Proposition 9.1 (p. 264) and Proposition 8.1, proof (a) (pp. 203–204).
- **Note vs. Lean / Challenge:** The theorem `AnalysisBase.Sobolev.torus_exists_of_strong_weak_limit` in `Challenges/AnalysisBase/Sobolev/TorusRellich.lean` matches the mathematical statement in the note.
- **Constants and Witnesses:** The existential witness `v : W1p d p` is uniquely determined by `f` and `g` (in fact `v.val = (f, g)` in `Ambient d p`), matching the source.
- **Vacuity, Junk Values, and Definitions:**
  - `atTop` on `ℕ` is a `NeBot` filter, and constant sequences in `W1p d p` satisfy both `hf` and `hg`, so the hypotheses are non-vacuous.
  - Because `1 ≤ p` holds (`[Fact (1 ≤ p)]`), `Lp ℝ p (torusMeasure d)` is a genuine normed space, so `StrongDual ℝ (Lp ℝ p (torusMeasure d))` and the norm topology `𝓝 f` involve no junk values.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `torus_exists_of_strong_weak_limit`.
