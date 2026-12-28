# Fidelity Comparison: `Torus-Weak-Derivative-Translation`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Brezis2011` (Proposition 9.6, pp. 270–271) and `@Evans2010` (§5.2.1, p. 256), adapted to the periodic torus $\mathbb{T}^d$:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$ and coordinate index $i \in \mathrm{Fin}\,d$.
  - Functions $f, g : \mathbb{T}^d \to \mathbb{R}$.
  - Translation shift $a \in \mathbb{T}^d$ (`a : UnitAddTorus (Fin d)`).
- **Hypothesis:**
  - $g$ is the $i$-th weak partial derivative of $f$ on $\mathbb{T}^d$ (`HasWeakDeriv i f g`).
- **Conclusion:**
  The translated function $x \mapsto g(x + a)$ is the $i$-th weak partial derivative of the translated function $x \mapsto f(x + a)$ on $\mathbb{T}^d$ (`HasWeakDeriv i (fun x => f (x + a)) (fun x => g (x + a))`).

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `{i : Fin d}` | `source` | Spatial coordinate index. |
| `{f : UnitAddTorus (Fin d) → ℝ}` | `source` | Function on $\mathbb{T}^d$. |
| `{g : UnitAddTorus (Fin d) → ℝ}` | `source` | Weak partial derivative $\partial_i f$ on $\mathbb{T}^d$. |
| `(h : HasWeakDeriv i f g)` | `source` | Hypothesis that $g$ is the $i$-th weak partial derivative of $f$ on $\mathbb{T}^d$. |
| `(a : UnitAddTorus (Fin d))` | `source` | Translation vector on $\mathbb{T}^d$. |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states that if $D_i f = g$ in the weak sense on $\mathbb{T}^d$, then $D_i[f(\cdot + a)] = g(\cdot + a)$ for every $a \in \mathbb{T}^d$, accurately citing `@Brezis2011`, Proposition 9.6 (pp. 270–271).
- **Note vs. Lean / Challenge:** The theorem `AnalysisBase.Sobolev.Torus.hasWeakDeriv_translate` in `lean/AnalysisBase/Sobolev/Torus.lean` matches the challenge declaration in `Challenges/AnalysisBase/Sobolev/Torus.lean` token-for-token and matches the mathematical statement in the note.
- **Constants and Witnesses:** There are no existential constants or witnesses.
- **Vacuity, Junk Values, and Definitions:**
  - `HasWeakDeriv i f g` bundles `Integrable f (torusMeasure d)` and `Integrable g (torusMeasure d)` along with the integration-by-parts identity against all `φ : SmoothPeriodic d`. Because translation on `UnitAddTorus (Fin d)` preserves `torusMeasure d`, the translates $f(\cdot + a)$ and $g(\cdot + a)$ remain integrable and no Bochner-integral junk occurs.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `hasWeakDeriv_translate`.
