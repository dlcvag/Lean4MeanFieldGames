# Audit comparison: `Has-Approx-Limit`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §1.7.2, Definition 1.27 (printed p. 56).
- **Premises in source:**
  - Dimensions $n, m \in \mathbb{N}$, Euclidean spaces $\mathbb{R}^n$ and $\mathbb{R}^m$, Lebesgue outer measure $\mathcal{L}^n$.
  - A function $f : \mathbb{R}^n \to \mathbb{R}^m$ (not required to be measurable), a point $x \in \mathbb{R}^n$, and a candidate limit $l \in \mathbb{R}^m$.
- **Definition in source:** $l = \operatorname{ap}\lim_{y \to x} f(y)$ if for every $\varepsilon > 0$,
  $$\lim_{r \to 0^+} \frac{\mathcal{L}^n\bigl(B(x, r) \cap \{y \in \mathbb{R}^n : |f(y) - l| \ge \varepsilon\}\bigr)}{\mathcal{L}^n(B(x, r))} = 0.$$

## Binder table

Target declaration: `AnalysisBase.Lp.HasApproxLimit` in `AnalysisBase.Spec.Lp.Approximate`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n m : ℕ}` | source | Domain and codomain Euclidean dimensions $n, m$ in Evans–Gariepy Definition 1.27 (includes $n = 0$ and $m = 0$, where `volume (closedBall x r) = 1` for $n = 0$ and the predicate reduces to $l = f(x)$). |
| `(f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))` | source | Function $f : \mathbb{R}^n \to \mathbb{R}^m$ (no measurability assumed, as in the source). |
| `(x : EuclideanSpace ℝ (Fin n))` | source | Base point $x \in \mathbb{R}^n$. |
| `(l : EuclideanSpace ℝ (Fin m))` | source | Candidate approximate limit $l \in \mathbb{R}^m$. |

## Definition verdicts

- **Body:** `∀ ε : ℝ, 0 < ε → Tendsto (fun r : ℝ => volume (closedBall x r ∩ {y with ε ≤ ‖f y - l‖}) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 0)`. Pass. Matches Definition 1.27 of Evans–Gariepy verbatim. Along `𝓝[>] 0`, `0 < r` ensures `0 < volume (closedBall x r) < ⊤` (even when `n = 0`), so the `ℝ≥0∞` quotient is an honest ratio with no division by zero or infinity.
- **Carrier or type:** `Prop` on `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`, `x`, and `l`. Pass. Matches the relational predicate `ap lim_{y → x} f(y) = l`.
- **Well-defined independently of representatives:** Pass. Operates directly on `f`, `x`, `l`, and is invariant under modifying `f` on any Lebesgue-null set.
- **Characterizes what the source means:** Pass. It is the exact defining condition of Definition 1.27 (using outer measure `volume` on arbitrary subsets without requiring measurability).
- **Dependence on arbitrary choices or junk values:** Pass. No `Classical.choose` and no junk defaults.

## Note vs. Lean

The note's Statement and Fidelity section match `AnalysisBase.Lp.HasApproxLimit` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Has-Approx-Limit`.
