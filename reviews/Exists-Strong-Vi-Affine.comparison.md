# Fidelity Audit Comparison: `Exists-Strong-Vi-Affine`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Gomes and Üçer (2026), `main.tex`, definition `def:prelim` (lines 1130–1140), theorem `thm:monotone.abstract-weak` (lines 1168–1184), and the affine coordinate reduction at lines 1456 and 1545–1550.

- **Spaces and affine parametrization:** Let $X$ be a reflexive real Banach space with continuous dual $X'$, let $Y$ be a real vector space, let $i : X \to Y$ be an injective linear map, and let $z_0 \in Y$ be an origin lift.
- **Convex set and operator:** Let $K \subseteq X$ be a closed convex subset with $0 \in K$ (so $z_0 = z_0 + i(0)$ is an admissible reference point), and let $A : Y \to X'$.
- **Hypotheses on $B(x) := A(z_0 + i(x))$:**
  1. $B$ is monotone on $K$: for all $x_1, x_2 \in K$, $\langle A(z_0 + i(x_1)) - A(z_0 + i(x_2)), x_1 - x_2 \rangle \ge 0$.
  2. $B$ is coercive on $K$ with respect to $0 \in K$: $\langle A(z_0 + i(x)) - A(z_0), x \rangle / \lVert x \rVert \to +\infty$ as $\lVert x \rVert \to \infty$ with $x \in K$.
  3. $B$ is hemicontinuous on $K$.
- **Conclusion:** There exists $x \in K$ such that for all $y \in K$,
  $$\langle A(z_0 + i(x)), y - x \rangle \ge 0.$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Monotone.exists_strong_vi_affine`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type*}` | `source` | Carrier type of the coordinate space $X$. |
| `{Y : Type*}` | `source` | Carrier type of the ambient physical space $Y$. |
| `[NormedAddCommGroup X]` | `source` | Normed additive commutative group structure on $X$. |
| `[NormedSpace ℝ X]` | `source` | Real normed vector space structure on $X$. |
| `[AddCommGroup Y]` | `source` | Additive commutative group structure on $Y$. |
| `[Module ℝ Y]` | `source` | Real vector space structure on $Y$. |
| `(hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))` | `source` | Reflexivity of $X$ (surjectivity of the canonical evaluation map into $X''$). |
| `(i : X →ₗ[ℝ] Y)` | `source` | Linear embedding of homogeneous coordinates $X$ into $Y$. |
| `(hi : Function.Injective i)` | `source` | Injectivity of $i$, identifying affine points $z_0 + i(x)$ uniquely with coordinates $x \in X$. |
| `(z₀ : Y)` | `source` | Admissible reference point $z_0 \in Y$. |
| `{K : Set X}` | `source` | Admissible coordinate subset $K \subseteq X$. |
| `(hK : Convex ℝ K)` | `source` | Convexity of $K$. |
| `(hK_closed : IsClosed K)` | `source` | Closedness of $K$. |
| `(hzero : (0 : X) ∈ K)` | `source` | Admissibility of the origin $0 \in K$ (corresponding to $z_0 \in z_0 + i(K)$). |
| `(A : Y → StrongDual ℝ X)` | `source` | Operator $A : Y \to X'$. |
| `(hmono : AnalysisBase.Monotone.IsMonotoneOperator K (fun x => A (z₀ + i x)))` | `source` | Monotonicity of $x \mapsto A(z_0 + i(x))$ on $K$. |
| `(hcoer : Tendsto (fun x : X => (A (z₀ + i x) - A z₀) x / ‖x‖) (Bornology.cobounded X ⊓ 𝓟 K) atTop)` | `source` | Coercivity of $x \mapsto A(z_0 + i(x))$ on $K$ relative to $0 \in K$. |
| `(hhemi : AnalysisBase.Monotone.IsHemicontinuousOperator K (fun x => A (z₀ + i x)))` | `source` | Hemicontinuity of $x \mapsto A(z_0 + i(x))$ on $K$. |

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion `∃ x ∈ K, ∀ y ∈ K, 0 ≤ A (z₀ + i x) (y - x)` asserts a single solution $x \in K$ tested against all $y \in K$, matching the strong variational inequality of the source.
- **Vacuity and junk values:** Because `0 ∈ K`, $K$ is nonempty. In `hcoer`, the division `/ ‖x‖` is evaluated along `Bornology.cobounded X ⊓ 𝓟 K`, where eventually $\lVert x \rVert \ge 1 > 0$, so the division-by-zero junk value at $x = 0$ is never used.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Monotone/Exists-Strong-Vi-Affine.md` matches `AnalysisBase.Monotone.exists_strong_vi_affine` and `Challenges.AnalysisBase.Monotone.AffineVariationalInequality` (first theorem) exactly.
- **Definitions in closure:** Project definitions `AnalysisBase.Monotone.IsMonotoneOperator` and `AnalysisBase.Monotone.IsHemicontinuousOperator` have been audited and verified.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Exists-Strong-Vi-Affine`.
