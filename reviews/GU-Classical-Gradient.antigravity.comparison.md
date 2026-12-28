# Independent comparison for `GU-Classical-Gradient`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026) (`main.tex`, line 277), a vector/gradient field on $\mathbb{T}^d$ is a map $\mathbb{T}^d \to \mathbb{R}^d$ (represented on $\mathbb{R}^d$), and for a differentiable function $f \in C^1(\mathbb{T}^d)$ (specifically the terminal cost $u_T$), its classical gradient $Df : \mathbb{T}^d \to \mathbb{R}^d$ has $i$-th component $(Df(x))_i = \partial_{x_i} f(x)$.

## Five definition checks

1. **Body:**
   - `abbrev Gradient (d : ℕ) := Point d → Point d` is a vector field $\mathbb{R}^d \to \mathbb{R}^d$.
   - `def classicalGradient (f : Field d) : Gradient d := fun x i => fderiv ℝ f x (Pi.basisFun ℝ (Fin d) i)` evaluates the Fréchet derivative of `f` at `x` on the $i$-th standard basis vector.
2. **Carrier and type:** `Gradient d` is `Type` (`(Fin d → ℝ) → (Fin d → ℝ)`); `classicalGradient` takes `{d : ℕ}` and `(f : Field d)` and returns `Gradient d`.
3. **Well-definedness independent of representatives:** `Point d` is `Fin d → ℝ` and `f : Field d` is a concrete function; for a $\mathbb{Z}^d$-periodic differentiable function, `classicalGradient f` is $\mathbb{Z}^d$-periodic and canonical.
4. **Characterization vs. mere consistency:** Exact formula for the classical gradient $Df$ of any differentiable function $f : \mathbb{R}^d \to \mathbb{R}$.
5. **Arbitrary choice and junk values:** Because `f` is not required to be differentiable in the signature of `classicalGradient`, Mathlib's `fderiv` returns `0` at points where `f` is not differentiable. Both the Statement and Fidelity sections document this explicitly and note that `classicalGradient` is only applied to $u_T$, which `GU-Problem-Setting` assumes to be $C^1$. No `Classical.choose` is used.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(d : ℕ)` in `Gradient` and `{d : ℕ}` in `classicalGradient` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(f : Field d)` in `classicalGradient` | source | Scalar function (applied to $u_T \in C^1(\mathbb{T}^d)$) whose classical gradient is taken. |

## Note vs. Lean check

The note accurately describes both `TimeDependentMFGChallenge.Gradient` and `TimeDependentMFGChallenge.Periodic.classicalGradient`, including the `fderiv` convention at non-differentiable points and the restriction to $C^1$ terminal data $u_T$. No discrepancies found.
