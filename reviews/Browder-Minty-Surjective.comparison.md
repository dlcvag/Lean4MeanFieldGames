# Audit comparison: `Browder-Minty-Surjective`

Verdict: PASS

## Source reconstruction

- **Source:** H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Problem 31, Part B, Question 3 (printed pp. 483–484); related PDE application in Evans (2010), §9.1.
- **Premises in source:**
  - A reflexive real Banach space $X$ with continuous dual $X'$.
  - An operator $A : X \to X'$ that is monotone, continuous (here weakened to hemicontinuous along segments), and coercive.
- **Conclusion in source:** $A$ is surjective onto $X'$.

## Binder table

Target declaration: `AnalysisBase.Monotone.browder_minty_surjective` in `Challenges.AnalysisBase.Monotone.BrowderMinty`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type u_1}`, `[NormedAddCommGroup X]`, `[NormedSpace ℝ X]` | source | Real normed space $X$ in Brezis Problem 31. |
| `(hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))` | source | Reflexivity of $X$ (surjectivity of the canonical isometry $J : X \to X''$, which also implies completeness of $X$). |
| `{A : X → StrongDual ℝ X}` | source | Operator $A : X \to X'$. |
| `(hmono : IsMonotoneOperator Set.univ A)` | source | Monotonicity of $A$ on all of $X$. |
| `(hhemi : IsHemicontinuousOperator Set.univ A)` | ruled | Generalizes Brezis Problem 31's norm continuity to hemicontinuity along line segments, as permitted by plan.md section 14; see proof sketch below. |
| `(hcoer : IsCoerciveOperator Set.univ A)` | source | Coercivity of $A$ on all of $X$ (in the project's base-point shifted form `⟨Av - Av₀, v - v₀⟩ / ‖v‖ → +∞`). |

## Generalization proof sketch

Every norm-continuous operator $A : X \to X'$ is hemicontinuous along segments, so `browder_minty_surjective` directly implies Brezis Problem 31, Part B, Question 3. Conversely, for any $f \in X'$, $B(v) = A(v) - f$ remains monotone, hemicontinuous, and coercive on the reflexive space $X$. By the Minty–Browder variational inequality on $K = X$ (proved via finite-dimensional Brouwer fixed points on finite-dimensional subspaces, weak compactness in the reflexive space $X$, and Minty's trick using only hemicontinuity along segments), there exists $u \in X$ with $\langle A u - f, v - u \rangle \ge 0$ for all $v \in X$; taking $v = u \pm w$ gives $A u = f$.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** For each $f \in X'$, the preimage $u \in X$ depends on $X, A, f$.
- **No junk values or vacuity:** Coercivity is a limit along the cobounded filter (`‖v‖ → ∞`), so division by `‖v‖` at `v = 0` does not affect the limit. On the zero space, `A` is vacuously surjective since `X'` is a singleton.
- **Note vs. Lean:** The note's Statement and Fidelity section match `browder_minty_surjective` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Browder-Minty-Surjective`.
