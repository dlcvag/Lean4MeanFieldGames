# Audit comparison: `Strictly-Monotone-Injective`

Verdict: PASS

## Source reconstruction

- **Source:** Abstract uniqueness principle underlying Evans (2010), §9.1, Theorem 4 (pp. 532–533) and Brezis (2011), §5.3, Remark 8(a) (p. 140).
- **Premises:** A real normed space $X$, an operator $A : X \to X'$, and strict monotonicity $\langle Au - Av, u - v \rangle > 0$ for all $u \neq v$.
- **Conclusion:** $A$ is injective.

## Binder table

Target declaration: `AnalysisBase.Monotone.strictly_monotone_injective` in `Challenges.AnalysisBase.Monotone.BrowderMinty`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type u_1}`, `[NormedAddCommGroup X]`, `[NormedSpace ℝ X]` | ruled | Generalizes Brezis Remark 8(a)'s Hilbert space to an arbitrary real normed space (matching plan.md section 14 for functional analysis); see proof sketch below. |
| `{A : X → StrongDual ℝ X}` | ruled | Generalizes a bounded linear operator to an arbitrary nonlinear map $A : X \to X'$, as permitted by plan.md section 14; see proof sketch below. |
| `(hstrict : ∀ u v : X, u ≠ v → 0 < (A u - A v) (u - v))` | source | Strict monotonicity of $A$. |

## Generalization proof sketch

For any real normed space $X$ and arbitrary map $A : X \to X'$ satisfying `hstrict`, if $A u = A v$ with $u \neq v$, then `hstrict u v` yields `0 < (A u - A v) (u - v) = 0 (u - v) = 0`, a contradiction. Hence $u = v$, so $A$ is injective.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** Purely algebraic contradiction using `StrongDual ℝ X` evaluation; no completeness, reflexivity, linearity, or continuity is assumed.
- **Note vs. Lean:** The note's Statement and Fidelity section match `strictly_monotone_injective` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Strictly-Monotone-Injective`.
