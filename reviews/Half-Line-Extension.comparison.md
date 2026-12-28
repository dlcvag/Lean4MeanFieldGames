Verdict: PASS

# Audit Comparison: Half-Line-Extension

- **Note:** `vault/MFG/Potential/Half-Line-Extension.md`
- **Lean declaration:** `MFG.Potential.halfLineExtend` (in `lean/MFG/Spec/Potential/Basic.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `22a8c5af01ac85ad2fa3e8752e9ed47b37b4593e83c72a411452fedadf52994c`
- **Source:** Gomes and Ricciardi (2026), *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (`gomesTimeDependentFirstOrder2024`), §2.2, eq. (2.9), p. 6.

## Source Reconstruction

In Gomes and Ricciardi (2026), §2.2, eq. (2.9) (p. 6), the Legendre transform of a coupling primitive $F$ defined on nonnegative densities $m \ge 0$ is the one-sided supremum $F^*(\alpha) = \sup_{m \ge 0} (\alpha m - F(m))$. Extending $F$ by $+\infty$ on $(-\infty, 0)$ yields the extended-real function $\tilde{F}(m) = F(m)$ for $m \ge 0$ and $+\infty$ for $m < 0$, whose standard Fenchel conjugate on $\mathbb{R}$ equals $\sup_{m \ge 0} (\alpha m - F(m))$.

## Definition Verdicts

1. **Body:** `if 0 ≤ m then (F m : EReal) else ⊤` — exact piecewise definition matching $\tilde{F}$. **PASS.**
2. **Carrier / type:** `(F : ℝ → ℝ) (m : ℝ) : EReal` — standard extended-real codomain `EReal` so `conjugate (halfLineExtend F)` matches the one-sided Legendre transform. **PASS.**
3. **Well-definedness independent of representatives:** Operates directly on `ℝ → ℝ` and `ℝ`; no quotient or representative choice is involved. Values of `F` on `(-∞, 0)` are ignored. **PASS.**
4. **Characterization vs. mere consistency:** Exactly characterizes the $+\infty$-extension of `F` from `[0, ∞)` to `ℝ`, so that its Fenchel conjugate equals the one-sided supremum in eq. (2.9). **PASS.**
5. **Arbitrary choice / junk values:** None (only `Classical.propDecidable` for `0 ≤ m`, which is canonical on `ℝ`). **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity accurately describe the definition and its role.
- **Coherence:** No coherence warnings for `Half-Line-Extension`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(F : ℝ → ℝ)` | source | Coupling primitive function on densities $m \ge 0$ in Gomes–Ricciardi §2.2 eq. (2.9). |
| `(m : ℝ)` | source | Density argument $m \in \mathbb{R}$ at which the extended-real function is evaluated. |
