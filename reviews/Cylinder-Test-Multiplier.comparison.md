Verdict: PASS

# Audit Comparison: Cylinder-Test-Multiplier

- **Note:** `vault/AnalysisBase/Sobolev/Cylinder-Test-Multiplier.md`
- **Lean declaration:** `AnalysisBase.Sobolev.cylinder_test_multiplier`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderDensity`
- **Fingerprint:** `4c0dfb3363d4cea5ba43103b77ce9c8a4da57512e0e457982cd28abe65cf2cff`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., Chapter 5, §5.2.3, Theorem 1(iv), p. 261.

## Source Reconstruction

In Evans (2010), §5.2.3, Theorem 1(iv) (p. 261), let $U \subset \mathbb{R}^n$ be open, $u \in W^{k,p}(U)$, and $\zeta \in C_c^\infty(U)$. Then $\zeta u \in W^{k,p}(U)$ and for every multiindex $|\alpha| \le k$, the weak derivative $D^\alpha(\zeta u)$ is given by the Leibniz rule $\sum_{\beta \le \alpha} \binom{\alpha}{\beta} D^\beta \zeta \, D^{\alpha - \beta} u$. For first-order derivatives ($|\alpha| = 1$), this reduces to $D_i(\zeta u) = (\partial_i \zeta) u + \zeta D_i u$.

## Comparison

1. **Setting and fidelity:** The formal theorem is the first-order periodic space-time cylinder analogue on $\mathbb{R} \times \mathbb{T}^d$ with finite cylinder measure $\mu_{d,T}$ (`cylinderMeasure d T`), stated for a single integrable weak derivative pair (`HasWeakTimeDeriv` or `HasWeakSpaceDeriv`) multiplied by a globally $C^1$ spatially periodic test `φ : C1PeriodicTest d` (with no time-face vanishing condition required on `φ`). The note's Fidelity section clearly states all adaptations: first-order only, single directional weak derivative pair with no exponent parameter $p$, globally $C^1$ spatially periodic multiplier (bounded with bounded first derivatives on the finite cylinder), and the project's cylinder weak-test convention.
2. **Note vs. Lean:** Exact match. Both conjuncts (time derivative and spatial derivative for all `i : Fin d`) match the Statement and Fidelity verbatim.
3. **Vacuity, junk values, and edge cases:**
   - `C1PeriodicTest d` bundles global $C^1$ regularity, so `φ.timeDeriv` and `φ.spaceDeriv i` are genuine classical derivatives everywhere (no junk values).
   - `HasWeakTimeDeriv` and `HasWeakSpaceDeriv` include `Integrable` for both function and derivative, so the conclusions certify integrability of `φ * f` and `φ' * f + φ * g` (no junk integrals).
   - All $d \in \mathbb{N}$ and $T \in \mathbb{R}$ are covered ($T \le 0$ has zero measure; $d = 0$ has vacuous spatial conjunct).
   - No `p` exponent parameter is present, so no $p = \infty$ endpoint is omitted.
4. **Coherence:** No coherence warnings for `Cylinder-Test-Multiplier`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Spatial torus dimension for the periodic cylinder setting (plan.md section 14). |
| `{T : ℝ}` | ruled | Time horizon for the cylinder measure $\mu_{d,T}$ (plan.md section 14). |
| `(φ : C1PeriodicTest d)` | source | The $C^1$ multiplier (cylinder analogue of $\zeta$ in Evans §5.2.3 Theorem 1(iv); bundles global $C^1$ regularity and spatial periodicity). |
| `∀ {f g : ℝ × UnitAddTorus (Fin d) → ℝ}, HasWeakTimeDeriv f g` | source | Input function and its integrable weak time derivative pair on the cylinder. |
| `∀ (i : Fin d) {f g : ℝ × UnitAddTorus (Fin d) → ℝ}, HasWeakSpaceDeriv i f g` | source | Spatial coordinate index, input function, and its integrable weak spatial derivative pair on the cylinder. |
