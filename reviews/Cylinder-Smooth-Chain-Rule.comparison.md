Verdict: PASS

# Audit Comparison: Cylinder-Smooth-Chain-Rule

- **Note:** `vault/AnalysisBase/Sobolev/Cylinder-Smooth-Chain-Rule.md`
- **Lean declaration:** `AnalysisBase.Sobolev.cylinder_smooth_chain_rule`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderDensity`
- **Fingerprint:** `d64ca2db58fd5ff8a9b7515cb662c2a7880ce5a0206a085b0254c9371c35898a`
- **Source:** Evans and Gariepy (2015), *Measure Theory and Fine Properties of Functions*, rev. ed., §4.2.2, Theorem 4.4(ii), p. 153 (and the finite-measure remark on the same page).

## Source Reconstruction

In Evans–Gariepy (2015), §4.2.2, Theorem 4.4(ii) (p. 153), let $U \subset \mathbb{R}^n$ be open, $F \in C^1(\mathbb{R})$ with $F' \in L^\infty(\mathbb{R})$ and $F(0) = 0$, and $f \in W^{1,p}(U)$ ($1 \le p < \infty$). Then $F \circ f \in W^{1,p}(U)$ with weak derivatives $D_i(F \circ f) = (F' \circ f) D_i f$. The remark on the same page notes that when $\mathcal{L}^n(U) < \infty$, the condition $F(0) = 0$ is unnecessary (since constant functions belong to $L^p(U)$).

## Comparison

1. **Setting and fidelity:** The formal theorem is the periodic space-time cylinder analogue on $\mathbb{R} \times \mathbb{T}^d$ with finite cylinder measure $\mu_{d,T}$ (`cylinderMeasure d T`), formulated for a single integrable weak derivative pair (`HasWeakTimeDeriv` or `HasWeakSpaceDeriv`) at a time rather than a full $W^{1,p}$ space. Because `cylinderMeasure d T` is finite for every $T \in \mathbb{R}$, $G(0) = 0$ is omitted, matching Evans–Gariepy's finite-measure remark. The note's Fidelity section explains all adaptations accurately (cylinder domain, single $L^1$ weak derivative pair with no exponent parameter, pointwise bound on continuous $G'$ equivalent to $G' \in L^\infty$, omission of $G(0) = 0$, and `smooth` in the Lean name despite requiring only $C^1$).
2. **Note vs. Lean:** Exact match. Every hypothesis and both conjuncts of the conclusion (`HasWeakTimeDeriv` and `HasWeakSpaceDeriv i` for all `i : Fin d`) match the Statement verbatim.
3. **Vacuity, junk values, and edge cases:**
   - `ContDiff ℝ 1 G` guarantees $G$ is differentiable everywhere, so `deriv G` is the genuine classical derivative (no junk 0).
   - `HasWeakTimeDeriv` and `HasWeakSpaceDeriv` require `Integrable f` and `Integrable g` with respect to `cylinderMeasure d T`, so the conclusion also asserts integrability of `G ∘ f` and `(deriv G ∘ f) * g` (no junk integrals).
   - All $d \in \mathbb{N}$ and $T \in \mathbb{R}$ are covered ($T \le 0$ has zero measure; $d = 0$ has vacuous spatial conjunct).
   - No `p` exponent parameter is present, so no $p = \infty$ endpoint is omitted.
4. **Coherence:** No coherence warnings for `Cylinder-Smooth-Chain-Rule`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Spatial torus dimension for the periodic cylinder setting (plan.md section 14). |
| `{T : ℝ}` | ruled | Time horizon for the cylinder measure $\mu_{d,T}$ (plan.md section 14). |
| `{G : ℝ → ℝ}` | source | The outer scalar function $F$ in Evans–Gariepy §4.2.2 Theorem 4.4(ii). |
| `(hG : ContDiff ℝ 1 G)` | source | The $C^1(\mathbb{R})$ regularity hypothesis on $G$ from Theorem 4.4(ii). |
| `{C : ℝ}` | source | Explicit upper bound witness for the $L^\infty$ bound on $G'$ (equivalent to $G' \in L^\infty$ since $G'$ is continuous). |
| `(hC : ∀ s, ‖deriv G s‖ ≤ C)` | source | Pointwise global bound on $G'$, equivalent to $G' \in L^\infty(\mathbb{R})$ for $G \in C^1(\mathbb{R})$. |
| `∀ {f g : ℝ × UnitAddTorus (Fin d) → ℝ}, HasWeakTimeDeriv f g` | source | Input function and its integrable weak time derivative (cylinder analogue of a weak derivative in Theorem 4.4(ii)). |
| `∀ (i : Fin d) {f g : ℝ × UnitAddTorus (Fin d) → ℝ}, HasWeakSpaceDeriv i f g` | source | Spatial coordinate index, input function, and its integrable weak spatial derivative in direction $i$. |
