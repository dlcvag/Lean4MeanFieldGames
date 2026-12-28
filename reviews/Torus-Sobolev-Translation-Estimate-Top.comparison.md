Verdict: PASS

# Audit Comparison: Torus-Sobolev-Translation-Estimate-Top

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Sobolev-Translation-Estimate-Top.md`
- **Lean declaration:** `AnalysisBase.Sobolev.norm_torusTranslate_value_sub_le_top`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusLipschitz`
- **Fingerprint:** `1da7f1cad44c5c499b9a4bfa608af69fde8949df487b2736bd0a37c197ff584a`
- **Sources:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Proposition 9.3, p. 267 and Theorem 9.16, p. 286; Evans (2010), *Partial Differential Equations*, 2nd ed., §5.7, pp. 287–289.

## Source Reconstruction

In Brezis (2011), Proposition 9.3 (p. 267), for $u \in W^{1,\infty}$ the translation estimate $\|\tau_h u - u\|_{L^\infty} \le \|h\| \|\nabla u\|_{L^\infty}$ holds (which is used in Theorem 9.16, p. 286). On the unit torus $\mathbb{T}^d$ with Haar probability measure $\mu_d$, this yields $\|\tau_h v(u) - v(u)\|_{L^\infty} \le d \|h\|_2 \sum_{i=1}^d \|\partial_i u\|_{L^\infty}$ for all $u \in W^{1,\infty}(\mathbb{T}^d)$ and $h \in \mathbb{R}^d$.

## Comparison

1. **Setting and fidelity:** Exact match with the periodic $p = \infty$ endpoint translation estimate (`plan.md section 14`), complementing `Torus-Sobolev-Translation-Estimate`. Fidelity transparently notes the non-optimal factor `d` and explains the periodic adaptation.
2. **Note vs. Lean:** Exact match. All binders, `Lp.compMeasurePreserving` translation, and the explicit bound `(d : ℝ) * ‖h‖ * ∑ i, ‖Torus.gradient i u‖` match the Statement verbatim.
3. **Constants:** Explicit factor `d`, independent of `u` and `h`.
4. **Vacuity, junk values, and edge cases:**
   - `Lp.compMeasurePreserving` acts directly on `Lp` equivalence classes (independent of representatives).
   - `d = 0` gives `0 ≤ 0`.
5. **Coherence:** No coherence warnings for `Torus-Sobolev-Translation-Estimate-Top`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (plan.md section 14). |
| `(u : Torus.W1p d ⊤)` | source | Input torus Sobolev function $u \in W^{1,\infty}(\mathbb{T}^d)$ (Brezis Proposition 9.3 at $p = \infty$). |
| `(h : EuclideanSpace ℝ (Fin d))` | source | Translation displacement vector $h \in \mathbb{R}^d$ in Brezis Proposition 9.3. |
