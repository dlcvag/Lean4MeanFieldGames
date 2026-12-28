# Fidelity audit: `Euler-Lagrange-Flow`

- **Note:** `vault/PDEBase/Control/Euler-Lagrange-Flow.md` (`Euler-Lagrange-Flow`)
- **Lean declaration:** `PDEBase.Control.eulerLagrangeFlow` in `lean/PDEBase/Spec/Control/LagrangianFlow.lean:61-69`
- **Challenge:** none (`Spec/` definition)
- **Fingerprint:** `cbffd2cd1155cb3119ec968be044b3a8d9a920ac465f2b15462b16586b2a3c92`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Euler–Lagrange flow $\{\Phi_t\}_{t \in \mathbb{R}}$ defined from `eq: EL initial value` (lines 313–324)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. Tran (`chapter-weakkam.tex:313-324`) defines $\Phi_t(x, v) = (x(t), v(t))$ for all $t \in \mathbb{R}$, where $x(\cdot)$ solves the Euler–Lagrange initial-value problem `eq: EL initial value` with $x(0) = x$, $x'(0) = v$ and $v(t) = x'(t)$, implicitly relying on global existence and uniqueness under Chapter 7's standing assumption `eq: L weak KAM`.

## Exact Lean signature and body

```lean
def eulerLagrangeFlow {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  open Classical in
  if h : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsEulerLagrangeCurve L γ ∧ γ 0 = z.1 ∧ deriv γ 0 = z.2 then
    (h.choose t, deriv h.choose t)
  else z
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $n$ (`chapter-weakkam.tex:314-324`). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L(x, v)$. |
| `(t : ℝ)` | `source` | Flow time $t \in \mathbb{R}$ (`chapter-weakkam.tex:320-324`). |
| `(z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` | `source` | Initial state $(x, v) \in \mathbb{R}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex:317, 323`). |

## Definition verdicts

1. **Body:** `if h : ∃ γ, IsEulerLagrangeCurve L γ ∧ γ 0 = z.1 ∧ deriv γ 0 = z.2 then (h.choose t, deriv h.choose t) else z` defines $\Phi_t(x, v) = (\gamma(t), \gamma'(t))$ where $\gamma$ solves `eq: EL initial value` (`chapter-weakkam.tex:314-324`). Because `h` does not depend on `t`, `t ↦ eulerLagrangeFlow L t z` follows one consistent curve whenever one exists. PASS.
2. **Carrier / type:** Plain function `ℝ → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))`, representing the lifted flow on $\mathbb{R}^n \times \mathbb{R}^n$ without bundling proof fields into `Spec/` (the torus quotient flow is `torusEulerLagrangeFlow`). PASS.
3. **Well-defined independently of representatives:** Direct function on $\mathbb{R}^n \times \mathbb{R}^n$ with no quotient representatives; under `IsPeriodicTonelli L θ`, `eulerLagrangeFlow_periodic` ensures $\mathbb{Z}^n$-equivariance so `torusEulerLagrangeFlow` is independent of lift representatives. PASS.
4. **Characterizes what the source means:** Under Chapter 7's standing assumption `IsPeriodicTonelli L θ`, `existsUnique_eulerLagrangeCurve` establishes that the Euler–Lagrange curve exists and is unique for every `(x, v)`, so `eulerLagrangeFlow L t z` agrees uniquely with Tran's $\Phi_t(x, v) = (x(t), x'(t))$. Non-trivial: for $L(x, v) = \frac12 \lVert v \rVert^2$, $\Phi_t(x, v) = (x + tv, v) \ne (x, v)$ when $t \ne 0$ and $v \ne 0$. PASS.
5. **Arbitrary choice / junk values:** Uses `Classical.choose` (`h.choose`) and the fallback `else z` when no curve exists, following the same `Spec/` design as `velOfMom` and `effectiveHamiltonian`. Because `existsUnique_eulerLagrangeCurve` (placed before every measure target by `docs/proposals/TRAN-CH7-STATEMENTS.md:876-877, 893`) proves existence and uniqueness under `IsPeriodicTonelli L θ`, neither the choice nor the `else z` fallback is arbitrary or reached under the chapter's standing assumptions, and `ContDiff ℝ 1 h.choose` ensures `deriv h.choose t` is genuine everywhere. Both the choice and fallback are openly documented in the note. PASS.

## Note and coherence checks

- `vault/PDEBase/Control/Euler-Lagrange-Flow.md` accurately describes the Lean definition and `## Fidelity` remarks.
- `python3 tools/mfg.py coherence`: `1544 notes, 0 problems`, zero mechanical warnings.

Verdict: PASS
