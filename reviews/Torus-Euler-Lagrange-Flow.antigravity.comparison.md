# Fidelity audit: `Torus-Euler-Lagrange-Flow`

- **Note:** `vault/PDEBase/Control/Torus-Euler-Lagrange-Flow.md` (`Torus-Euler-Lagrange-Flow`)
- **Lean declaration:** `PDEBase.Control.torusEulerLagrangeFlow` in `lean/PDEBase/Spec/Control/LagrangianFlow.lean:99-102`
- **Challenge:** none (`Spec/` definition)
- **Fingerprint:** `049dfc6438c892b088ce0f14b29c92958ef9e53f45ea049cc9e3e759adb3a193`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Euler–Lagrange flow $\{\Phi_t\}_{t \in \mathbb{R}}$ on $\mathbb{T}^n \times \mathbb{R}^n$ (lines 320–324, 327–333)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decision 1 of 13 December 2026, line 883)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. Tran (`chapter-weakkam.tex:320-324, 327-333`) uses the Euler–Lagrange flow $\Phi_t$ directly on $\mathbb{T}^n \times \mathbb{R}^n$ to define flow-invariant probability measures.

## Exact Lean signature and body

```lean
def torusEulerLagrangeFlow {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (q : TorusPhase n) : TorusPhase n :=
  torusPhaseProj n (eulerLagrangeFlow L t (torusPhaseLift n q))
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex:320-333`). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L$ determining the Euler–Lagrange flow. |
| `(t : ℝ)` | `source` | Flow time $t \in \mathbb{R}$ (`chapter-weakkam.tex:320-324`). |
| `(q : TorusPhase n)` | `source` | Phase-space point on $\mathbb{T}^n \times \mathbb{R}^n$ (`TorusPhase n` per owner decision 1, `docs/proposals/TRAN-CH7-STATEMENTS.md:883`). |

## Definition verdicts

1. **Body:** `torusPhaseProj n (eulerLagrangeFlow L t (torusPhaseLift n q))` lifts `q` to $\mathbb{R}^n \times \mathbb{R}^n$, applies `eulerLagrangeFlow L t`, and projects back to `TorusPhase n`. Under `IsPeriodicTonelli L θ`, this gives the exact quotient Euler–Lagrange flow on $\mathbb{T}^n \times \mathbb{R}^n$. PASS.
2. **Carrier / type:** Plain function `ℝ → TorusPhase n → TorusPhase n` (`TorusPhase n = UnitAddTorus (Fin n) × EuclideanSpace ℝ (Fin n)`, owner decision 1). PASS.
3. **Well-defined independently of representatives:** Although the definition evaluates `eulerLagrangeFlow L t` at `torusPhaseLift n q = (torusSection n q.1, q.2)`, under `IsPeriodicTonelli L θ`, `eulerLagrangeFlow_periodic` proves $\Phi_t(x + k, v) = (x(t) + k, v(t))$ for all $k \in \mathbb{Z}^n$, so `torusPhaseProj n (eulerLagrangeFlow L t (x, v))` takes the same value for every Euclidean representative $x$ of $q.1 \in \mathbb{T}^n$. PASS.
4. **Characterizes what the source means:** Under `IsPeriodicTonelli L θ`, characterizes Tran's torus flow $\Phi_t : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{T}^n \times \mathbb{R}^n$ uniquely, and inherits continuity and the group law from `continuous_eulerLagrangeFlow`, `eulerLagrangeFlow_periodic`, and `eulerLagrangeFlow_add`. Non-trivial: for $L(x, v) = \frac12 \lVert v \rVert^2$, it maps $([x], v)$ to $([x + tv], v)$. PASS.
5. **Arbitrary choice / junk values:** No `Classical.choose` in `torusEulerLagrangeFlow` itself; `torusSection n` is canonical (half-open unit cell `(0, 1]^n`) and independent of choice under `IsPeriodicTonelli L θ` by `eulerLagrangeFlow_periodic`, while `eulerLagrangeFlow` avoids its fallback by `existsUnique_eulerLagrangeCurve`. PASS.

## Note and coherence checks

- `vault/PDEBase/Control/Torus-Euler-Lagrange-Flow.md` accurately matches the Lean definition and `## Fidelity` remarks.
- `python3 tools/mfg.py coherence`: `1544 notes, 0 problems`, zero mechanical warnings.

Verdict: PASS
