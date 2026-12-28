# Fidelity audit: `Euler-Lagrange-Curve`

- **Note:** `vault/PDEBase/Control/Euler-Lagrange-Curve.md` (`Euler-Lagrange-Curve`)
- **Lean declaration:** `PDEBase.Control.IsEulerLagrangeCurve` in `lean/PDEBase/Spec/Control/LagrangianFlow.lean:49-53`
- **Challenge:** none (`Spec/` definition)
- **Fingerprint:** `3e12980a46c5d682a0b215bb4d6ae194b41c42d129c6fa6f6145967c97e0c5d8`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, equation of `eq: EL initial value` (lines 313–324)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. Tran (`chapter-weakkam.tex:313-324`) writes the Euler–Lagrange initial-value problem `eq: EL initial value`:
   $$\frac{d}{dt}\left(D_v L(x(t), x'(t))\right) = D_x L(x(t), x'(t))$$
   on $t \in \mathbb{R}$ for a curve $x(t)$ and a Lagrangian $L(x, v)$ under Chapter 7's standing assumption `eq: L weak KAM`.

## Exact Lean signature and body

```lean
def IsEulerLagrangeCurve {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ 1 γ ∧
    ∀ t : ℝ, HasDerivAt (fun s => DvL L (γ s) (deriv γ s)) (DxL L (γ t) (deriv γ t)) t
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $n$ in `eq: EL initial value` (`chapter-weakkam.tex:314-319`). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L(x, v)$ in `eq: EL initial value`. |
| `(γ : ℝ → EuclideanSpace ℝ (Fin n))` | `source` | Candidate Euler–Lagrange curve $x : \mathbb{R} \to \mathbb{R}^n$ (`chapter-weakkam.tex:316`). |

## Definition verdicts

1. **Body:** `ContDiff ℝ 1 γ ∧ ∀ t : ℝ, HasDerivAt (fun s => DvL L (γ s) (deriv γ s)) (DxL L (γ t) (deriv γ t)) t` transcribes $\frac{d}{dt}(D_v L(\gamma(t), \gamma'(t))) = D_x L(\gamma(t), \gamma'(t))$ on $\mathbb{R}$ (`chapter-weakkam.tex:316`) directly without expanding into a second-order system. Requiring `ContDiff ℝ 1 γ` and pointwise differentiability of the momentum $s \mapsto D_v L(\gamma(s), \gamma'(s))$ is the natural weakest classical regularity in which both sides are defined, and under `IsPeriodicTonelli L θ` it is equivalent to classical $C^2$ solutions via the Hamiltonian system. PASS.
2. **Carrier / type:** `Prop` predicate on `(L, γ)` with curves in `EuclideanSpace ℝ (Fin n)`, matching the Euclidean lift used across `PDEBase.Control`. PASS.
3. **Well-defined independently of representatives:** Direct predicate on curves $\gamma : \mathbb{R} \to \mathbb{R}^n$; no quotient representatives are chosen, and for $\mathbb{Z}^n$-periodic $L$ the predicate is $\mathbb{Z}^n$-translation invariant. PASS.
4. **Characterizes what the source means:** Faithfully characterizes global Euler–Lagrange curves of $L$ on $\mathbb{R}$. Non-trivial: for $L(x, v) = \frac12 \lVert v \rVert^2$, `IsEulerLagrangeCurve L γ` holds iff $\gamma(t) = x + t v$ is affine (and fails for $\gamma(t) = t^2 e_1$). PASS.
5. **Arbitrary choice / junk values:** No `Classical.choose`. `ContDiff ℝ 1 γ` ensures `deriv γ` is genuine everywhere without hitting Lean's `0`-fallback. `DvL` and `DxL` use `gradient`, which falls back to `0` for non-differentiable `L`, but every theorem using this definition assumes `IsPeriodicTonelli L θ` (giving `ContDiff ℝ 2 (Function.uncurry L)`), making both `DvL` and `DxL` genuine partial gradients everywhere; this is transparently documented in `## Fidelity` item 2. PASS.

## Note and coherence checks

- `vault/PDEBase/Control/Euler-Lagrange-Curve.md` accurately describes the Lean definition and `## Fidelity` remarks.
- `python3 tools/mfg.py coherence`: `1544 notes, 0 problems`, zero mechanical warnings.

Verdict: PASS
