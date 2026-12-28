# Fidelity audit: `Projected-Mather-Set`

- **Note:** `vault/PDEBase/Control/Projected-Mather-Set.md` (`Projected-Mather-Set`)
- **Lean declaration:** `PDEBase.Control.projectedMatherSet` in `lean/PDEBase/Spec/Control/MatherMeasures.lean:99-102`
- **Challenge:** none (`Spec/` definition)
- **Fingerprint:** `940e1b9d1cb5b9c4b4751451caca186d83e35db6e8ce2edf36558f413a85e2ba`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Definition 7.11 (lines 418–423)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decision 1 of 13 December 2026, line 883)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. Tran (`chapter-weakkam.tex:418-422`, Definition 7.11) defines the projected Mather set as $\mathcal{M}_0 = \pi(\widetilde{\mathcal{M}}_0) \subseteq \mathbb{T}^n$, where $\pi(x, v) = x$ is the natural projection $\mathbb{T}^n \times \mathbb{R}^n \to \mathbb{T}^n$.
2. Owner decision 1 (`docs/proposals/TRAN-CH7-STATEMENTS.md:883`) expresses the Mather and Aubry sets in the lift to $\mathbb{R}^n$.

## Exact Lean signature and body

```lean
def projectedMatherSet {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Prod.fst '' matherSet L
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{T}^n$ (`chapter-weakkam.tex:418-422`). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L$ determining the Mather set (`chapter-weakkam.tex:411-422`). |

## Definition verdicts

1. **Body:** `Prod.fst '' matherSet L` equals $\{x \in \mathbb{R}^n : \exists v \in \mathbb{R}^n, ([x], v) \in \mathrm{matherSetTorus}\ L\}$, faithfully transcribing $\mathcal{M}_0 = \pi(\widetilde{\mathcal{M}}_0)$ in the lift per owner decision 1. PASS.
2. **Carrier / type:** `Set (EuclideanSpace ℝ (Fin n))`, the $\mathbb{Z}^n$-invariant lifted subset of $\mathbb{R}^n$ matching owner decision 1 and `projectedAubrySet`. PASS.
3. **Well-defined independently of representatives:** Because `matherSet L = torusPhaseProj n ⁻¹' matherSetTorus L`, membership depends only on `torusQuotient n x`, is $\mathbb{Z}^n$-invariant, and chooses no section representative. PASS.
4. **Characterizes what the source means:** Faithfully characterizes the canonical $\mathbb{Z}^n$-invariant lift of Tran's $\mathcal{M}_0 = \pi(\widetilde{\mathcal{M}}_0)$. Non-trivial: under `IsPeriodicTonelli L θ`, nonempty because `matherSet L` is nonempty; for $L(x, v) = \frac12 \lVert v \rVert^2 + V(x)$ with periodic $V \ge 0$ vanishing precisely on $\mathbb{Z}^n$, `projectedMatherSet L` is $\mathbb{Z}^n$, a proper closed $\mathbb{Z}^n$-invariant subset. PASS.
5. **Arbitrary choice / junk values:** No `Classical.choose` or fallback value; inherits no junk values under `IsPeriodicTonelli L θ`. PASS.

## Note and coherence checks

- `vault/PDEBase/Control/Projected-Mather-Set.md` matches the Lean definition and documents owner decision 1 accurately.
- `python3 tools/mfg.py coherence`: `1544 notes, 0 problems`, zero mechanical warnings.

Verdict: PASS
