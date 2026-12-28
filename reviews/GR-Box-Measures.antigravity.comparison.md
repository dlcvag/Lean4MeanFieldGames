# Fidelity audit: `GR-Box-Measures`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Box-Measures.md`
- **Lean:** `GomesRicciardiChallenge.boxMeasure`, `GomesRicciardiChallenge.cylMeasure`, `GomesRicciardiChallenge.faceMeasure`, `GomesRicciardiChallenge.surfaceMeasure`, `GomesRicciardiChallenge.lateralFaceMeasure`, `GomesRicciardiChallenge.lateralMeasure`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (lines 471, 491, 497, 814).
- **Fingerprint:** `acd49f7d6b74521bb2ade71f38ec16eecf018e185424a3ecd35b60186f1dc2f4`

## Premises first

From `final_version.tex`:
- On the rectangular domain $\Omega = \prod_{i=1}^N (a_i, b_i)$ and cylinder $Q_T = (0,T) \times \Omega$, integrals use:
  - $N$-dimensional Lebesgue measure $dx$ on $\Omega$,
  - $(N+1)$-dimensional Lebesgue measure $dx\,dt$ on $Q_T$,
  - $(N-1)$-dimensional surface measure on $\partial\Omega$ (which for a box is the sum of $(N-1)$-dimensional Lebesgue measures on its $2N$ open faces, or counting measure on $\{a_1, b_1\}$ when $N = 1$),
  - product measure $dt \otimes d\sigma$ on $(0,T) \times \partial\Omega$ (and per-face signed surface integrals in Gauss–Green identities).

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}` | standing | Ambient spatial dimension |
| `(a b : Point N)` | source | Box endpoints (`item10`, l. 2342) |
| `(T : ℝ)` (in `cylMeasure`, `lateralMeasure`, `lateralFaceMeasure`) | source | Terminal time $T$ (`problem_mfg`, l. 377) |
| `(i : Fin N)` (in `faceMeasure`, `lateralFaceMeasure`) | source | Coordinate index of the face normal |
| `(c : ℝ)` (in `faceMeasure`) | typing | Hyperplane level $x_i = c$ (instantiated at $a_i$ and $b_i$) |
| `(upper : Bool)` (in `lateralFaceMeasure`) | typing | Selects upper face $\{x_i = b_i\}$ (`true`, outward normal $+e_i$) or lower face $\{x_i = a_i\}$ (`false`, outward normal $-e_i$) |

## Definition checks

- **Body:**
  - `boxMeasure := volume.restrict (boxOpen a b)` and `cylMeasure := volume.restrict (cylinder a b T)` are exact restrictions of Lebesgue measure.
  - `faceMeasure a b i c := Measure.pi fun j => if j = i then Measure.dirac c else volume.restrict (Ioo (a j) (b j))` gives $(N-1)$-dimensional Lebesgue measure on the open face $\{x_i = c\}$ (and Dirac mass at $c$ when $N = 1$).
  - `surfaceMeasure a b := ∑ i, (faceMeasure a b i (a i) + faceMeasure a b i (b i))` sums over all $2N$ faces; face intersections (edges/corners) have zero measure under each summand.
  - `lateralMeasure` and `lateralFaceMeasure` form the product of `volume.restrict (Ioo 0 T)` with `surfaceMeasure` and `faceMeasure` respectively.
- **Carrier / type:** All return `Measure (Point N)` or `Measure (SpaceTime N)`, matching the carrier of `GR-Box-And-Cylinder` (owner decision of 24 November 2026, `docs/GR_GU_QUESTIONS.md`, question 1).
- **Representative independence:** Standard measure constructions; no quotient representatives involved.
- **Characterization:** Exact match for Lebesgue and surface measures on a rectangular box.
- **Arbitrary choice / junk values:** None.

## Source vs note and note vs Lean

- Source vs note: Accurate; Fidelity explicitly notes the face-sum representation vs $\mathcal{H}^{N-1}$ and the $N=1$ Dirac case.
- Note vs Lean: All 6 declarations match the note's Statement verbatim.
- Non-vacuity: Standard (all measures are nonzero finite measures whenever $N \ge 1$, $a_i < b_i$, $T > 0$).

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Box-Measures`.

Verdict: PASS
