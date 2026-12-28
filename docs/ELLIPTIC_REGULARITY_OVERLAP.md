# Elliptic regularity transfer: overlap map (foundation F4)

Drafted 18 November 2026. Companion to `docs/ELLIPTIC_REGULARITY_TRANSFER_PLAN.md`; the per-file table is `docs/ELLIPTIC_REGULARITY_TRANSFER.csv` (1,249 rows, one per source file). Nothing here was built or compiled: classification is by reading module docstrings, declaration lists and main statements, and by grepping Mathlib, TauCeti, the library on `main` and the library on the unlanded branch (`feat/gr-paper`).

## 0. What to know first

- **TauCeti, not named in the brief, changes the picture.** The pinned TauCeti (`v4.35.0`, plan section 14; `.lake/packages/TauCeti`) already contains, on `EuclideanSpace`, much of what the source proves: Weyl's lemma and the mean-value and sub-mean-value properties in every dimension; `W^{1,p}`, `W^{1,p}_0` and `W^{k,p}` with chain rule, truncation, Meyers–Serrin, Morrey, Trudinger, `W^{1,n} ⊆ BMO`; the Poincaré–Wirtinger inequality with a subset mean on convex sets; the critical Sobolev embedding on `W^{1,p}_0`; the Hardy–Littlewood maximal function, dyadic cubes, the Calderón–Zygmund decomposition and weak-type and strong-type theorems for Hörmander kernels, the John–Nirenberg inequality, Campanato's characterisation of Hölder continuity, the general Riesz–Thorin theorem, and Riesz-potential bounds; the Caccioppoli, logarithmic and power energy estimates; the Newtonian potential and the `L^p` Hessian bound (`n ≥ 3`); gradient Hölder estimates with coefficient freezing; and De Giorgi–Nash–Moser (local boundedness, oscillation decay, Hölder continuity, weak Harnack) in `Analysis/PDE/Regularity/`. Where it matches I record class `mathlib` or `partial` with the prefix `TauCeti (pinned upstream, not Mathlib)` in `where`. The plan's wave 14 and several other waves need re-checking against it before packets are cut.
- **The share that needs adapting falls below half.** Using Mathlib, the library and TauCeti, 43% of the source lines are `adapt` (section 2), at the low end of the plan's 40 to 55 per cent estimate. After the first, Mathlib-and-library-only pass it was 66%; the TauCeti pass removed 23 points, and an unchecked match could reverse part of that.
- **Unlanded branch.** 11,116 lines of eliminations (`library-branch`) rest on the branch `feat/gr-paper`, which is not on `main`; TauCeti offers the same results today, on its own bundled `W1p`, so F2 and F3 are linked.

## 1. Method, classes, confidence

Imports: every `import` / `public import PDEFoundation.…` line was parsed; closures are file-level and transitive. Headlines are the `result` theorems of the 36 `*Proof.lean` files plus `exists_holder_elliptic_scale_constant`, `exists_calderonZygmund_boundedGradient_highExponent` and `exists_ballDirichletInteriorGradient_solution` (39 in all; a headline is written `<X>Proof` for `PDE.<X>Proof.result`). File-level closure over-approximates real dependence.

Classes: `mathlib` (content already upstream: Mathlib, or TauCeti where `where` says so), `library-main`, `library-branch`, `carrier` (only exists because of `Fin d → ℝ` with a Euclidean copy, bundled `W1pFunction`/`H1Function` plumbing or `*Proof.lean` wrappers), `partial`, `adapt`.

Confidence: `checked` means I opened the source file (docstring, declaration list and main statement) and found the counterpart myself by grep; it does not mean proofs or every hypothesis were compared. `name-only` means classified from names and docstrings of a cluster. `checked`: 477 files, 71,522 lines; `name-only`: 772 files. Every file in Measure, Geometry, Ambient, FunctionalInequalities and Sobolev/WeakDerivative was opened. In Sobolev/W1p, H1, Ch4 and Inequalities every file was opened too, but rows later re-classified by a TauCeti match were downgraded to `name-only` unless I read the TauCeti statement.

## 2. Totals by class

| class | files | lines | share of lines |
|---|---:|---:|---:|
| adapt | 560 | 72,734 | 43.3% |
| partial | 299 | 39,212 | 23.4% |
| carrier | 197 | 20,934 | 12.5% |
| mathlib | 133 | 20,297 | 12.1% |
| library-main | 25 | 3,496 | 2.1% |
| library-branch | 35 | 11,116 | 6.6% |
| **total** | **1,249** | **167,789** | 100% |

Rows whose counterpart is in TauCeti: 283 files, 43,811 lines (102 `mathlib`, 181 `partial`).

### Adapt: inside and outside headline closures

| | files | lines |
|---|---:|---:|
| adapt, in some headline closure | 418 | 49,440 |
| adapt, in no headline closure | 142 | 23,294 |
| of which flagged 'candidate for not wanted' (planar square-trace/shell machinery and radial sharpness examples) | 80 | 15,276 |

**Source lines that truly need adapting**: low 72,734 (`adapt` only); middle 92,340 (`adapt` plus half of `partial`); high 111,946. Restricted to headline closures: 49,440 / 63,347 / 77,254. Removing the flagged cluster (15,276) lowers every figure by that amount. These are source lines: the adapted result will be shorter where it replaces coordinate bookkeeping (the plan's 70,000 to 90,000 lines need a 25 to 40 per cent shrink of the middle figure).

## 3. By block

| block | files | lines | adapt | partial | carrier | mathlib | lib-main | lib-branch |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Ambient | 26 | 3,131 | 811 | 1,125 | 1,195 | 0 | 0 | 0 |
| Analysis/(root) | 86 | 9,841 | 2,785 | 2,271 | 902 | 3,883 | 0 | 0 |
| Analysis/Gehring | 35 | 4,638 | 4,225 | 354 | 0 | 59 | 0 | 0 |
| Analysis/Inequalities | 58 | 6,259 | 2,303 | 1,955 | 0 | 2,001 | 0 | 0 |
| Analysis/Newtonian | 61 | 7,344 | 672 | 6,233 | 439 | 0 | 0 | 0 |
| Euler | 63 | 6,995 | 4,991 | 2,004 | 0 | 0 | 0 | 0 |
| FunctionalInequalities | 5 | 228 | 0 | 0 | 228 | 0 | 0 | 0 |
| FunctionalInequalities/BrunnMinkowski | 1 | 111 | 111 | 0 | 0 | 0 | 0 | 0 |
| FunctionalInequalities/Campanato | 7 | 777 | 0 | 697 | 0 | 80 | 0 | 0 |
| FunctionalInequalities/Isoperimetric | 7 | 1,516 | 1,516 | 0 | 0 | 0 | 0 | 0 |
| FunctionalInequalities/PrekopaLeindler | 7 | 553 | 388 | 0 | 0 | 165 | 0 | 0 |
| FunctionalInequalities/SobolevSharpOne | 9 | 1,469 | 1,469 | 0 | 0 | 0 | 0 | 0 |
| Geometry | 29 | 3,429 | 1,818 | 569 | 1,042 | 0 | 0 | 0 |
| Geometry/EuclideanBall | 8 | 964 | 0 | 0 | 916 | 48 | 0 | 0 |
| Measure | 182 | 18,741 | 7,054 | 1,912 | 4,431 | 3,845 | 1,499 | 0 |
| Monotonicity | 10 | 572 | 98 | 0 | 474 | 0 | 0 | 0 |
| Monotonicity/ACF | 41 | 4,894 | 4,894 | 0 | 0 | 0 | 0 | 0 |
| Monotonicity/Almgren | 3 | 293 | 293 | 0 | 0 | 0 | 0 | 0 |
| Monotonicity/Core | 27 | 3,828 | 1,752 | 2,076 | 0 | 0 | 0 | 0 |
| Monotonicity/FriedlandHayman | 79 | 10,449 | 9,897 | 552 | 0 | 0 | 0 | 0 |
| Monotonicity/GrowthFromFrequency | 1 | 118 | 118 | 0 | 0 | 0 | 0 | 0 |
| Monotonicity/MonoSqBalls | 4 | 353 | 353 | 0 | 0 | 0 | 0 | 0 |
| Monotonicity/Poon | 28 | 3,533 | 2,982 | 314 | 0 | 0 | 237 | 0 |
| PDE | 92 | 12,923 | 2,131 | 8,198 | 46 | 2,548 | 0 | 0 |
| PDE/Ch4 | 10 | 1,651 | 0 | 1,184 | 0 | 467 | 0 | 0 |
| PDE/DGNM | 13 | 3,193 | 0 | 2,377 | 0 | 816 | 0 | 0 |
| Regularity | 26 | 4,488 | 119 | 3,095 | 1,274 | 0 | 0 | 0 |
| Sobolev/(root) | 10 | 1,497 | 685 | 0 | 552 | 0 | 0 | 260 |
| Sobolev/Ch4 | 16 | 2,321 | 0 | 701 | 774 | 224 | 0 | 622 |
| Sobolev/Cutoff | 10 | 2,600 | 1,040 | 0 | 1,560 | 0 | 0 | 0 |
| Sobolev/H1 | 64 | 9,511 | 2,461 | 2,148 | 3,687 | 1,215 | 0 | 0 |
| Sobolev/Inequalities | 48 | 7,811 | 2,434 | 656 | 733 | 3,988 | 0 | 0 |
| Sobolev/OneDimensional | 14 | 2,318 | 0 | 0 | 558 | 0 | 1,760 | 0 |
| Sobolev/Trace | 126 | 16,095 | 15,334 | 284 | 146 | 69 | 0 | 262 |
| Sobolev/W1p | 37 | 12,309 | 0 | 338 | 1,977 | 889 | 0 | 9,105 |
| Sobolev/WeakDerivative | 6 | 1,036 | 0 | 169 | 0 | 0 | 0 | 867 |

## 4. By wave

The wave is the plan's, assigned by what a file serves (also for `carrier`, `mathlib` and `library-*` rows, so the table shows where the savings fall). Wave 14 has no source file here: `DeGiorgi` is a separate repository, and TauCeti already has the headline results (section 0).

| wave | content | files | lines | adapt | partial | carrier | mathlib | lib-main | lib-branch |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | Geometric inequalities | 29 | 3,877 | 3,484 | 0 | 228 | 165 | 0 | 0 |
| 2 | Harmonic-analysis tools | 151 | 14,568 | 3,198 | 1,346 | 3,004 | 5,521 | 1,499 | 0 |
| 3 | Sobolev calculus on open sets | 103 | 22,635 | 0 | 1,208 | 6,485 | 2,328 | 1,760 | 10,854 |
| 4 | Sobolev inequalities | 141 | 17,333 | 4,510 | 3,097 | 3,737 | 5,989 | 0 | 0 |
| 5 | Hölder and Campanato | 33 | 5,265 | 119 | 3,792 | 1,274 | 80 | 0 | 0 |
| 6 | Traces on C¹ domains | 108 | 11,022 | 10,261 | 284 | 146 | 69 | 0 | 262 |
| 7 | Gehring's lemma | 52 | 5,747 | 4,225 | 1,403 | 60 | 59 | 0 | 0 |
| 8 | Newtonian potential | 61 | 7,344 | 672 | 6,233 | 439 | 0 | 0 | 0 |
| 9 | Harmonic functions | 77 | 11,048 | 2,844 | 2,513 | 888 | 4,803 | 0 | 0 |
| 10 | Weak solutions and energy methods | 137 | 26,979 | 12,936 | 8,972 | 3,788 | 1,283 | 0 | 0 |
| 11 | Schauder and W^{1,p} estimates | 101 | 10,936 | 5,107 | 5,418 | 411 | 0 | 0 | 0 |
| 12 | Monotonicity formulas | 193 | 24,040 | 20,387 | 2,942 | 474 | 0 | 237 | 0 |
| 13 | Euler ingredients | 63 | 6,995 | 4,991 | 2,004 | 0 | 0 | 0 | 0 |
| 14 | De Giorgi–Nash–Moser | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

## 5. Headline theorems: closure size and share to adapt

A closure counts every file reachable by imports, so foundations (Ambient, Geometry, Measure) appear in many closures; the closures of the monotonicity headlines share about 160 files. `adapt %` is the share of closure lines.

| headline | closure files | closure lines | adapt files | adapt lines | adapt % | partial lines |
|---|---:|---:|---:|---:|---:|---:|
| AltCaffarelliFriedmanProof | 220 | 39,364 | 121 | 15,283 | 38% | 4,506 |
| exists_calderonZygmund_boundedGradient_highExponent | 250 | 37,432 | 47 | 4,591 | 12% | 7,450 |
| EntireHarmonicPolynomialProof | 191 | 34,624 | 41 | 4,752 | 13% | 4,879 |
| MonoSqBallsProof | 170 | 32,493 | 36 | 4,356 | 13% | 4,125 |
| AlmgrenMonotonicityProof | 168 | 32,262 | 34 | 4,178 | 12% | 4,125 |
| GrowthFromFrequencyProof | 166 | 32,123 | 32 | 4,003 | 12% | 4,125 |
| ThreeSpheresProof | 166 | 32,106 | 32 | 4,003 | 12% | 4,125 |
| exists_holder_elliptic_scale_constant | 163 | 31,067 | 4 | 411 | 1% | 7,263 |
| HarmonicPointwiseProof | 136 | 27,989 | 16 | 2,035 | 7% | 2,287 |
| TraceCharacterizationProof | 153 | 20,416 | 98 | 10,184 | 49% | 462 |
| ConvexSobolevPoincareProof | 95 | 20,008 | 14 | 1,933 | 9% | 1,438 |
| NewtonMatWeakTypeProof | 131 | 19,709 | 10 | 944 | 4% | 7,321 |
| NewtonWeakTypeProof | 124 | 18,866 | 7 | 618 | 3% | 6,838 |
| PoincareAdjustMeanProof | 100 | 18,672 | 3 | 328 | 1% | 3,057 |
| TrudingerProof | 87 | 17,315 | 3 | 328 | 1% | 2,059 |
| NashProof | 72 | 16,278 | 6 | 653 | 4% | 139 |
| TraceInequalityProof | 102 | 14,739 | 50 | 4,852 | 32% | 462 |
| FriedlandHaymanOfDisjointProof | 105 | 14,646 | 78 | 10,102 | 68% | 875 |
| FriedlandHaymanProof | 105 | 14,645 | 78 | 10,102 | 68% | 875 |
| TraceRightInverseProof | 101 | 12,551 | 68 | 7,190 | 57% | 178 |
| JohnNirenbergProof | 78 | 11,025 | 8 | 673 | 6% | 708 |
| exists_ballDirichletInteriorGradient_solution | 55 | 9,909 | 0 | 0 | 0% | 2,283 |
| SobolevSharpOneProof | 55 | 9,066 | 14 | 1,907 | 21% | 0 |
| SobolevWholeSpaceProof | 48 | 8,764 | 0 | 0 | 0% | 0 |
| GehringProof | 52 | 7,263 | 30 | 4,001 | 55% | 354 |
| IsoperimetricProof | 38 | 5,545 | 15 | 2,375 | 42% | 178 |
| NewtonMatRepresentationProof | 38 | 5,040 | 1 | 86 | 1% | 2,090 |
| PoonMonotonicityProof | 39 | 4,932 | 24 | 3,080 | 62% | 314 |
| NewtonRepresentationProof | 34 | 4,604 | 0 | 0 | 0% | 1,707 |
| OscillationHolderProof | 21 | 4,210 | 0 | 0 | 0% | 1,255 |
| NewtonMatPotentialSmoothProof | 34 | 4,095 | 2 | 260 | 6% | 1,456 |
| BombieriProof | 30 | 4,088 | 10 | 963 | 23% | 0 |
| GaussianPoincareProof | 27 | 3,943 | 8 | 907 | 23% | 0 |
| NewtonMatPotentialLinearProof | 32 | 3,923 | 1 | 123 | 3% | 1,456 |
| CampanatoProof | 26 | 3,798 | 0 | 0 | 0% | 697 |
| NewtonPotentialSmoothProof | 27 | 3,309 | 0 | 0 | 0% | 966 |
| NewtonKernelHolderProof | 14 | 1,692 | 0 | 0 | 0% | 501 |
| NewtonKernelDerivProof | 12 | 1,418 | 0 | 0 | 0% | 238 |
| BrunnMinkowskiProof | 9 | 667 | 5 | 438 | 65% | 0 |
| PrekopaLeindlerProof | 9 | 639 | 5 | 388 | 60% | 0 |

Union of all closures: 886 files, 117,400 lines. In no closure: 363 files, 50,389 lines (chiefly Measure 9,479 lines, all of Euler 6,995, Sobolev/Trace 5,176, Analysis 4,380, Sobolev/H1 3,184, and the energy toolbox `PDE/Ch4` and `PDE/DGNM` 4,297); of those, 23,294 lines are `adapt`.

## 6. The 30 largest `adapt` files

| # | file | lines | wave | headlines | note |
|---:|---|---:|---:|---:|---|
| 1 | `Sobolev/Trace/SquareLowerCollar.lean` | 709 | 10 | 0 | flagged: candidate for not wanted |
| 2 | `Sobolev/Trace/NormalSlices.lean` | 593 | 10 | 0 | flagged: candidate for not wanted |
| 3 | `Measure/GoodSquareRadiusFubini.lean` | 592 | 10 | 0 | flagged: candidate for not wanted |
| 4 | `Sobolev/Cutoff/AxisBox.lean` | 557 | 10 | 0 | flagged: candidate for not wanted |
| 5 | `Sobolev/Trace/SquareCollar.lean` | 532 | 10 | 0 | flagged: candidate for not wanted |
| 6 | `Sobolev/H1/SquareZeroBoundary.lean` | 471 | 10 | 0 | flagged: candidate for not wanted |
| 7 | `Geometry/SquareShell.lean` | 446 | 10 | 0 | flagged: candidate for not wanted |
| 8 | `Sobolev/H1/SquareLowerZeroBoundary.lean` | 442 | 10 | 0 | flagged: candidate for not wanted |
| 9 | `Sobolev/Trace/SquareCollarUnion.lean` | 419 | 10 | 0 | flagged: candidate for not wanted |
| 10 | `Measure/SquareLoopFubini.lean` | 412 | 10 | 0 | flagged: candidate for not wanted |
| 11 | `FunctionalInequalities/Isoperimetric/Chart.lean` | 404 | 1 | 1 |  |
| 12 | `Sobolev/Trace/Sides.lean` | 403 | 10 | 0 | flagged: candidate for not wanted |
| 13 | `PDE/HarmonicPointwiseAssembly.lean` | 367 | 9 | 6 |  |
| 14 | `Geometry/SquareLoop.lean` | 341 | 10 | 0 | flagged: candidate for not wanted |
| 15 | `Sobolev/Trace/SquareBoundaryOscillation.lean` | 340 | 10 | 0 | flagged: candidate for not wanted |
| 16 | `Sobolev/H1/AxisBoxCutoffError.lean` | 330 | 10 | 0 | flagged: candidate for not wanted |
| 17 | `FunctionalInequalities/Isoperimetric/Slab.lean` | 302 | 1 | 1 |  |
| 18 | `Monotonicity/FriedlandHayman/Gauss/Series.lean` | 296 | 12 | 3 |  |
| 19 | `Analysis/Gehring/Whitney.lean` | 283 | 7 | 1 |  |
| 20 | `Sobolev/H1/GoodSquareRadius.lean` | 282 | 10 | 0 | flagged: candidate for not wanted |
| 21 | `Sobolev/Trace/NormalSliceCore.lean` | 281 | 10 | 0 | flagged: candidate for not wanted |
| 22 | `Sobolev/Inequalities/ConvexSobolevPoincareNormalizedStep3.lean` | 280 | 4 | 1 |  |
| 23 | `FunctionalInequalities/Isoperimetric/Grid.lean` | 275 | 1 | 1 |  |
| 24 | `Sobolev/Trace/SquareAssembly.lean` | 261 | 10 | 0 | flagged: candidate for not wanted |
| 25 | `Monotonicity/FriedlandHayman/Symm/Rearrange.lean` | 254 | 12 | 3 |  |
| 26 | `Euler/WeakProduct.lean` | 251 | 13 | 0 |  |
| 27 | `Monotonicity/FriedlandHayman/Local/Moment.lean` | 248 | 12 | 3 |  |
| 28 | `Euler/TimeProduct.lean` | 246 | 13 | 0 |  |
| 29 | `Monotonicity/ACF/WeightedLimit.lean` | 242 | 12 | 1 |  |
| 30 | `Monotonicity/Poon/DerivBounds.lean` | 242 | 12 | 1 |  |

## 7. Most valuable counterparts (lines eliminated)

Full eliminations only (`mathlib`, `library-*`, `carrier`); `partial` rows are not counted here.

| # | counterpart | files | source lines | where |
|---:|---|---:|---:|---|
| 1 | Restating on `EuclideanSpace`/`E →L[ℝ] E` instead of `Vec`/`Mat` (Ambient, Geometry, Measure, Regularity, Analysis) | 96 | 10,068 |  |
| 2 | Predicates instead of bundled `W1pFunction`/`H1Function`/graph/cutoff structures | 64 | 9,108 |  |
| 3 | Branch convex density and local mollification replace W1p/ConvexApprox | 11 | 6,068 | library-branch Sobolev/ConvexDensity.lean, OpenWeakMollify.lean |
| 4 | TauCeti harmonic functions: Weyl lemma, mean-value and sub-mean-value property in every dimension | 26 | 4,906 | Analysis/InnerProductSpace/Harmonic/{Weyl,MeanValue/Basic}.lean |
| 5 | Branch open-set weak calculus: chain rule, positive part, closure, diffeomorphism pullback, products | 22 | 4,786 | library-branch Sobolev/OpenWeak*.lean, DiffeoPullback*.lean |
| 6 | TauCeti Poincaré with subset mean on convex sets, Riesz potential, critical Sobolev on W^{1,p}_0 | 17 | 3,731 | Analysis/Sobolev/{Poincare,Embedding}*.lean |
| 7 | Mathlib: linear change of variables, ball/box volumes, Jensen, Vitali covering, Gagliardo–Nirenberg–Sobolev, Lp convergence | 31 | 2,993 | Measure/Lebesgue/EqHaar.lean, Covering/Vitali.lean, Analysis/FunctionalSpaces/SobolevInequality.lean |
| 8 | TauCeti general Riesz–Thorin interpolation (the source rebuilds it by finite-atom compression) | 26 | 2,849 | MeasureTheory/Integral/RieszThorin.lean |
| 9 | TauCeti W^{1,p}_0: zero boundary, compact support, zero extension | 9 | 2,328 | Analysis/Sobolev/W1p/{Zero,CompactSupport,Extension}.lean |
| 10 | TauCeti John–Nirenberg inequality on balls | 16 | 2,001 | MeasureTheory/Integral/JohnNirenberg.lean |
| 11 | library-main interval Sobolev theory | 10 | 1,760 | Sobolev/Interval*.lean |
| 12 | `*Proof.lean` wrappers | 37 | 1,758 |  |
| 13 | library-main Lp duality, mollification, Young | 13 | 1,499 | Lp/{Duality*,Mollification,Young}.lean |
| 14 | TauCeti Caccioppoli, logarithmic and power energy estimates | 6 | 1,283 | Analysis/PDE/Caccioppoli/*.lean |
| 15 | Branch other | 2 | 262 |  |
| 16 | library-main parabolic weak maximum principle | 2 | 237 | PDEBase/Parabolic/WeakMaximumPrinciple.lean |
| 17 | TauCeti other (dyadic differentiation, Campanato, 1D Brunn–Minkowski, parabolic maximum principle) | 2 | 206 |  |

The five largest eliminations by source lines: (1) Restating on `EuclideanSpace`/`E →L[ℝ] E` instead of `Vec`/`Mat`, about 10,068 lines; (2) Predicates instead of bundled `W1pFunction`/`H1Function`/graph/cutoff structures, about 9,108 lines; (3) Branch convex density and local mollification replace W1p/ConvexApprox, about 6,068 lines; (4) TauCeti harmonic functions: Weyl lemma, mean-value and sub-mean-value property in every dimension, about 4,906 lines; (5) Branch open-set weak calculus: chain rule, positive part, closure, diffeomorphism pullback, products, about 4,786 lines. Mathlib itself accounts for 2,993 lines. `partial` rows add 39,212 lines of which part disappears; the biggest groups are the Newtonian weak-type and energy files (TauCeti has the Calderón–Zygmund theorem and the `L^p` Hessian bound but only for `n ≥ 3` and on `ι → ℝ`), the convex-domain twins in `PDE/DGNM`, the Campanato/Hölder-representative files (TauCeti's theorem is global and ball-based), the uncentered maximal-function variants (the library and TauCeti have the centered operator), and the perturbative and Schauder files.

## 8. Doubts

1. **TauCeti was not in the brief and I could only skim it.** Its claims rest on docstrings and the main statement of about 40 files (listed in the `where` column), not on a comparison of hypotheses. Known restrictions: Newtonian kernel and Calderón–Zygmund `L^p` only for `n ≥ 3` (planar kernel separate); `W1p` is a bundled structure `W1p mu Omega p`, so F3 (the Sobolev canon) must now decide between TauCeti's `W1p`, the branch's predicates `HasWeakDerivOn`/`MemW1pOn`, and a bridge; zero-boundary Poincaré is stated for domains between two hyperplanes. Since `AGENTS.md` says TauCeti is reached only through `Interface/`, each `mathlib`-from-TauCeti row implies an interface definition and an upstream note.
2. **De Giorgi–Nash–Moser may already be in TauCeti** (`Analysis/PDE/Regularity/{LocalBoundedness,Oscillation,HolderContinuity,Harnack,ReverseHolder,LevelSetDecay}`). I did not open them beyond docstrings. If they match, wave 14 shrinks to checking statements and the source's DGNM toolbox (`PDE/DGNM`, `PDE/Ch4`, 4,844 lines) is largely redundant.
3. **Classification is cluster-level for 772 files.** Rules were written per folder and per file-name family and applied by script; `checked` rows were opened, `name-only` rows were not. Outside the blocks listed in section 1, only the top-level files of `Analysis` and the 75 largest unopened files were opened. A wrong rule would mis-label a whole cluster; the `where` column states the rule's reasoning so it can be audited.
4. **`partial` is large (39,212 lines) and its credit is a guess.** I count half of it as needing adaptation in the middle estimate. The biggest `partial` groups (Riesz–Thorin chain, uncentered maximal function, TauCeti-matched PDE files) need one packet each to learn the true figure.
5. **Branch eliminations are conditional.** The 11,116 `library-branch` lines depend on landing the branch `feat/gr-paper`. Some branch results are narrower than the source's: `sobolev_inequality_convex` and the Rellich files need a `C²` collar; `eLpNorm_le_of_memW1pOn_univ` needs compact support; the chain rule assumes a `C¹` function with bounded derivative (as does the source). I checked that the declaration exists and says the same thing, not every hypothesis.
6. **Headline closures over-approximate.** An `import` of a whole module counts as use. `Ambient/Basic` lies in 40 closures; the 363 files outside all closures (50,389 lines) may still be wanted for results the source does not state as headlines (the plan keeps the Euler and De Giorgi toolbox). The 15,276 lines in 80 files flagged 'candidate for not wanted' (planar square traces, square shells and radial sharpness examples; all in no closure) need an owner decision before any packet is cut.
7. **`adapt` counts source lines, not result lines.** Many `adapt` files carry coordinate bookkeeping (`H1Function` arguments, `Vec`/`Mat` coercions, `volumeOn`) that disappears on restating; I could not deduct it file by file. Generalisation (dimension restrictions, exponents, domains) was not assessed.
8. **Mathlib and TauCeti searches were by grep on names and docstrings.** I found no Whitney decomposition, Gehring's lemma, sparse domination or uncentered maximal function, Prékopa–Leindler or higher-dimensional Brunn–Minkowski (TauCeti has only the one-dimensional case), sharp isoperimetric inequality, Nash inequality, Gaussian Poincaré, Bombieri–Giusti lemma, Besov trace theorem, Friedland–Hayman, Almgren frequency, Poon's formula, Osgood/Yudovich lemma, Gamma-function root asymptotics or analyticity from derivative bounds in Mathlib or TauCeti. A declaration under an unexpected name would have been missed, and TauCeti has about 14,700 files that I only searched by keyword.
9. **Library-main claims for the one-dimensional Sobolev block (10 files, 1,760 lines) are by file, not by declaration;** I named only two declarations I found (`exists_test_primitive_Ioo`, `interval_weak_derivative_zero_constant`).
10. **Source versions are on `Vec 1` and bundled `H1` for the 1D block and on the sup-norm carrier throughout;** a few `carrier` rows (for example `Sobolev/Cutoff/*`, 1,560 lines) assume Mathlib's `ContDiffBump` gives cutoffs with the explicit gradient constants the source records. If a proof uses the constants, a small lemma is needed.
