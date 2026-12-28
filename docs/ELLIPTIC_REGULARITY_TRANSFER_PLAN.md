# Plan: bringing EllipticRegularityLean into Lean4MFG

Drafted 18 November 2026. Status: proposal, awaiting the owner's decisions in section 8.

The aim is to have every result of Scott Armstrong's `EllipticRegularityLean` in this library, and afterwards the headline theorems of `DeGiorgi`. This is an adaptation and not a copy: each result is restated on this library's definitions, matched to a result in a book where one exists, proved with Mathlib and the library where that shortens the proof, and generalized where the proof allows. Section 14 of `plan.md` permits this with attribution.

## 0. Revision after the dictionary and the overlap map (18 November 2026)

Foundations F1 and F4 are done: `docs/ELLIPTIC_REGULARITY_DICTIONARY.md`, `docs/ELLIPTIC_REGULARITY_TRANSFER.csv` (one row per source file) and `docs/ELLIPTIC_REGULARITY_OVERLAP.md`. They were made by agents; 477 of the 1,249 rows were checked by opening both sides, and the rest are classified by name. They change the plan in three ways.

**1. TauCeti already has a large part of this.** The pinned TauCeti (`.lake/packages/TauCeti`, 14,728 files) has, under `Analysis/PDE/` and `Analysis/Sobolev/`: Weyl's lemma and mean-value properties; `W1p` and `W1p0` with chain rule, truncation, Meyers–Serrin, Morrey and Trudinger; Poincaré–Wirtinger with a subset mean; the Hardy–Littlewood maximal function and a Calderón–Zygmund decomposition; John–Nirenberg and Campanato; Caccioppoli, logarithmic and power energies; the Newtonian potential (`n ≥ 3`); gradient Hölder estimates; Harnack's inequality for harmonic functions; and a De Giorgi–Nash–Moser block (local boundedness, oscillation, Hölder continuity, Harnack). I confirmed the folders and the Harnack theorems exist; the statement-by-statement comparison is not done. By section 14 of `plan.md`, TauCeti is reached through the interface layer and never ported. So for these results the work is an **interface restatement** on our definitions, not an adaptation of Armstrong's proof, and wave 14 (`DeGiorgi`) may reduce to that entirely.

**2. Counted size.** Of 167,789 source lines: 43 per cent needs adapting (72,700 lines), 23 per cent is partly covered (39,200), 12.5 per cent is plumbing that disappears with our definitions (20,900), 12 per cent is in Mathlib or TauCeti (20,300), and 8.7 per cent is in this library, mostly on the unlanded branch (14,600). The middle estimate of source lines to adapt is 92,000, or 63,000 counting only files that some headline theorem uses. Without TauCeti the share to adapt would be 66 per cent.

**3. Not found anywhere upstream,** so these are the real transfers: Prékopa–Leindler and Brunn–Minkowski in `n` dimensions, the sharp isoperimetric and `p = 1` Sobolev inequalities, Nash, Gaussian Poincaré, Bombieri–Giusti, Gehring, sparse domination, the uncentred maximal function, the Besov trace theorem and its right inverse, Friedland–Hayman, Almgren, Alt–Caffarelli–Friedman, Poon, and the Osgood and Yudovich lemmas.

**Decided on 18 November 2026:** where TauCeti and Armstrong both have a result, TauCeti's is used, through the interface, unless there is a specific reason (for example a dimension restriction, an incompatible carrier, or a vacuous case), which the packet states.

**New decision this raises** (added to section 8): whether the 80 files of planar trace and sharpness examples that no headline uses (15,300 lines) are wanted. A new foundation **F6** is needed before packets are cut: compare the TauCeti statements with the source's and ours hypothesis by hypothesis (dimension restrictions, bundled `W1p`, sup-distance cubes), since that decides which waves are restatements.

The same finding affects four tasks queued for Antigravity on 18 November (`LAPLACE-MEAN-VALUE`, `LAPLACE-HARNACK-LIOUVILLE`, `LAPLACE-FUNDAMENTAL-SOLUTION`, `LAPLACE-POISSON-KERNELS`): TauCeti has these results, so the tasks should be rewritten as interface work or withdrawn before they start.

## 1. What the source contains

The copy is `~/WorkLocal/lean4mfg/external/EllipticRegularityLean-1e29da0` (1,249 files, about 168,000 lines, no `sorry`, no axioms, no metaprogramming). It has no README, no lakefile and no toolchain file, and every file uses Lean's module system. Its docstrings number results after an unnamed manuscript (Prop. 1.1 to Lemma 4.10).

| Block | Lines | Headline results |
|---|---|---|
| Ambient, Geometry | 7,500 | `Fin d → ℝ` with an explicit Euclidean norm; balls, cubes, convex and `C¹` domains; a Vitali-type covering |
| Measure | 18,700 | Maximal functions (weak and strong bounds), dyadic differentiation, sparse domination, Calderón–Zygmund cubes, mollification |
| Functional inequalities | 4,700 | Prékopa–Leindler, Brunn–Minkowski, the isoperimetric inequality for `C¹` sets, the sharp Sobolev inequality for `p = 1`, Campanato's characterization |
| Sobolev: core | 30,000 | Weak derivatives on open sets, `W^{1,p}`, `H¹`, `H¹₀`, chain rule, truncation, Lipschitz functions, density on convex sets, one-dimensional theory, cutoffs |
| Sobolev: inequalities | 14,000 | Gagliardo–Nirenberg–Sobolev, Sobolev–Poincaré on convex sets, Poincaré with the mean over a subset, Nash, Gaussian Poincaré, Bombieri–Giusti, John–Nirenberg, Trudinger |
| Sobolev: traces | 16,100 | Trace theorem on bounded `C¹` domains into the Besov space `B^{1−1/p}_{p,p}(∂Ω)`, a bounded linear right inverse, and the characterization |
| Gehring | 4,600 | Gehring's lemma, global and local |
| Newtonian potential | 7,300 | Kernel estimates, smoothness, the representation `Δw = div F ⇒ w = N[F]`, weak type (1,1) of the gradient, constant-matrix versions |
| Regularity | 4,500 | Oscillation decay gives a Hölder representative; Campanato estimates for fields; freezing of coefficients |
| PDE | 17,800 | Weak divergence-form solutions; analyticity and derivative estimates of weakly harmonic functions; Weyl's lemma; the Dirichlet problem on a ball; Schauder-type gradient bounds for Hölder coefficients; an interior `W^{1,p}` estimate; the De Giorgi–Nash–Moser energy toolbox (Caccioppoli, logarithmic and power energies) |
| Monotonicity | 24,000 | Almgren's frequency, three spheres, entire harmonic functions of bounded frequency are polynomials, Friedland–Hayman, Alt–Caffarelli–Friedman (`d ≥ 3`), Poon's parabolic frequency |
| Euler | 7,000 | Ingredients for Yudovich's uniqueness on the torus (Osgood lemmas, periodic mollification, limits). The uniqueness theorem itself is not assembled |

`DeGiorgi` (56,000 lines) is the only source of the local boundedness, weak Harnack, Harnack and Hölder theorems. `EllipticRegularityLean` has only the energy toolbox for them, on different definitions.

## 2. Why it can't be imported or copied

- **Different carrier.** The source works on `Fin d → ℝ`, which carries the sup norm, and keeps a second Euclidean copy for surface measures. This library uses `EuclideanSpace ℝ (Fin d)`. Every statement changes.
- **Different Sobolev encoding.** The source bundles a function with its gradient (`W1pFunction`, `H1Function`). The library uses predicates (`HasWeakDerivOn`, `MemW1pOn` on the Gomes–Ricciardi branch, and the torus, cylinder and interval spaces on `main`).
- **Much is already here or in Mathlib.** The source is self-contained, so it re-proves things Mathlib has (Lebesgue differentiation, covering theorems, the Gagliardo–Nirenberg–Sobolev inequality for smooth functions, `L^p` duality) and things this library has (maximal function, Marcinkiewicz, mollification, Morrey, Sobolev and trace on convex sets, signed distance and Gauss–Green).
- **No layering.** Its folders import each other in both directions, so a block can only be moved by following the dependency closure of a headline theorem.

So the unit of work is a headline theorem with its closure, restated here, and not a folder.

## 3. Rules for every transferred result

1. **Statement first.** Each packet starts with a proposal (`docs/proposals/<ID>.md`): the result in words, the book result it corresponds to, the Lean signature on this library's definitions, and what it generalizes. Statements are audited by a system of another model family before the proof is counted.
2. **Book correspondence.** The targets, in order of preference: Evans (Chapters 2, 5, 6), Evans–Gariepy (Chapters 4, 5), Brezis (Chapter 9), then books not yet registered: Gilbarg–Trudinger (Chapters 2, 4, 6, 7, 8, 9), Giaquinta–Martinazzi (Campanato, Gehring), Caffarelli–Salsa (monotonicity formulas), Stein (maximal functions). A result with no book counterpart is labelled as the source's own.
3. **Reuse before rewriting.** For each lemma in the closure: search Mathlib, then `lean/`. What exists is dropped. What remains is adapted. A packet reports how many source lines it replaced and with how many.
4. **Generalize where free.** Typical gains: any dimension where the source has a restriction it doesn't need; finite-dimensional inner product spaces where coordinates aren't used; general `p`; domains as general as the proof allows; constants stated explicitly.
5. **No vacuity.** Statements use derivatives that exist and integrals that converge, as everywhere in this library.
6. **Attribution.** Each adapted file keeps the source's copyright line and adds ours, names the source file and commit, and adds a row to `NOTICE.md`. This is blocked by decision 8.1.
7. **Layering.** Function spaces, inequalities and measure theory go to `AnalysisBase`. Harmonic functions, potentials, weak solutions and regularity go to `PDEBase`.

## 4. Foundations to settle before any packet

- **F1. Dictionary.** A document mapping every core definition of the source to ours: `Vec d` to `EuclideanSpace ℝ (Fin d)`; `HasWeakGradientOn` and `W1pFunction` to `HasWeakDerivOn` and `MemW1pOn`; `H10Function` to a zero-trace class defined by approximation; `HasC1Boundary` beside the library's `IsC2Domain`; `IsWeakDivergenceFormSolutionOn` to a new `PDEBase` definition; `boundarySurfaceMeasure` to Hausdorff measure on the frontier, with its relation to `collarSurfaceMeasure`.
- **F2. Land the open-set Sobolev layer.** `HasWeakDerivOn`, `MemW1pOn` and the convex-set theory are on `feat/gr-paper`. They must be on `main` first, since almost every packet uses them.
- **F3. Sobolev canon.** Decide the one definition of `W^{1,p}(Ω)` and of `W^{1,p}_0(Ω)` for open sets, with a bundled view if proofs want one, and the bridge to the torus and cylinder spaces. This needs the owner's approval as a `Spec` change.
- **F4. Overlap map.** One pass over the source's 1,249 files classifying each as: in Mathlib, in the library, infrastructure made unnecessary by the change of carrier, or to adapt. This fixes the real size of the work. My estimate is that 40 to 55 per cent needs adapting.
- **F5. Pilot.** One light result end to end, to measure cost and test the rules: Prékopa–Leindler and Brunn–Minkowski (9 source modules).

## 5. Waves

Each wave lists the target, the book counterpart, and what is expected to shrink. Waves 1 to 4 are independent of each other after the foundations. Later waves depend on earlier ones as shown.

| Wave | Content | Goes to | Books | Expected simplification |
|---|---|---|---|---|
| 1. Geometric inequalities | Prékopa–Leindler, Brunn–Minkowski, isoperimetric inequality, sharp Sobolev for `p = 1` | `AnalysisBase/GeometricMeasure` | Evans–Gariepy 5.6; Gardner's survey | Any finite-dimensional space; surface measure from Mathlib; links to the isodiametric task |
| 2. Harmonic-analysis tools | Uncentred and dyadic maximal functions, Calderón–Zygmund decomposition, sparse domination | `AnalysisBase/Lp` | Stein I; Evans–Gariepy 1.7 | Differentiation and covering from Mathlib; interpolation from the library's Marcinkiewicz; state for doubling measures if the proof allows |
| 3. Sobolev calculus on open sets | Chain rule, truncation, Lipschitz functions, products, change of variables, zero extension, `W^{1,p}_0`, one-dimensional representatives, cutoffs | `AnalysisBase/Sobolev` | Evans 5.2–5.5; Evans–Gariepy 4.2; Brezis 9.1 | Merged with the library's open-set layer; the bundled structures disappear; all `p`, not only 2 |
| 4. Sobolev inequalities | Gagliardo–Nirenberg–Sobolev, Sobolev–Poincaré on convex sets, Poincaré with subset mean, Nash, Gaussian Poincaré, Bombieri–Giusti, John–Nirenberg, Trudinger | `AnalysisBase/Sobolev` | Evans 5.6, 5.8; Gilbarg–Trudinger 7.7–7.9 | The first is Mathlib's plus density; the convex case is already on the branch; drop `d ≥ 2` where not needed |
| 5. Hölder and Campanato | Campanato's characterization, oscillation decay to Hölder, field versions | `AnalysisBase/Holder` | Giaquinta–Martinazzi 5; Gilbarg–Trudinger 7.9 | One statement for scalars and vectors; reuse of the library's Morrey estimate |
| 6. Traces on `C¹` domains | Besov space on the boundary, trace theorem, right inverse, characterization | `AnalysisBase/Sobolev` | Evans 5.5; Evans–Gariepy 4.3; Leoni 18 | Built on wave 3 and the library's collar and Gauss–Green; replaces the convex-only trace; **unblocks the Gomes–Ricciardi smooth-domain theorem** |
| 7. Gehring's lemma | Global and local | `AnalysisBase/Lp` | Giaquinta–Martinazzi 6.4 | Uses wave 2 |
| 8. Newtonian potential | Fundamental solution, potential of a divergence, representation, weak type (1,1), constant-matrix versions | `PDEBase/Elliptic` | Evans 2.2 Theorem 1; Gilbarg–Trudinger 4, 9.4 | Shares the definition with the queued fundamental-solution task; the matrix case by a linear change of variables |
| 9. Harmonic functions | Weyl's lemma, mean-value property, analyticity and derivative estimates, harmonic replacement | `PDEBase/Elliptic` | Evans 2.2 Theorems 2, 6, 7, 10 | On Mathlib's harmonic functions; overlaps four queued Antigravity tasks, which become its base |
| 10. Weak solutions and energy methods | Divergence-form weak solutions, sub- and supersolutions, the Dirichlet problem on a ball, Caccioppoli, logarithmic and power energies | `PDEBase/Elliptic` | Evans 6.1–6.2; Gilbarg–Trudinger 8.1–8.5 | One definition shared with the library's weak maximum principle; open sets from the start, so the source's two versions (convex, open) become one |
| 11. Schauder and `W^{1,p}` estimates | Gradient Hölder bounds for Hölder coefficients; interior `W^{1,p}` bound for nearly constant coefficients | `PDEBase/Elliptic` | Gilbarg–Trudinger 6, 9; Giaquinta–Martinazzi 5, 7 | Uses waves 5, 7, 8, 10 |
| 12. Monotonicity formulas | Poon; Almgren, three spheres, polynomial growth; Friedland–Hayman; Alt–Caffarelli–Friedman | `PDEBase/Elliptic`, `PDEBase/Parabolic` | Caffarelli–Salsa 12; Han–Lin | Poon is nearly self-contained and goes first; try to remove `d ≥ 3` from Alt–Caffarelli–Friedman |
| 13. Euler ingredients | Osgood and Yudovich lemmas; periodic tools | Osgood to `AnalysisBase/TimeSpaces`; the rest see 8.4 | Majda–Bertozzi 8 | The periodic tools are replaced by the library's torus spaces |
| 14. De Giorgi–Nash–Moser (from `DeGiorgi`) | Local boundedness, weak Harnack, Harnack, Hölder continuity | `PDEBase/Elliptic` | Gilbarg–Trudinger 8.6–8.9; Evans–Gariepy for tools | Rebuilt on wave 10's toolbox instead of its own Sobolev layer; aim for `d ≥ 2`; scale-invariant statements on any ball |

## 6. How the work is run

- **Packets.** Each wave is cut into packets of one headline theorem or one coherent group of lemmas, about 300 to 1,500 lines of result. I estimate 90 to 120 packets in all.
- **Who.** Statement proposals and the dictionary: Claude, with the owner approving definitions. Proofs: Sonnet agents (two at a time, one build at a time) and Antigravity packets for the self-contained ones. Audits: a system of another family than the statement's author.
- **Order.** Foundations F1 to F5; then waves 1 to 4 in parallel streams; wave 6 as soon as wave 3 is done, because the Gomes–Ricciardi work waits on it; then 5, 7, 8, 9, 10; then 11, 12, 14; wave 13 last.
- **Record.** A table `docs/ELLIPTIC_REGULARITY_TRANSFER.csv` with one row per source headline and per source file: target, book label, status, source lines, our lines. The source is finished when every row is done, dropped as already present, or marked not wanted with a reason.
- **Landing.** Each packet lands through `mfg.py land` like any other work. Nothing is landed in bulk.

## 7. Risks

- **The landing backlog.** About 70 finished results are being landed now, at 16 minutes each. New waves should not start until that is done and `feat/gr-paper`'s library layer is on `main`, or the same definitions will be written twice.
- **Size.** Even at half the source's size this is 70,000 to 90,000 lines, comparable to everything on `main` today.
- **Traces and Alt–Caffarelli–Friedman** have the largest closures (153 and 220 modules) and are the likeliest to resist simplification.
- **Hidden restrictions.** Some source statements are normalized (unit ball, ellipticity lower bound 1, smooth compactly supported data). Stating the general form is part of each packet, and some will need a scaling argument the source doesn't have.

## 8. Decisions needed from the owner

1. **Copyright holder.** The source's `LICENSE` is Apache 2.0 with the holder left as the unfilled template, and no file names an author. Attribution needs the names: could you ask Scott Armstrong who the authors are, and for the manuscript the docstrings cite? No adapted file should be committed before this is known.
2. **Books.** May Gilbarg–Trudinger, Giaquinta–Martinazzi, Caffarelli–Salsa and Stein be added to the registry as correspondence targets? I would put the entries in `bibliography/proposed.bib`.
3. **Sobolev canon (F3).** Approve one definition of `W^{1,p}` and `W^{1,p}_0` on open sets as the target of every packet.
4. **Scope of the last blocks.** The monotonicity formulas and the Euler material serve no registered paper. The plan transfers them last. For Euler, the source stops short of the uniqueness theorem: transfer the ingredients only, or also finish Yudovich's theorem?
5. **Start.** Begin with F1, F4 and the pilot F5 now (no Lean builds for F1 and F4), or wait until the landing run finishes?
