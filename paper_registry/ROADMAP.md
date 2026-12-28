# Papers and books: what formalizing them needs

**Date:** 1 November 2026.

This covers your stationary paper, the time-dependent case, the two papers with Edgard Pimentel, and four reference books. The full analyses, with file and line references, are in [analysis/](analysis/). They were read from the sources, and hardly anything was compiled, so sizes and costs are mostly unmeasured. "Not found" means not found by searches of Mathlib v4.35.0.

**Where things are:**
- Sources: `literature/papers/<Slug>/` and `literature/books/`, ignored by Git, with hashes in this folder.
- Records: `paper_registry/<Slug>.toml`, one per paper or book.

## 1. The main findings

1. **The papers need less heavy machinery than expected.** Neither the stationary paper nor the time-dependent first-order papers use Rellich, Aubin–Lions or Lions–Magenes, and the superquadratic chain up to the Lipschitz bound uses no Calderón–Zygmund. That removes much of what the plan assumed was central.
2. **What's actually missing is different:** monotone operators, torus Sobolev spaces, $W^{1,p}$ on a space-time cylinder with slice traces, BV with $Du \in L^1$, heat kernels, a maximum principle, and Schauder's theorem.
3. **The stationary port is smaller than it looks, but still large.** The sibling has 265,032 lines, but its proofs use about 137,800. Deriving Theorem 1 from Theorem 2 would leave about 91,000, of which only about 11,000 are general theory. Whether to port or reprove the rest is an open question that a small pilot should settle.
4. **Evidence from the duality port suggests reproving may often win.** Codex replaced 4,957 lines of source, including reference files and duplicates, with 695 lines, by leaning on current Mathlib. One case doesn't settle it, but it's a striking result.
5. **The superquadratic paper is the cheapest route to a real MFG theorem,** contrary to what one might expect.

## 2. The papers

| Paper | Headline results | Needs | Hardest part | Assessment |
|---|---|---|---|---|
| **Ferreira–Gomes–Üçer**, stationary | Three existence theorems: power growth, congestion, weak solutions | Monotone operators, torus Sobolev, $L^p$ reflexivity, infimal convolution. No compact embeddings | The volume of proof code, and coordinates against `EuclideanSpace` | Already proved in the sibling. Port or reprove in stages |
| **Gomes–Üçer**, first-order time-dependent | `weak.exists`, `weak.is.strong`, `maximal-u-exists`, `strong.exists` | The stationary tools, plus $W^{1,\gamma}$ on a cylinder with slice traces, and BV with $Du \in L^1$ | The BV layer, and `lem:hjb-limsup` | **Best first time-dependent target.** First-order regularized existence comes before any BV |
| **Ferreira–Gomes–Tada**, time-dependent weak | `TOP`, `MT` | $H^{2k}$ on a cylinder, Morrey, Rellich, Gagliardo–Nirenberg, Schaefer | High-order Sobolev on a domain with boundary in time | Lower priority: more cost for a weaker conclusion |
| **Gomes–Pimentel–Sánchez-Morgado**, superquadratic | `teo:sec12` Lipschitz bound, `teo:intro2` | Sobolev $2^*$, heat kernel $L^q$ bounds, adjoint method, linear Fokker–Planck solver | Regularized existence, and bookkeeping of high derivatives | **Best first new MFG target.** The exponent lemma is explicit and elementary |
| **Gomes–Pimentel–Sánchez-Morgado**, subquadratic | `teo:intro1`, `teo1sec13` | The same, plus mixed-norm $L^rL^p$ maximal regularity | Calderón–Zygmund in mixed norm, and the Mathematica lemma | Most expensive. State it conditionally at first |
| **Evans**, nonlinear adjoint method (2010) | Weighted second-derivative estimate (Theorem 2.1), then vanishing-viscosity estimates; full inventory pending | Linear parabolic adjoints, positivity/mass, weighted integration identities | Adapting whole-space $H(p)$ results to periodic, spatially dependent and forced equations | **Supporting source for the GPS branch.** Candidate registered as `Evans2010Adjoint`, using the existing key `E3` |

**Added 3 November 2026:** Evans's *Adjoint and Compensated Compactness Methods for
Hamilton–Jacobi PDE* is a source for the shared adjoint toolkit. Its publisher page and the
opening/Section 2 of the published PDF were inspected online. A local publisher PDF is now
pinned by SHA-256 in the registry, with reading note `Evans-Nonlinear-Adjoint-2010`; full
reading and theorem inventory remain pending. The GPS superquadratic source cites it as `E3`.
Prioritize the reusable adjoint identity and weighted estimates in `PDEBase/Parabolic`,
`PDEBase/FokkerPlanck` or `PDEBase/HamiltonJacobi`, according to their statements. Record
periodic/forced adaptations separately. Full kinetic and compensated-compactness coverage is
a later paper target; this addition does not change the stationary-then-Gomes–Üçer priority.

**A possible shortcut, not yet attempted.** The agent reading the Pimentel papers suggests that the subquadratic Hamiltonians satisfy the superquadratic paper's hypotheses at $\mu = 0$, which would give a Lipschitz bound for $\alpha < 2/(d-2)$ with no Calderón–Zygmund. It also suggests redoing the post-Lipschitz part using Duhamel, Gaussian bounds and a singular Gronwall inequality, avoiding Morrey and Hopf–Cole. **These are its own derivations, unchecked, and they're yours to judge.**

## 3. Shared infrastructure

**State column revised on 10 November 2026** for the rows whose ingredients are now on `main`. "On `main`" means the Lean is in the library. It doesn't mean each result has a note, a current audit or a place in the book: `docs/ledger.csv` records that, and results in modules without notes aren't in it at all. Rows not revised keep their state of early November. **Revised again on 16 December 2026** for fixed points, the heat kernel and Lasry–Lions uniqueness.

| Prerequisite | Book chapter | Needed by | State |
|---|---|---|---|
| $L^p$ inequalities, duality, reflexivity | IA `Lp` | All | On `main` in `lean/AnalysisBase/Lp/` and `FunctionalAnalysis/`: Hölder, Minkowski, Young, Clarkson, duality for finite and $\sigma$-finite measures, reflexivity, Milman–Pettis |
| Weak sequential compactness | IA `Lp` | FGU, GU | On `main`: `FunctionalAnalysis/Reflexive`, `ReflexiveGeneral` (sequential Eberlein–Šmulian), `WeakConvergence`, and `Lp/DunfordPettis` for $L^1$ |
| Kolmogorov–Riesz, $p = 1$ | IA `Lp` | GU | On `main` for $1 \le p < \infty$ on $\mathbb{R}^d$: `Lp/KolmogorovRiesz` |
| Torus: measure, periodic functions, integration by parts | IA `Domains` | All | Trial done, and the hybrid model adopted on 3 November 2026 (section 14 of `plan.md`). On `main`: `Spec/Domains/Torus`, `Domains/TorusModel`, `TorusWeakDerivative`, `TorusSmoothing`, `PeriodicConvolution` |
| Space-time cylinder $(0,T) \times \mathbb{T}^d$ | IA `Domains` | GU, FGT, GPS | Decided with the torus model: restricted Lebesgue measure in time times the torus. Definitions in `Spec/Sobolev/Cylinder` |
| Monotone operators, abstract variational inequality | IA `Monotone` | FGU, GU, possibly FGT | On `main` in `lean/AnalysisBase/Monotone/`: Minty, weak and strong existence, Stampacchia, Browder–Minty |
| $W^{1,p}(\mathbb{T}^d)$, weak derivatives, density, Poincaré–Wirtinger | IA `Sobolev` | FGU, GU | On `main` in `lean/AnalysisBase/Sobolev/Torus*.lean`, with definitions in `Spec/Sobolev/Torus`: density, Poincaré, difference quotients, chain rule, products, Fourier characterization of $H^1$ |
| $W^{1,p}$ on a cylinder, slice traces, Green formula | IA `Sobolev` | GU | On `main` in `lean/AnalysisBase/Sobolev/Cylinder*.lean`: density, traces, Green formulas, Poincaré, Rellich. Whether they cover everything GU uses is for its consumer review |
| Sobolev embedding $H^1 \subset L^{2^*}$ on the torus | IA `Sobolev` | GPS | In WeakStrong |
| $H^{2k}$ on a cylinder, Morrey, Gagliardo–Nirenberg, Rellich | IA `Sobolev` | FGT | **Missing** |
| BV with $Du \in L^1$: traces, compactness, chain rule for max | IA `BoundedVariation`, new | GU | Started. Definitions in `Spec/BoundedVariation`, and modules on `main` in `lean/AnalysisBase/BoundedVariation/` (coarea, Sobolev inequalities, weak approximation, compactness on a box). Its 26 theorem notes have no checked proof in the ledger yet. Traces and the chain rule for max aren't established as done |
| Convex analysis: subgradients, infimal convolution | IA `Convex` | FGU | On `main` in `lean/AnalysisBase/Convex/`: conjugates, subgradients, infimal convolution, Fenchel–Rockafellar, minimax, Ekeland |
| Schauder, Schaefer | IA `FixedPoints` | GPS, FGT | On `main` in `lean/AnalysisBase/FixedPoints/`: `Schauder`, `Schaefer` |
| Periodic heat kernel, Duhamel, maximum principle | IB `Parabolic` | GPS | Partly. On `main` in `lean/PDEBase/Parabolic/`: the heat kernel, Duhamel's formula, maximum principles and energy uniqueness, also on the torus. Whether they cover what GPS uses is for its consumer review |
| Linear Fokker–Planck solver with smooth drift | IB `FokkerPlanck` | GPS | **Missing** |
| Mixed-norm maximal regularity | IB `Parabolic` | Subquadratic only | **Missing, and a major project** |
| Hamiltonian consequences of Lasry–Lions monotonicity | II `Systems` | FGU, GU | In StationaryMFG |
| Lasry–Lions uniqueness, classical, time-dependent | II `Uniqueness` | GPS | On `main`: MFG's `Uniqueness` chapter, every note approved on 7 December 2026 |

## 4. Proposed order

1. **Finish the $L^p$ layer** in progress, and **extend the torus trial to the cylinder**. Everything depends on this, and the coordinates-against-Euclidean choice is the most consequential decision ahead.
2. **Monotone operators (IA).** Small and self-contained, and needed by the stationary and time-dependent papers. A good delegated task.
3. **Torus Sobolev (IA),** as delegated tasks.
4. **First real MFG results:** the time-dependent Lasry–Lions uniqueness, then the superquadratic elementary estimates, Fokker–Planck bounds, heat kernel, and adjoint method, ending with its **Lipschitz theorem** for smooth solutions.
5. **Statements of all three stationary theorems,** with a **pilot** comparing port against reproof on `lem:ADFGU` and the coercivity proposition.
6. **Gomes–Üçer, the author's second priority after the stationary paper (2 November 2026).** Up to regularized existence and uniform bounds, which needs no BV. Then a **trial of the slicing route to BV,** before committing to it.
7. **Later:** regularized existence with Schauder, the rest of the stationary paper, BV and `weak.exists`, and the subquadratic paper.

**State on 10 November 2026.** Steps 1 to 3 are on `main`, and so are the statements of step 5 and its pilot (`docs/PORT_PILOT.md`). This order was proposed before the owner's priority of 2 November, stationary paper first and Gomes–Üçer second, which step 6 and section 2 record. Where the numbering here puts the superquadratic items of step 4 first, that priority stands until the owner says otherwise.

## 5. Books

**The rule:** a book is a coverage map, not a place results live. Results stay in their natural part and chapter, by the tests in `book.md`, and each book's inventory in `inventory/` lists its numbered results. There's no `Papers/Brezis2011/` folder, so nothing is duplicated, and "how much of Brezis is formalized" can be computed. A generated page will show coverage by chapter. A book's own abstract statements count as an identified use (section 14 of `plan.md`), so they can be stated as the book states them.

| Book | File, in `literature/books/` | Inventory | State |
|---|---|---|---|
| Brezis, 2011 | `foundations/Brezis2011.pdf` | 250 theorems, propositions, corollaries and lemmas in chapters 1–11, with no numbering gaps. 91 are marked by the book as key results | Text extracted by script, not read result by result |
| Evans–Gariepy, 2015 revised edition | `foundations/EvansGariepy2015.pdf` | 150 theorems, lemmas, corollaries and propositions, and 73 definition headings, in chapters 1–6: the 223-row inventory redone against this edition, which replaced the 1992 first edition on 3 November 2026 | Has a text layer; printed page = PDF page minus 16. Classified against Mathlib and the library in `docs/BOOK_COVERAGE.md` |
| Lax, *Functional Analysis* | `foundations/Lax2002.djvu` | None yet | **Unread:** it needs `djvulibre` or a PDF copy. Chapter mapping waits for that |
| Evans, 2010, second edition | `foundations/Evans2010.pdf` | None yet: task EVANS-INVENTORY | Supplied on 4 November 2026. A scan with an OCR text layer in full-width Unicode: normalize to NFKC, and check formulas against the page images. The page offset drifts from 18 to 9; see the registry entry |
| Friedman, *Foundations of Modern Analysis*, 1982 Dover reprint | `foundations/Friedman1982.pdf` | None yet: task FRIEDMAN-INVENTORY | Supplied on 4 November 2026. A scan with no text layer, two printed pages per PDF page, rotated; see the registry entry. Key proposed in `bibliography/proposed.bib`. Results the papers need come first; full coverage later |

**Where they go:**

| Book chapter | Results | Project chapter | Mathlib, by text search only |
|---|---:|---|---|
| Brezis 1, Hahn–Banach and convex functions | 13 | IA `FunctionalAnalysis`, `Convex` | Hahn–Banach found |
| Brezis 2, Banach–Steinhaus, closed graph | 21 | IA `FunctionalAnalysis` | Banach–Steinhaus and open mapping found |
| Brezis 3, weak topologies, reflexivity, uniform convexity | 33 | IA `FunctionalAnalysis` | Banach–Alaoglu found. Eberlein–Šmulian not found. Milman–Pettis is a Mathlib TODO |
| Brezis 4, $L^p$ spaces | 33 | IA `Lp` | Much of the basic theory. This is the chapter already under way |
| Brezis 5, Hilbert spaces | 17 | IA `FunctionalAnalysis`, `Monotone` | Lax–Milgram found. Stampacchia not found |
| Brezis 6, compact operators, spectral theory | 13 | IA `FunctionalAnalysis` | Partly |
| Brezis 7, Hille–Yosida | 10 | IA `FunctionalAnalysis` | Not found |
| Brezis 8, one-dimensional Sobolev spaces | 22 | IA `Sobolev`, IB `Elliptic` | Weak derivatives not found |
| Brezis 9, $W^{1,p}(\Omega)$ and elliptic problems | 37 | IA `Sobolev`, IB `Elliptic` | Gagliardo–Nirenberg–Sobolev partly. Rellich not found |
| Brezis 10, heat and wave equations | 14 | IB `Parabolic` | Not found |
| Brezis 11, complements | 37 | IA `FunctionalAnalysis` | Mixed |
| Evans–Gariepy 1, measure theory | 38 | IA `Lp`, `GeometricMeasure` | Besicovitch, Vitali families, differentiation and Riesz–Markov found |
| Evans–Gariepy 2, Hausdorff measure | 14 | IA `GeometricMeasure` | Hausdorff measure found. The isodiametric inequality not found |
| Evans–Gariepy 3, area and coarea | 20 | IA `GeometricMeasure` | Rademacher and an injective change of variables found. Coarea not found |
| Evans–Gariepy 4, Sobolev functions | 22 | IA `Sobolev`, `GeometricMeasure` | As Brezis 9. Capacity not found |
| Evans–Gariepy 5, BV functions | 32 | IA `BoundedVariation` | Only one-variable bounded variation found |
| Evans–Gariepy 6, approximate differentiability, convexity | 16 | IA `GeometricMeasure`, `Convex` | Aleksandrov and Whitney extension not found |

These searches are for names only, so they can miss a result under another name. Each result still needs classifying as in Mathlib, in a sibling or missing, and a Mathlib scout can do that from the inventories.

**How it should go:**
1. **Priority follows the papers.** What section 3 needs comes first: most of Brezis 4 and 9, and Evans–Gariepy 5 for Gomes–Üçer.
2. **Then treat the rest as a long-running queue** of delegated tasks. This is a long-term aim, not a milestone.
3. **Conventions differ.** Evans–Gariepy calls an outer measure a "measure", lets "integrable" include infinite integrals, and doesn't identify functions equal almost everywhere. Each statement's Fidelity section has to record how it maps onto Mathlib's conventions.

## 6. Issues found in the papers

These came from reading the sources. **They're yours to judge**, and I've confirmed only the first two against the tex.

They're now recorded as `[[finding]]` blocks in each paper's record in `paper_registry/`, all `open`, each with a check of whether a convention of the paper already supplies what seems missing, and they print in the status edition (section 10 of `plan.md`). The records are the current version: two of the Gomes–Üçer items appear to be settled by conventions in the paper, and its `main.pdf` is older than `main.tex`, which explains the difference between them.

| Paper | Issue |
|---|---|
| Superquadratic | $d > 2$ isn't among the assumptions, but the later proof uses it: `techlemma` assumes it |
| Subquadratic | The A10 exponent range rests on a Mathematica computation in Pimentel's thesis, which isn't available locally. A coarse numerical search supports the displayed bound, but doesn't verify it |
| Ferreira–Gomes–Tada | Problem `OP` requires $g \in C^1$, while the examples use $m^r$ with $r < 1$, which isn't $C^1$ at $m = 0$ |
| Subquadratic | `lrsqc2` is stated with constant 1 and no terminal term. `cor2sec10` has an exponent typo. The Morrey step in `mholder` needs $\bar r > d + 1$ on the cylinder |
| Superquadratic | `pram1` cites the wrong estimate. The lower bound in A7 looks unused |
| Gomes–Üçer | The two "equivalent conditions" for $\mathcal{U}(m)$ hold only under the assumptions of `weak.is.strong`. `strong.is.weak` has only $L^1$ bounds, where the extended integral matters. `lem:bv-chain` and `lub-lemma` have no proofs. `main.tex` differs in its theorems from `main.pdf` |
| Ferreira–Gomes–Üçer | The sibling reads "measurable" as Borel on the positive-mass set, while the paper's wording may be Lebesgue. `def:weak`'s integrand has no Lean integrability lemma, so `0 ≤ ∫` could hold trivially |

## 7. Decisions for you

| # | Decision | Recommendation |
|---|---|---|
| 1 | Order of targets | As in section 4, with the superquadratic Lipschitz theorem as the first new MFG result |
| 2 | Stationary paper: port or reprove | Decide after the pilot. Don't start porting `Theorems/` yet |
| 3 | "Measurable" in the stationary paper | Your call as author: state Borel and disclose it, or prove the bridge |
| 4 | New `BoundedVariation` chapter in Part IA | Added to the map, since Gomes–Üçer needs it. Its size waits on the slicing trial |
| 5 | Do "fully formalized" books include exercises? | Numbered results only at first |
| 6 | Sources | Provide a working copy of Pimentel's thesis, and make Lax readable. Evans's PDE book was supplied on 4 November 2026 |
| 7 | Gomes–Üçer version | Which version to formalize, since `main.tex` changed today. I've pinned today's snapshot |
