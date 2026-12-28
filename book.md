# The book of results: parts and chapter map

**Status:** revision 4, 2 November 2026. The chapter list is `book/structure.toml`, and what each chapter has stated, proved and approved is in `docs/ledger.csv` and the status edition, not here.

This document owns the book's structure. All rules, including those for editions, labels, ordering and overlap between parts, are in section 11 of [plan.md](plan.md).

The book, the vault, the challenges and the Lean code share this structure, so a result has the same path at every level.

## The five parts

| Part | Title | Folder at all four levels | Contains | Test for what belongs |
|---|---|---|---|---|
| **IA** | Foundations: analysis | `AnalysisBase/` | General analysis | It's useful with no differential equation in sight |
| **IB** | Foundations: PDE | `PDEBase/` | Elliptic, parabolic, transport and viscosity theory | It concerns a PDE or class of PDEs, with no mean-field coupling |
| **IC** | Foundations: numerical analysis | `NumericsBase/` | Galerkin methods, finite elements, finite differences and monotone schemes | It concerns a discretization of a PDE or variational problem, with no mean-field coupling |
| **II** | Mean-field games | `MFG/` | Foundational MFG results | It couples a control or value problem with a population, and is standard theory |
| **III** | Formalized papers | `Papers/<Slug>/` | One chapter per paper | It's stated in one paper's own setting or assumptions |

Lean imports run in one direction only: IA ← IB ← IC ← II ← III. So no part needs a later one. Within a part, chapters form a dependency graph rather than a strict line, and explanatory forward references are allowed.

## Chapter map

This is a map of where things go, not a commitment to formalize all of it. A chapter enters the book once it has content. The order in `book/structure.toml` is authoritative, and folders below that it doesn't list yet are proposals.

### Part IA: Foundations, analysis

| Folder | Chapter | Content |
|---|---|---|
| `Lp` | Measure theory and $L^p$ spaces | Inequalities, duality, reflexivity, uniform convexity, compactness |
| `FunctionalAnalysis` | Functional analysis | Hahn–Banach, Baire category, weak topologies, reflexivity, compact and self-adjoint operators, semigroups and Hille–Yosida, in the spaces the argument requires |
| `GeometricMeasure` | Geometric measure theory | Covering and differentiation theorems, Hausdorff measure, Rademacher, area and coarea formulas, capacity, fine properties, Aleksandrov |
| `Domains` | Domains and the torus | Subsets of $\mathbb{R}^d$, periodic functions, Gauss–Green, Fourier series |
| `Sobolev` | Sobolev spaces | Weak derivatives, embeddings, Poincaré, Rellich–Kondrachov |
| `Holder` | Hölder spaces | Banach structure, interpolation, parabolic Hölder spaces |
| `TimeSpaces` | Functions of time | Bochner spaces, weak time derivatives, Lions–Magenes, Aubin–Lions. The papers analysed so far don't need these yet |
| `BoundedVariation` | Functions of bounded variation | BV with $Du \in L^1$, traces, compactness, chain rule. Needed by Gomes–Üçer |
| `Convex` | Convex analysis | Fenchel conjugate, subdifferential, Legendre duality, Danskin |
| `FixedPoints` | Fixed points | Brouwer, Kakutani, Schauder |
| `Monotone` | Monotone operators | Minty's lemma, variational inequalities, Browder–Minty |
| `Transport` | Probability measures and optimal transport | Couplings, static Wasserstein distances, compactness, derivatives on measures |
| `Stochastic` | Stochastic analysis | Brownian motion, Itô calculus, SDEs |

### Part IB: Foundations, PDE

| Folder | Chapter | Content |
|---|---|---|
| `Elliptic` | Elliptic equations | Weak solutions, Schauder estimates, De Giorgi–Nash–Moser |
| `Parabolic` | Parabolic equations | Heat kernels, maximum principles, Schauder estimates, energy methods |
| `Hyperbolic` | Hyperbolic equations | The wave equation: d'Alembert's formula, energy methods |
| `FokkerPlanck` | Transport and Fokker–Planck equations | Continuity equation, weak solutions, duality, positivity, Benamou–Brenier, the link from SDEs |
| `Control` | Control and calculus of variations | Dynamic programming, verification, Tonelli |
| `HamiltonJacobi` | Hamilton–Jacobi equations and viscosity solutions | Comparison, stability, Hopf–Lax, Hopf–Cole, Lipschitz and semiconcavity estimates |
| `Nonlocal` | Nonlocal equations | Stable (fractional) operators and their symbols, stable heat kernels and semigroups, nonlocal viscous Hamilton–Jacobi and Fokker–Planck equations |

Control comes before Hamilton–Jacobi, because Hopf–Lax can use its variational definitions. Nonlocal comes last, so that its equations can use every other chapter of the part.

### Part IC: Foundations, numerical analysis

| Folder | Chapter | Content |
|---|---|---|
| `Galerkin` | Galerkin methods | Céa's lemma, the discrete Lax–Milgram theorem, Strang's lemmas, the inf-sup condition, Galerkin approximation of monotone operators and variational inequalities. No geometry enters |
| `FiniteElements` | Finite elements: meshes, interpolation and error estimates | Simplicial meshes, finite element spaces, interpolation and projection, inverse estimates, the discrete maximum principle, error estimates for elliptic problems. The mesh and interpolation modules import no PDE. Moved here from Part IA on 21 November 2026 |
| `Schemes` | Finite differences and monotone schemes | Consistency, stability and monotonicity, convergence to viscosity solutions |

The sources are Brenner and Scott, *The Mathematical Theory of Finite Element Methods*, and Ern and Guermond, *Finite Elements I*. A discretized mean-field game belongs in Part II.

### Part II: Mean-field games

| Folder | Chapter |
|---|---|
| `Systems` | MFG systems and hypotheses, such as monotonicity, convexity and growth |
| `FiniteState` | Finite-state and discrete-time games |
| `Uniqueness` | The Lasry–Lions argument, in each setting |
| `StationaryExistence` | Stationary second-order existence |
| `TimeDependentExistence` | Time-dependent second-order existence |
| `Potential` | Potential games and variational structure |
| `Weak` | Weak solutions and monotonicity methods |
| `FirstOrder` | First-order games and vanishing viscosity |
| `LinearQuadratic` | Linear-quadratic games |
| `NPlayer` | The $N$-player limit, propagation of chaos, $\varepsilon$-Nash equilibria |

### Part III: Formalized papers

Each chapter is one paper, in folder `Papers/<Slug>/`, with:

- **Header:** the title from the paper's record in `paper_registry/`, a citation, and the source version formalized.
- **Coverage:** one line such as "3 of 5 main theorems", counted from the record's `[[theorem]]` entries by the rules in section 10 of `plan.md`. It says so if the inventory hasn't been reviewed. The book of results prints only admitted statements, so this line shows readers what was left out.
- **Definitions and assumptions** specific to the paper, each after those it uses.
- **Results,** in the order of the record's `[[theorem]]` entries, which is the paper's own. Printing the paper's theorem numbers isn't built yet.

A paper chapter can show a theorem whose home is in Part I or II, printed from the same note, with a cross-reference. See "Overlap between parts" in section 11 of `plan.md`.

**Books aren't chapters.** Brezis, Evans, Lax and Evans–Gariepy are coverage maps: their results live in Parts IA and IB, and each book is to get a generated page showing coverage, which isn't built yet. See `paper_registry/ROADMAP.md`.

## Placement examples

| Result | Part | Why |
|---|---|---|
| Clarkson's inequalities | IA | No PDE involved |
| Aubin–Lions compactness | IA | A statement about function spaces, used by PDE but not about one |
| Static Wasserstein distances | IA | A metric on measures |
| Flat derivative on measures | IA | Calculus on measures |
| Lasry–Lions monotone couplings | II | The condition is meaningful through the MFG system |
| Heat kernel | IB | One specific PDE |
| Viscosity comparison for Hamilton–Jacobi | IB | No population coupling |
| The law of an SDE solves Fokker–Planck | IB | Links stochastic analysis in IA to a PDE |
| Lasry–Lions uniqueness | II | Standard theory coupling $u$ and $m$, citing its origin |
| A general monotone-operator theorem first proved for a paper | IA | Moved there from the paper, whose chapter points to it |
| Existence under one paper's specific growth conditions | III | Stated in that paper's own setting |

## Numbering

Results are numbered within chapters, with the part in the label, as in Theorem IA.1.4. Numbers can change between editions, so stored references use note identifiers. Back matter has a bibliography.
