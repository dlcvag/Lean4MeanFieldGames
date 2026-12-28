# Roadmap: the versions after `v0.1`

**Date:** 14 December 2026, with the schedule revised on 17 December. **Status:** the owner's direction. The owner confirmed the schedule on 17 December 2026, and accepted the recommended answer to each of the decisions R1 to R8 at the end. Nothing here is a claim about what is proved: the ledger and the book of results say that.

`v0.1` ships the analysis underneath mean-field games, five checked `MFG` chapters and five paper packages. The versions after it have two kinds of goals:

- **MFG milestones**: a reusable stationary existence-and-uniqueness theorem in `v0.2`, and one complete time-dependent forward–backward system in `v0.3`. This page adds the master equation (`v0.6`, as a stretch goal) and the convergence problem (after `v0.6`), in the section on the master equation below.
- **Sixteen foundation tracks**, each following standard books, which give the theory those milestones and later papers stand on. They are the subject of this page.

The tracks are worked like the books already registered: each book gets a registry record (`paper_registry/<Id>.toml`, `kind = "book"`) and an inventory of its numbered results (`paper_registry/inventory/`), and its results go into their natural chapters, with no folder per book. A version's share of a track is a list of the book's chapters (the chapter numbers below are from memory, to be checked against each inventory), and the version is finished when every result of those chapters is either proved and approved, or marked out of scope with a reason.

## Where each track starts

Counts of theorem notes with a checked proof, from `docs/ledger.csv` on 14 December 2026.

| Track | Chapters | Checked theorems | Sources | Registry and inventory |
|---|---|---|---|---|
| 1. Elliptic equations | `PDEBase/Elliptic`, with `AnalysisBase/Sobolev` and `Holder` | 20 | Gilbarg–Trudinger (`GilTru`); Ladyzhenskaya–Uraltseva, *Linear and quasilinear elliptic equations* (proposed key) | `GilbargTrudinger2001`: 312 results inventoried: 178 missing, 107 partly covered, 23 covered. Ladyzhenskaya–Uraltseva: none yet |
| 2. Parabolic equations | `PDEBase/Parabolic`, `PDEBase/Nonlocal` | 14 | Lieberman, *Second order parabolic differential equations* (proposed key); Ladyzhenskaya–Solonnikov–Uraltseva (`Lad`) | none yet |
| 3. Viscosity solutions | `PDEBase/HamiltonJacobi` | 136 | Barles (`Barlesbook`); Bardi–Capuzzo-Dolcetta (`Bardi`); Crandall–Ishii–Lions (`crandallUserGuideViscosity1992`) for the second-order case; Tran (`tranHamiltonJacobiEquationsTheory2021`), already registered | `Tran2021` only |
| 4. Stochastic calculus | `AnalysisBase/Stochastic`, empty today | 0 | Evans, *An introduction to stochastic differential equations* (proposed key; the book of his lecture notes); Øksendal (`MR2001996`) as a second reference | none yet |
| 5. Stochastic optimal control | `PDEBase/Control` | 22 | Fleming–Soner (`Fleming2006`) | none yet |
| 6. Deterministic optimal control | `PDEBase/Control`, with `PDEBase/HamiltonJacobi` | 22 checked, 23 stated (the whole chapter) | Bardi–Capuzzo-Dolcetta (`Bardi`); Fleming–Soner Chapter I; Cannarsa–Sinestrari (`cannarsa`); Evans's control notes (`evanscontrol`) | none yet |
| 7. Calculus of variations | `PDEBase/Control` (one-dimensional), with `AnalysisBase/Convex` and `Sobolev` | counted in tracks 6 and 8 | Buttazzo–Giaquinta–Hildebrandt (`buttazzoOneDimensionalVariationalProblems1998`, proposed); Dacorogna (`Dacorogna1`); Giaquinta (`giaquintaMultipleIntegralsCalculus1983`, proposed) | `Giaquinta1983` registered |
| 8. Weak convergence methods | `AnalysisBase/FunctionalAnalysis`, `Convex` and `Sobolev` | none of the book yet | Evans, *Weak convergence methods for nonlinear PDE* (`Eva`), the whole book | none yet |
| 9. Optimal transport | `AnalysisBase/Transport`, `PDEBase/FokkerPlanck` | 3 | Santambrogio (`Santambrogiobook`); Villani (`Villanithebook`, `Villani2008`); Ambrosio–Gigli–Savaré (`Ambrosiogiglisav`) | none yet |
| 10. Finite-state mean-field games | `MFG/FiniteState`, with `AnalysisBase/FixedPoints` and `Convex` | 1, and 12 notes with no statement yet | Norris, *Markov chains* (`citeulike:1400630`); Gomes–Mohr–Souza (`gomesDiscreteTimeFinite2010`, `gomesContinuousTimeFinite2013`) | none yet |
| 11. Numerical analysis | `NumericsBase/Schemes`, `FiniteElements` | 5 | Barles–Souganidis (`BS91`); Achdou–Capuzzo-Dolcetta (`achdouMeanFieldGames2010`) | none yet |
| 12. Weak KAM and Aubry–Mather theory | `PDEBase/HamiltonJacobi`, `PDEBase/Control` | counted in tracks 3 and 6 | Fathi, *The weak KAM theorem in Lagrangian dynamics* (proposed key), with his papers (`FATH1`, `FATH2`); Contreras–Iturriaga (proposed key); Mather (`Ma`) | none yet |
| 13. Probability: weak convergence and particle limits | `AnalysisBase/Transport`, `Stochastic` | 3 (the Transport chapter) | Billingsley, *Convergence of probability measures* (proposed key); Fournier–Guillin (proposed key); Sznitman (`Sz`); Carmona–Delarue (`carmona2018probabilistic`) | none yet |
| 14. Harmonic analysis | `AnalysisBase/Lp`, with `Sobolev` | counted in `Lp` (137) | Stein, *Singular integrals* (proposed key); Grafakos, *Classical Fourier analysis* (proposed key) | none yet |
| 15. Evolution equations in Banach spaces | `AnalysisBase/FunctionalAnalysis`, `TimeSpaces` | counted in those chapters | Pazy (proposed key); Lions–Magenes (proposed key) | none yet |
| 16. Calculus on spaces of measures | `AnalysisBase/Transport` | 0 | Cardaliaguet–Delarue–Lasry–Lions (`2015arXiv150902505C`) Chapter 2; Carmona–Delarue Volume I Chapter 5; Cardaliaguet's notes (`Cardialaguet10`) | none yet |

What the dependencies already give: Mathlib has the definition of real Brownian motion (`ProbabilityTheory.IsBrownianReal`) and its basic properties, martingales and conditional expectation, but no proof that a Brownian motion exists, and no stochastic integral; TauCeti has Harnack's inequality for harmonic functions, viscosity solutions of the Monge–Ampère equation, and a large optimal transport library (couplings, $c$-transforms, Kantorovich duality, Brenier's theorem, Wasserstein spaces and the continuity equation); Mathlib has the Picard–Lindelöf theorem; and the library has Brouwer's and Kakutani's fixed point theorems (`AnalysisBase/FixedPoints`). Under the project's rules these are reached through the interface layer, and TauCeti's results are restated rather than proved again.

## The tracks

### 1. Elliptic equations

**First part (classical and weak linear theory).** Gilbarg–Trudinger Chapters 2–4 and 6: harmonic functions, maximum principles, Harnack, Hölder estimates for the Poisson equation, Schauder interior and global estimates, and the Dirichlet problem by the method of continuity. Then Chapter 8: weak solutions, the De Giorgi–Nash–Moser estimates and the weak Harnack inequality, by adapting Armstrong's `EllipticRegularityLean` and `DeGiorgi` with attribution, as `docs/ELLIPTIC_REGULARITY_TRANSFER_PLAN.md` describes. `docs/GT_PACKETS_PLAN.md` already breaks the first Gilbarg–Trudinger chapters into packets.

**Second part (quasilinear theory).** Ladyzhenskaya–Uraltseva for divergence-form quasilinear equations: $L^\infty$ bounds and Hölder estimates by De Giorgi's method, and gradient bounds. Alongside it, Gilbarg–Trudinger Chapters 9–11 and 13–15: the Aleksandrov–Bakelman–Pucci estimate and Krylov–Safonov, comparison principles for quasilinear operators, Leray–Schauder existence, and gradient estimates. This is what stationary MFG systems with power-growth Hamiltonians need beyond the monotone-operator route.

### 2. Parabolic equations

**First part (linear theory).** Lieberman's maximum principles, parabolic Hölder spaces, Schauder estimates and the existence theory for the Cauchy–Dirichlet problem, with Ladyzhenskaya–Solonnikov–Uraltseva Chapters III–IV for weak solutions in the energy class and the linear theory with smooth coefficients. The periodic heat kernel and the toolkit in `docs/PARABOLIC_PLAN.md` are the start. The periodic parabolic Hölder tasks opened on 14 December 2026 (group `HARVEST-DEC14`) belong here. The `v0.3` time-dependent system needs this part.

**Second part (quasilinear theory).** Ladyzhenskaya–Solonnikov–Uraltseva Chapters V–VI and the matching chapters of Lieberman: a priori bounds, Hölder and gradient estimates, and existence for quasilinear equations. The stable-semigroup and nonlocal Hamilton–Jacobi tasks of the new `Nonlocal` chapter are a companion to this part, not a prerequisite.

### 3. Viscosity solutions

**First part (first-order equations).** Barles and Bardi–Capuzzo-Dolcetta Chapters II–III: definitions, stability, comparison on $\mathbb{R}^n$ and on the torus, Perron's method, and the value function of a deterministic control problem as the unique viscosity solution of its Hamilton–Jacobi–Bellman equation, which track 6 shares. Much of this is already in `PDEBase/HamiltonJacobi` (`docs/HAMILTON_JACOBI_PLAN.md`), and Tran's Chapter 1, if it misses `v0.1`, finishes here. The first task is to map those 136 theorems onto the two books' inventories, so that what is missing is known.

**Second part (second-order equations).** The Crandall–Ishii–Lions theorem of sums (through Jensen's lemma and Aleksandrov's theorem), comparison for degenerate elliptic and parabolic equations, and stability. This is the hardest step in the track, and track 5 waits for it.

### 4. Stochastic calculus

**First part (Itô calculus).** Evans Chapters 2–4: from Mathlib's definition of Brownian motion, the existence of one, $d$-dimensional Brownian motion, the Itô integral for adapted square-integrable integrands, the Itô isometry, and Itô's formula. It depends on Mathlib alone, so it can start at once, in parallel with the other tracks. The one result of this chapter that the harvest of 14 December 2026 opened, conditional expectation with an independent variable frozen (`CONDEXP-INDEPENDENT-FREEZING`), is its first file. Much of this part is proved from Øksendal's book on the branch `ricardo/oksendal-sde`, which is not audited or on `main` yet; Itô's formula and the existence of Brownian motion are still to do. The owner's rulings on its definitions are in section 0 of `docs/STOCHASTIC_PLAN.md`.

**Second part (stochastic differential equations).** Evans Chapter 5: existence and uniqueness of strong solutions under Lipschitz coefficients, moment bounds, the Markov property, and the generator. Then the link to the PDE chapters: Feynman–Kac, and the law of the solution as a solution of the Fokker–Planck equation, which `docs/STOCHASTIC_PLAN.md` plans and `PDEBase/FokkerPlanck` receives.

### 5. Stochastic optimal control

Fleming–Soner Chapters III–V: dynamic programming for controlled Markov diffusions, the verification theorem for classical solutions of the Hamilton–Jacobi–Bellman equation, and the value function as the unique viscosity solution when it is not smooth. Chapter I, the deterministic case, belongs to track 6. `docs/CONTROL_PLAN.md` plans what the registered MFG papers need from this chapter. The track needs the second part of tracks 3 and 4, and the first part of track 2 for the classical verification theorem.

### 6. Deterministic optimal control

Controlled ordinary differential equations, existence of optimal controls, the dynamic programming principle, the value function's Lipschitz and semiconcavity estimates, Pontryagin's maximum principle, verification, and optimal synthesis, from Bardi–Capuzzo-Dolcetta Chapter III, Fleming–Soner Chapter I and Cannarsa–Sinestrari. `PDEBase/Control` already has controlled ODEs, Tonelli existence, dynamic programming, the Lax–Oleinik semigroup, discounted values and their viscosity property, and differential games, with 23 stated theorems still open; `docs/CONTROL_PLAN.md` plans the rest. The first task is to finish the 23 and map the chapter onto the books, and then Pontryagin's principle, which the library does not have. First-order MFG, in `v0.2` and the first-order route of `v0.3`, uses this track.

### 7. Calculus of variations

**One-dimensional.** Buttazzo–Giaquinta–Hildebrandt: the direct method on $W^{1,p}$ of an interval, Tonelli's existence theorem, the Euler–Lagrange and du Bois-Reymond equations, regularity of minimizers, the Weierstrass and Legendre conditions, Jacobi fields and conjugate points, and the Lavrentiev phenomenon. Tonelli existence, the Euler–Lagrange equation and minimizer regularity are already in `PDEBase/Control`; the rest is new.

**Multi-dimensional.** Dacorogna and Giaquinta: lower semicontinuity of integral functionals under weak convergence (convex, polyconvex and quasiconvex integrands), existence by the direct method on $W^{1,p}(\Omega)$, the weak Euler–Lagrange equation, and regularity of minimizers (Giaquinta's Caccioppoli inequalities and Morrey–Campanato estimates, shared with track 1). It needs the Sobolev chapter and track 8's lower semicontinuity theorems, and gives the variational route to stationary MFG with potential couplings.

### 8. Weak convergence methods

The whole of Evans's *Weak convergence methods for nonlinear partial differential equations*: weak and weak-* convergence and Young measures, convexity and lower semicontinuity, quasiconvexity, concentration compactness, compensated compactness and the div–curl lemma, and its applications to nonlinear equations. It is short, and many of its results are used elsewhere: lower semicontinuity by track 7, Young measures and compensated compactness by Evans's adjoint method for Hamilton–Jacobi equations (registered as `Evans2010Adjoint`) and by weak solutions of MFG systems. It rests on `AnalysisBase/FunctionalAnalysis`, `Lp` and `Sobolev`, which are among the library's largest chapters.

### 9. Optimal transport

**First part (static theory).** Santambrogio Chapters 1–3 and 5, with Villani's *Topics*: the Monge and Kantorovich problems, existence of optimal plans, Kantorovich duality, $c$-concavity, Brenier's theorem, and the Wasserstein distances with their topology. TauCeti has most of this, so the work is mainly to restate it through the interface, map it onto Santambrogio's inventory, and prove what is missing. MFG with measure-valued couplings needs the Wasserstein topology.

**Second part (dynamic theory).** The continuity equation, the Benamou–Brenier formula, displacement convexity, and Wasserstein gradient flows and the JKO scheme, from Santambrogio Chapters 4, 7 and 8 and Ambrosio–Gigli–Savaré. Potential MFG and the variational formulation of the time-dependent system use it, and `PDEBase/FokkerPlanck` receives the continuity equation part.

### 10. Finite-state mean-field games

The mathematics finite-state MFG need, with the games themselves in `MFG/FiniteState`, as `docs/FINITE_STATE_PLAN.md` plans:

- **Markov chains.** Discrete- and continuous-time chains on a finite set from Norris: transition matrices and generators, the Kolmogorov forward and backward equations, invariant measures, and convergence to equilibrium.
- **Ordinary differential equations on the simplex.** Existence and uniqueness from Mathlib's Picard–Lindelöf, invariance of the simplex, Grönwall bounds, and two-point boundary value problems in finite dimensions.
- **Control on a finite state space.** Dynamic programming and the verification theorem for controlled Markov chains, in discrete and continuous time.
- **Fixed points and monotonicity.** Brouwer and Kakutani on the simplex (already in `AnalysisBase/FixedPoints`) for existence; monotone couplings and the Lasry–Lions argument for uniqueness; convex duality and the Karush–Kuhn–Tucker conditions for potential games.
- **Long-time behaviour.** Lyapunov functions and convergence to stationary solutions.

It depends on no PDE track, so, like stochastic calculus, it can start at once, and it gives the first complete MFG existence and uniqueness theorems with every step proved.

### 11. Numerical analysis

**First part (monotone schemes).** The Barles–Souganidis theorem: a monotone, stable and consistent scheme converges to the viscosity solution, given a strong comparison principle. Finite-difference schemes for Hamilton–Jacobi and Fokker–Planck equations with the discrete adjoint structure of Achdou–Capuzzo-Dolcetta, and mass conservation. The semi-Lagrangian tasks opened on 14 December 2026 and `NumericsBase/Schemes/MonotoneSchemes` are the start, and the scheme of the MFG milestone `v0.3` is its first application. It needs track 3's comparison principles.

**Second part (convergence for MFG).** Existence and uniqueness for the discrete MFG system, a priori bounds uniform in the mesh, and convergence to the continuous solution, classical or weak.

### 12. Weak KAM and Aubry–Mather theory

Fathi's weak KAM theorem: the critical value, the existence of solutions of the cell problem, the Lax–Oleinik semigroup and its convergence, calibrated curves, the Aubry and Mañé sets, Mather measures and their characterization by closed measures, and the effective Hamiltonian. The library already has the Lax–Oleinik semigroup, periodic action minimizers and Mather measures, so the first task is to map them onto the inventory. Ergodic and stationary first-order MFG, and the long-time behaviour of the time-dependent system, use it. It needs the first parts of tracks 3 and 6.

### 13. Probability: weak convergence and particle limits

**First part (weak convergence of measures).** Billingsley: weak convergence, Prokhorov's theorem, tightness on Polish spaces, and convergence in the Skorokhod and uniform path spaces. Then empirical measures of independent samples, and their rate of convergence in Wasserstein distance (Fournier–Guillin). Check first what Mathlib already has.

**Second part (McKean–Vlasov and propagation of chaos).** Sznitman and Carmona–Delarue Volume I: existence and uniqueness for McKean–Vlasov stochastic differential equations, and propagation of chaos with quantitative rates. It needs the second part of track 4, and the convergence problem uses it.

**Third part (backward equations).** Backward stochastic differential equations and forward–backward systems, for the probabilistic approach to MFG and for common noise.

### 14. Harmonic analysis

Stein and Grafakos: the Calderón–Zygmund decomposition, singular integrals and their $L^p$ bounds, the Hardy–Littlewood maximal function, Marcinkiewicz interpolation (begun in `v0.1`), Fourier multipliers on $\mathbb{R}^n$ and the torus, and Littlewood–Paley theory. Gilbarg–Trudinger Chapter 9 uses it for $W^{2,p}$ estimates, the parabolic $L^p$ theory needs it, and the new `Nonlocal` chapter needs its Fourier multipliers.

### 15. Evolution equations in Banach spaces

Pazy: strongly continuous semigroups, the Hille–Yosida and Lumer–Phillips theorems, analytic semigroups, and the inhomogeneous Cauchy problem by Duhamel's formula. Lions–Magenes: weak solutions of parabolic equations by Galerkin's method, in spaces such as $L^2(0,T;H^1)$ with time derivative in $L^2(0,T;H^{-1})$, and the Lions–Magenes lemma. Parts of this are in `FunctionalAnalysis`, `TimeSpaces` and the monotone-semigroup plan (`docs/MONOTONE_SEMIGROUP_PLAN.md`); no book covers it yet. The parabolic track and the weak time-dependent MFG system use it.

### 16. Calculus on spaces of measures

The flat derivative $\delta U/\delta m$ and the intrinsic derivative $D_m U = D_y\,\delta U/\delta m$ on $\mathcal P(\mathbb T^d)$ and $\mathcal P_2(\mathbb R^d)$, Lions's derivative by lifting to $L^2(\Omega)$ and its agreement with the others, second derivatives, spaces of functions of measures with $C^k$ and Hölder norms, and the chain rule along flows of measures that solve a Fokker–Planck equation, with Itô's formula along flows of conditional laws for common noise later. It is the one area the master equation needs that no other track gives. It builds on track 9 (Wasserstein spaces and the continuity equation) and on Fréchet calculus in Mathlib.

## The master equation

The first target is the master equation of Cardaliaguet–Delarue–Lasry–Lions on the torus, with nondegenerate idiosyncratic noise, smooth data, a monotone coupling, and no common noise. Its proof goes in five steps, each with what it needs:

1. **Derivatives in the measure**, from track 16.
2. **The MFG system for every initial measure, with uniform bounds**: the time-dependent theorem for general smooth Hamiltonians (`v0.4`), which extends the quadratic one of `v0.3`, with parabolic Schauder estimates (track 2) and uniqueness under the Lasry–Lions condition.
3. **The linearized MFG system**, a linear forward–backward system, with its estimates. This is the core: it shows that $U(t,m)$, the value $u(t,\cdot)$ of the solution started from $m$ at time $t$, is differentiable in $m$, and represents $\delta U/\delta m$.
4. **The master equation**: $U$ is a classical solution, and classical solutions are unique.
5. **The convergence problem**: the Nash system of $N$ players, a parabolic system on $\mathbb T^{Nd}$, is compared with $U$ on empirical measures, by propagation of chaos and the empirical-measure rates of track 13.

Steps 1 and 2 belong to `v0.4`, step 3 to `v0.5` and step 4 to `v0.6`, as a stretch goal. Step 5 comes after `v0.6`. Common noise comes after: a stochastic Hamilton–Jacobi–Bellman equation, a stochastic Fokker–Planck equation, conditional laws, and backward stochastic equations (tracks 4, 5 and 13's third part, with some theory of stochastic PDE). Two other routes are recorded for later, and not planned: monotone solutions (`bertucciMonotoneSolutionsMean2023`), and the deterministic first-order master equation under displacement monotonicity (`gangboGlobalWellposednessMaster2021`), which needs Hamiltonian flows on Wasserstein space.

## Schedule

One version a month, from January to May 2027. **Each version is released on its date with what is finished by then,** and what isn't finished moves to the next one. The schedule puts the chain that leads to the master equation first. It replaces the order of 14 December, which gave part of eleven tracks to `v0.3` and the whole roadmap to May. The sizes behind the change are in [ESTIMATES.md](ESTIMATES.md) (snapshot of 17 December 2026).

| Version | Month | MFG milestone | Foundation work it commits to | If there is room |
|---|---|---|---|---|
| `v0.2` | January | Reusable stationary existence and uniqueness | Finite-state MFG (10); deterministic control (6); viscosity, first part (3); stochastic calculus, first part (4). Parabolic Schauder estimates (2) start now, for `v0.3` | Elliptic, first part (1); one-dimensional calculus of variations (7) |
| `v0.3` | February | One time-dependent forward–backward system, with a quadratic Hamiltonian | Parabolic, first part (2); stochastic calculus, second part (4); optimal transport, first part (9); weak convergence of measures (13) | Weak convergence methods (8); evolution equations (15) |
| `v0.4` | March | The time-dependent system for general smooth Hamiltonians | Calculus on spaces of measures (16), with the continuity equation it needs from track 9; viscosity, second part (3) | The rest of optimal transport, second part (9); multi-dimensional calculus of variations (7); numerics, first part (11) |
| `v0.5` | April | The linearized MFG system, and the control problem behind the Hamilton–Jacobi–Bellman equation | Stochastic optimal control (5); McKean–Vlasov and propagation of chaos (13) | What is left from earlier versions |
| `v0.6` | May | The master equation without common noise, as a stretch goal | What remains of track 16 | What is left from earlier versions |

**After `v0.6`:** the convergence problem; backward stochastic equations (13); elliptic and parabolic, second parts (1, 2); weak KAM (12); harmonic analysis (14); numerics, second part (11).

The numbers in brackets are the tracks above. The schedule follows the dependencies:

- **The main chain is sequential.** Parabolic Schauder estimates come first, then the time-dependent system, the linearized system and the master equation. Each step waits for the one before, so a delay in one moves all the later ones, and more agents shorten it only a little.
- **The stochastic chain meets it in April.** Stochastic optimal control needs the second parts of tracks 3 and 4 and the first part of track 2, all due by March.
- **Finite-state MFG and stochastic calculus need nothing from the other tracks,** so they start first.
- **The work in the last column** is taken when the committed work is on time. Much of `v0.2`'s share of tracks 3 and 6, and `v0.3`'s share of track 9, is already in the library or in TauCeti, so its first work there is mapping, not proving.

Work outside this list goes ahead when a paper needs it, as now.

## Before each track starts

1. **Sources.** A copy of each book in `literature/books/` (supplied by the owner), and its bibliography key: Ladyzhenskaya–Uraltseva, Lieberman, Evans's SDE book, Fathi, Contreras–Iturriaga, Billingsley, Fournier–Guillin, Stein, Grafakos, Pazy and Lions–Magenes are proposed in `bibliography/proposed.bib` (Buttazzo–Giaquinta–Hildebrandt and Giaquinta are there already), with metadata to be checked against the copies.
2. **Registry and inventory.** A registry record and a numbered inventory of each book, classified against Mathlib, TauCeti and the library, like `paper_registry/inventory/GilbargTrudinger2001-classified.csv`.
3. **Chapter scope.** The chapters of each book that the version takes, in `docs/release/scope.toml` once the version is planned.
4. **Packets.** Tasks under `tasks/` for each chapter in scope, each with its challenge.

## Risks

- **The stochastic integral.** Mathlib has no Itô integral yet. Building one here is a large piece of infrastructure, and Mathlib may gain one. Each Mathlib upgrade should check, and if Mathlib's is close, the track should wait for it rather than build a second.
- **The second-order viscosity theory.** The theorem of sums is long and delicate, and tracks 3 and 5 depend on it.
- **The size of `v0.3`.** It commits to more lines than any other version, and about half of them are the linear parabolic theory. If that work is late, the general system, the linearized system and the master equation all move with it.
- **The linearized system.** Step 3 of the master equation needs estimates for a linear forward–backward system that hold uniformly in the initial measure. They are long, and nothing in the library is close to them yet.
- **The sources of `v0.2`.** On 17 December 2026 `literature/books/` had no copy of the books for its committed tracks: Barles, Bardi–Capuzzo-Dolcetta, Fleming–Soner, Cannarsa–Sinestrari, Evans's SDE book and Norris. Their inventories can't start without them.
- **Review capacity.** A book chapter brings dozens of notes, each needing audits from another model family. A version should take only as many chapters as it can audit.
- **Overlap between books.** The same theorem often appears in two books of a track, in two tracks (control in tracks 3, 5 and 6; lower semicontinuity in tracks 7 and 8), and in Evans's *PDE*. Each result gets one note, and the inventories map the others to it (section 11 of `plan.md`).

## Decisions for the owner

| # | Question | Recommendation | Decision |
|---|---|---|---|
| R1 | Are the sixteen tracks the foundation work after `v0.1`? | Yes, with the parts listed after `v0.6` left for later versions | Yes, 17 December 2026 |
| R2 | Is the schedule right: one version a month on a fixed date, with the chain to the master equation first? | Yes, with parabolic Schauder estimates, stochastic calculus and finite-state MFG started at once | Yes, 17 December 2026 |
| R3 | Which of Barles and Bardi–Capuzzo-Dolcetta is the primary book for track 3? | Bardi–Capuzzo-Dolcetta, which also covers control; Barles for discontinuous solutions and boundary conditions | As recommended, 17 December 2026 |
| R4 | Does the stochastic calculus track wait for a Mathlib Itô integral? | No; start with Brownian motion and simple integrands, and check upstream at each Mathlib upgrade | As recommended, 17 December 2026 |
| R5 | Where does the multi-dimensional calculus of variations go: `PDEBase/Control`, whose title already names it, or a chapter of its own? | `PDEBase/Control` for now; a chapter of its own if it grows past the control part | As recommended, 17 December 2026 |
| R6 | Is optimal transport mainly a restatement of TauCeti? | Yes, by the rule that TauCeti's results are restated through the interface; new proofs only for what it lacks | As recommended, 17 December 2026 |
| R7 | Is the master equation without common noise, on the torus, a stretch goal for `v0.6`, with the convergence problem after it? | Yes; common noise and the other routes later | Yes, 17 December 2026 |
| R8 | Does calculus on spaces of measures get a chapter of its own, or stay in `AnalysisBase/Transport`? | `Transport` at first; its own chapter once the master equation needs it | As recommended, 17 December 2026 |
