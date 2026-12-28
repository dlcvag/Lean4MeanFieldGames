# How many results the project needs, and how many are done

This file tracks an estimate of the project's size against what's done. Add a snapshot each time the estimate is revised, and keep the old ones, so the history shows whether the estimates are converging.

**A result** is one of the book's units: a public definition or theorem with its own note in `vault/`, as in `docs/ledger.csv`. Proof steps internal to a paper don't count, and nor do private helper lemmas.

**What counts as done:**

| Stage | Meaning | Where to count it |
|---|---|---|
| Stated | A note and a challenge, or a definition, exist on `main` | Rows of `docs/ledger.csv` |
| Proved, including branches | A proof passes the gates on a branch, landed or not | `Proved` and `In progress` rows in the ledger, checked against `python3 tools/mfg.py watch` |
| On `main` | Landed and checked | `Proved` rows in the ledger |
| Queued | A delegated task will state it, but it isn't stated yet | Packets in `delegated/` with tasks still open or claimed |

## Snapshots

| Date | Core estimate | Stated | Proved, incl. branches | On `main` | Queued, not yet stated |
|---|---:|---:|---:|---:|---:|
| 3 November 2026 | ~370–460 | 130 (~33%) | ~104 (~25%) | 39 (~10%) | not counted |
| 4 November 2026 | ~370–460 | 130 (~32%) | ~100 (~24%) | 37 (~9%) | ~57, and ~50 outside the core scope |

The **core scope** is the one the owner set: the convex duality foundations, then Ferreira–Gomes–Üçer 2025, Gomes–Üçer 2026 and Gomes–Ricciardi 2026, with the foundations they need. The **extended scope** below adds the other registered papers and the PDE chapters the queued plans cover.

## Snapshot of 17 December 2026: the roadmap after `v0.1`

This snapshot sizes [ROADMAP.md](ROADMAP.md), which is a different scope from the core and extended scopes below. It compares the size of the roadmap with the recent pace, for one version a month from January to May 2027.

**Result.** The volume fits the recent pace, but the order of 14 December overloads February, and its main results have to be proved one after another. The schedule was revised for that reason, and commits to a little under half of the roadmap by the end of May.

**How firm the numbers are.** The figures for today and for the pace are measured from the Git history and `docs/ledger.csv`, at `dd4210681`. The sizes are Claude's estimates, from the plans in `docs/`, the Gilbarg–Trudinger inventory and the lines per theorem of the existing chapters. Most of the roadmap's books have no inventory yet, so their counts could be well off.

### The order of 14 December

| Version | Month | New theorems | New lines |
|---|---|---:|---:|
| `v0.2` | January | 365–550 | 142,000–250,000 |
| `v0.3` | February | 530–805 | 272,000–445,000 |
| `v0.4` | March | 310–465 | 184,000–295,000 |
| `v0.5` | April | 50–90 | 45,000–90,000 |
| `v0.6` | May | 55–90 | 35,000–65,000 |
| **All** | | **1,310–2,000** | **678,000–1,145,000** |

### Size when the whole roadmap is done

| | 17 December 2026 | Whole roadmap |
|---|---:|---:|
| Theorems stated | 1,274, of which 1,159 proved | 2,600–3,300 |
| Notes | 1,648 | 3,300–4,200 |
| Lines of Lean, without challenges | 535,000 | 1.2–1.7 million |
| Modules | about 1,735 | 3,900–5,500 |
| Book of results | 404 pages | 900–1,150 pages |

Notes, modules and pages are scaled from today's ratios: 1.29 notes for each theorem, 308 lines for each module and 0.29 pages for each entry of the book.

### Pace

| Measure | Recent pace | Needed, January to May |
|---|---:|---:|
| Proved theorems a day | 31 (20 November to 17 December) | 9–13 |
| Lines a day | 13,400 (same period) | 4,500–7,600 |
| Approved notes a day | 51 (5 to 17 December) | 11–17 |
| Lines a day in `Elliptic`, `Parabolic` and `Holder` | 1,900 (20 November to 17 December) | 1,400–2,300, for tracks 1 and 2 |

- **The pace is of work landed on `main`.** Some of it was written earlier, on branches, so it may overstate what can be kept up.
- **February is the overload.** In the order of 14 December, `v0.3` alone needs 73–119% of the recent pace in lines.
- **Elliptic and parabolic theory is the slow part.** Tracks 1 and 2 take 210,000–350,000 lines, which is 110–185 days at those chapters' pace, and January to May has 151.
- **The estimates have been too low on speed before.** On 4 November the core scope was judged 10–15% done by effort. By 11 December the main theorems of Gomes–Üçer and Gomes–Ricciardi, and two of the three of Ferreira–Gomes–Üçer, were proved.

### Size of each track

The last column is the place of each part in the revised schedule. "If room" means it isn't committed.

| Track | New theorems | New lines | Revised schedule |
|---|---:|---:|---|
| 1. Elliptic, linear | 60–90 | 40,000–80,000 | If room |
| 1. Elliptic, quasilinear | 120–160 | 70,000–110,000 | After `v0.6` |
| 2. Parabolic, linear | 70–100 | 50,000–80,000 | `v0.3` |
| 2. Parabolic, quasilinear | 60–90 | 50,000–80,000 | After `v0.6` |
| 3. Viscosity, first order | 40–70 | 12,000–20,000 | `v0.2` |
| 3. Viscosity, second order | 30–50 | 20,000–35,000 | `v0.4` |
| 4. Stochastic calculus: Itô calculus | 40–60 | 15,000–25,000 | `v0.2` |
| 4. Stochastic calculus: differential equations | 40–60 | 20,000–30,000 | `v0.3` |
| 5. Stochastic optimal control | 40–60 | 20,000–30,000 | `v0.5` |
| 6. Deterministic optimal control | 60–90 | 25,000–35,000 | `v0.2` |
| 7. Calculus of variations, one-dimensional | 40–60 | 12,000–20,000 | If room |
| 7. Calculus of variations, multi-dimensional | 50–70 | 25,000–40,000 | If room |
| 8. Weak convergence methods | 40–60 | 20,000–35,000 | If room |
| 9. Optimal transport, static | 50–70 | 10,000–20,000 | `v0.3` |
| 9. Optimal transport, dynamic | 50–80 | 30,000–50,000 | If room, except the continuity equation, in `v0.4` |
| 10. Finite-state MFG | 50–70 | 10,000–15,000 | `v0.2` |
| 11. Numerical analysis, monotone schemes | 25–40 | 10,000–15,000 | If room |
| 11. Numerical analysis, convergence for MFG | 20–35 | 12,000–20,000 | After `v0.6` |
| 12. Weak KAM | 50–80 | 20,000–30,000 | After `v0.6` |
| 13. Weak convergence of measures | 40–60 | 12,000–20,000 | `v0.3` |
| 13. McKean–Vlasov and propagation of chaos | 30–50 | 15,000–25,000 | `v0.5` |
| 13. Backward stochastic equations | 30–50 | 15,000–25,000 | After `v0.6` |
| 14. Harmonic analysis | 60–90 | 30,000–45,000 | After `v0.6` |
| 15. Evolution equations | 60–90 | 25,000–40,000 | If room |
| 16. Calculus on spaces of measures | 30–50 | 12,000–20,000 | `v0.4` |
| 16. What remains of it | 10–20 | 5,000–10,000 | `v0.6` |
| MFG: stationary theorem, bridges and weak growth | 25–40 | 18,000–35,000 | `v0.2` |
| MFG: time-dependent system, quadratic | 15–25 | 10,000–25,000 | `v0.3` |
| MFG: the control problem behind the equation | 10–20 | 5,000–10,000 | `v0.5` |
| MFG: master equation, steps 2–4 | 40–70 | 40,000–80,000 | `v0.4`–`v0.6` |
| MFG: convergence problem | 25–40 | 20,000–40,000 | After `v0.6` |

The committed work of the revised schedule, by version:

| Version | Month | New theorems | New lines |
|---|---|---:|---:|
| `v0.2` | January | 215–330 | 80,000–130,000 |
| `v0.3` | February | 215–315 | 102,000–175,000 |
| `v0.4` | March | 60–100 | 32,000–55,000 |
| `v0.5` | April | 80–130 | 40,000–65,000 |
| `v0.6` | May | 10–20 | 5,000–10,000 |
| Master equation, steps 2–4 | March to May | 40–70 | 40,000–80,000 |
| **All** | | **620–965** | **299,000–515,000** |

That is a little under half of the roadmap. It leaves out the continuity equation, which is counted with the rest of track 9. The work marked "if room" is about a quarter, and the work after `v0.6` a little over a quarter.

## Snapshot of 4 November 2026

### Core scope

| Area | Estimated need | Stated | Proved, incl. branches | On `main` | Queued |
|---|---:|---:|---:|---:|---:|
| $L^p$, functional analysis, monotone operators | 75–85 | 55 | ~51 | 30 | 14 |
| Convex duality, with the Gomes–Ricciardi toolkit | 70–80 | 51 | ~47 | 5 | 17 |
| Torus and cylinder Sobolev | 25–35 | 2 | 2 | 2 | 8 |
| BV on the space-time cylinder | 25–35 | 0 | 0 | 0 | 2 |
| Bounded and box domains: Green identities, traces, Rellich | 30–45 | 0 | 0 | 0 | 0 |
| Approximation, maximal functions, Carathéodory composition | 15–20 | 0 | 0 | 0 | 13 |
| **Foundations** | **~245–300** | **108** | **~100** | **37** | **~54** |
| Ferreira–Gomes–Üçer 2025 | 40–45 | 22 | 0 | 0 | 0 |
| Gomes–Üçer 2026 | 45–60 | 0 | 0 | 0 | 3 |
| Gomes–Ricciardi 2026 | 40–55 | 0 | 0 | 0 | 0 |
| **Papers** | **~125–160** | **22** | **0** | **0** | **3** |
| **Total** | **~370–460** | **130** | **~100** | **37** | **~57** |

**How the columns were counted:**

- **Stated and on `main`** come from `docs/ledger.csv`: 130 notes, 103 theorems and 27 definitions, of which 37 are proved.
- **Proved, including branches** adds the 63 results marked `In progress`, since their branches report finished proofs. A few are blocked only by an audit, and branches can still fail their gates when landed, so this is an upper bound.
- **Queued** counts results that delegated packets will state:
  - **Codex, running:** 33 results from the Gomes–Ricciardi and Gomes–Üçer plans.
  - **SPEC-SOBOLEV-BV:** 10 definition notes on its unlanded branch: the torus, the cylinder and BV.
  - **Antigravity, queued:** the parts that fall in core scope, such as mollification, Kolmogorov–Riesz for $p = 1$, Kakutani's theorem and the maximal function. The other Antigravity proof batches count under the extended scope.
- **The 3 November snapshot** split the ledger by hand, giving 39 on `main`, and counted 104 proved; the ledger gives 37 and about 100. Neither total is a real change.

**Where the estimates come from:**

- **$L^p$, functional analysis and convex duality:** the existing plans, `docs/CONVEX_DUALITY_PLAN.md` and `docs/LP_INVENTORY.md`, plus 15–25 results for the Gomes–Ricciardi toolkit (`GR_VARIATIONAL_PLAN.md`, on branch `work/GR-VARIATIONAL-PLAN`).
- **Sobolev and BV:** Codex's proposals in `docs/TORUS_SOBOLEV.md`, `docs/CYLINDER_SOBOLEV.md` and `docs/BV_PLAN.md`, of which only part becomes public.
- **Papers and other foundations:** the proof graphs in `paper_registry/analysis/`.
  - Gomes–Üçer has 351 nodes, of which about 80 are general infrastructure, and about 45 public results.
  - Gomes–Ricciardi has 272 nodes, about 140 of them general, and 40 gaps.
  - Ferreira–Gomes–Üçer has 22 stated notes, plus about 20 intermediate public results.

### Extended scope

These are rougher estimates, for work the queue already touches but which is outside the core scope.

| Area | Estimated need | Stated | Queued | Refined by |
|---|---:|---:|---:|---|
| Book coverage beyond what the papers need, mainly Brezis | 60–80 | 0 | ~50 | — |
| Gomes–Pimentel–Sánchez-Morgado, both papers, with their PDE foundations: heat kernel, Fokker–Planck, adjoint method, Sobolev embeddings, Hölder spaces, Schauder | 150–220 | 0 | 0 | GPS-SUPER-PROOF-GRAPH, GPS-SUB-PROOF-GRAPH, EVANS-ADJOINT-PLAN, PARABOLIC-PLAN |
| Ferreira–Gomes–Tada, with $H^{2k}$ on a cylinder, Morrey, Rellich and Gagliardo–Nirenberg | 80–120 | 0 | 0 | FGT-PROOF-GRAPH, TORUS-EMBEDDING-PLAN |
| Standalone MFG chapters: uniqueness, finite-state, linear-quadratic, potential games | 40–70 | 0 | 0 | The matching plans |
| **Extended total** | **~330–490** | **0** | **~50** | |

The two scopes together come to roughly 700–950 results. The extended figures will move most once the proof graphs and plans above report.

### What the counts hide

- **Effort isn't spread evenly.** What's done is the textbook layer: many fairly short proofs. Most of the remaining effort is in the papers. The sibling project's proof of Ferreira–Gomes–Üçer Theorem 2 alone uses about 48,000 lines of Lean, and Theorem 3 another 43,000. **By effort, the core scope is about 10–15% done,** not 24%.
- **The middle layer is barely started.** Sobolev, BV and bounded domains hold 80–115 results. Only the definitions are underway, on SPEC-SOBOLEV-BV, and all three core papers depend on them.
- **Ferreira–Gomes–Üçer has to be restated first.** All 22 of its notes failed their 3 November audit. Task FGU-AUDIT-FIX is revising them, and a second audit follows.

### What moves the numbers next

1. **Landing the finished branches** takes `main` from about 9% to about 24% of the core scope.
2. **Landing SPEC-SOBOLEV-BV and approving its definitions** lets the cylinder results in the Gomes–Üçer plan become challenges.
3. **Approving the two Gomes–Ricciardi definitions,** the perspective function and the extended-value integral, unblocks its plan groups G5, G6 and G8–G10.
4. **The proof graphs and plans now queued** will turn the extended estimates into counts.
