# Plan: folding EllipticPDE into Lean4MFG

**Withdrawn on 17 November 2026** by the owner's decision: the library uses nothing from EllipticPDE, as a dependency or as ported code. See `NOTICE.md` and section 14 of `plan.md`. The text below is kept as the record.

**Superseded in part, 5 November 2026.** EllipticPDE will be imported as a pinned dependency through a thin interface layer, rather than ported. Section 14 of `plan.md` has the decision. The licence, credit, scope and fidelity points below still apply. The porting phases now describe which results the interface layer exposes, and in what order.

Building at our pin needs 20 changed lines in 13 files: 14 places where Mathlib now asks for a `NullMeasurableSet`, five imports that are no longer brought in transitively, and one call to `HasDerivAt.rpow_const` written out in full. With these, all 214 modules build, and no `sorry` was reported.

Written on 5 November 2026. The owner approved all four decisions below that day, and phase 0 is under way. Nothing has been ported yet.

## The source

[EllipticPDE](https://github.com/alejandro-soto-franco/EllipticPDE), by Alejandro Soto Franco, is read at commit `0ccb4cf910ea8f14c63247869d2f640203e03a4f` (28 October 2026).

- **Content.** It covers linear second-order elliptic equations in divergence form, with bounded measurable, possibly non-symmetric coefficients, a drift and a zeroth-order term, on a bounded open set in ℝ^d. It proves:
  - Gårding's inequality.
  - Existence and uniqueness, by Lax–Milgram.
  - The Fredholm alternative.
  - Spectral theory and eigenvalues.
  - Interior H², higher and C^∞ regularity.
  - Interior Hölder continuity.
  - Campanato's characterization.
  - Sobolev, Morrey and Gagliardo–Nirenberg embeddings, and Rellich–Kondrachov.
  - An extension operator for C¹ domains.
  - Weak, strong and classical maximum principles, and Hopf's lemma.
- **Size.** It has 214 Lean files and about 48,700 lines. It has no `sorry`, and its headline results are checked against the three standard axioms.
- **Toolchain.** It uses Lean and Mathlib `v4.35.0-rc3`. We use `v4.35.0`, so the API breakage should be small.
- **Packaging.** It uses the new module system, with `module`, `public import` and `@[expose]`, and narrow imports. It also has the namespace `EllipticPdes`.
- **Other files.** The repository also holds Python tooling (`verify/`, `proofsense/`, `scripts/`), a Palomar challenge and solution pair, and an axiom-audit file. None of these would be ported.

| Area | Files | Lines |
|---|---:|---:|
| Analysis: mollifiers, translation, Fréchet–Kolmogorov, interpolation, weak compactness | 15 | 2,670 |
| Sobolev: weak derivatives, H¹ graph space, W^{k,p}, W₀^{k,p} | 15 | 4,452 |
| Poincaré | 8 | 670 |
| Form: bilinear forms, divergence form, H⁻¹ | 9 | 1,925 |
| Existence and maximum principles | 13 | 4,602 |
| Fredholm | 6 | 1,159 |
| Spectrum | 16 | 3,901 |
| Embedding: Sobolev, Morrey, Gagliardo–Nirenberg, Rellich | 30 | 7,685 |
| Regularity: interior, higher, boundary tangential | 72 | 15,555 |
| Campanato | 5 | 1,070 |
| Extension | 22 | 4,980 |

## Licence

EllipticPDE is under Apache 2.0, the same licence as this project, so porting it is permitted. Every file carries this header:

> Copyright (c) 2026 Alejandro Soto Franco. All rights reserved. Released under Apache 2.0 license as described in the file LICENSE.

The repository has no `NOTICE` file. When we redistribute modified files, Apache 2.0 (section 4) requires the following:

1. **Ship a copy of the licence.** Our `LICENSE` is already Apache 2.0, so this holds.
2. **Keep the copyright and attribution notices** in every ported file.
3. **Mark each modified file** with a prominent statement that it was changed.
4. **Carry over the source's `NOTICE` file.** There isn't one, so there's nothing to carry.
5. **Don't use the author's name or the project's name to suggest endorsement** (section 6).

Apache 2.0 doesn't require the rest of this section, but it fits the project:

- **Headers.** A ported file keeps the source's copyright line, and adds a line for our modifications and both authors:

  ```lean
  /-
  Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
  Modifications copyright (c) 2026 Diogo Gomes.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Alejandro Soto Franco, Diogo Gomes
  -/
  ```

  The module docstring then names the source file and commit, and says the file was modified. `AGENTS.md` gives a single-author header, so it needs a sentence allowing this form for ported files.
- **Records.** Add one row per ported file group to `NOTICE.md`, and a line to `docs/PORTING_LOG.md`. Credit EllipticPDE in the book's front matter and in `CITATION.cff` under `references`. Its Palomar registration, `PALOMAR-2026-10-15-000012`, is a stable citation for it.
- **Plan wording.** Section 14 of `plan.md`, under "Sources", lists only sources you own or have confirmed. Adding EllipticPDE there takes your confirmation, because it is the first third-party source.

## Where it fits

PDEBase is empty, and we don't yet have Sobolev spaces on an open set Ω ⊆ ℝ^d. Section 14 of `plan.md` names that setting, but so far we only have the torus, the cylinder, the box and BV. EllipticPDE fills exactly that gap.

| EllipticPDE | Destination | Overlap with what we have |
|---|---|---|
| `Analysis/` | `AnalysisBase/Lp`, `AnalysisBase/FunctionalAnalysis` | Kolmogorov–Riesz is on `main`, so we keep ours and drop `FrechetKolmogorov.lean`, about 1,000 lines. We also have Lyapunov interpolation and weak compactness. Mollifiers and translation continuity are partly in Mathlib, so check those |
| `Sobolev/`, `Poincare/` | `AnalysisBase/Spec/Sobolev/Domain.lean` and `AnalysisBase/Sobolev/` | These are new definitions on open Ω. The torus, cylinder and box Poincaré results stay, and we add bridge lemmas only where a use appears |
| `Embedding/` | `AnalysisBase/Sobolev`, `AnalysisBase/Holder` | Queued packets C1-MORREY-POINCARE-BALL and C1-SOBOLEV-INEQUALITIES would duplicate it |
| `Extension/` | `AnalysisBase/Domains` | Overlaps queued packet LIPSCHITZ-DOMAIN-PLAN |
| `Campanato/` | `AnalysisBase/Holder` | Overlaps queued packet HOLDER-PLAN |
| `Form/`, `Fredholm/`, the abstract `GardingForm` and `Variational` | `AnalysisBase/FunctionalAnalysis` for the abstract layers; `PDEBase/Elliptic` for the operators | Lax–Milgram is Mathlib's, which EllipticPDE already uses |
| `Existence/`, `Spectrum/`, `Regularity/` | `PDEBase/Elliptic` | Overlaps queued packets ELLIPTIC-PLAN (torus) and ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE |

Of the 8 overlapping packets queued for Antigravity, none has started: ELLIPTIC-PLAN, ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE, C1-MORREY-POINCARE-BALL, C1-SOBOLEV-INEQUALITIES, SOBOLEV-PORT-PLAN, HOLDER-PLAN, LIPSCHITZ-DOMAIN-PLAN and SOBOLEV-LINES. Their priorities were set to 90 on 5 November, so they wait behind the port. Each will be rewritten as "port from EllipticPDE" or dropped, once phase 0 says what compiles.

**Why it matters for MFG.** Stationary second-order MFG needs the following, all of which EllipticPDE has in form or close to it:

- The Fokker–Planck equation in divergence form with a drift. That is EllipticPDE's `FullEllipticOp` with `b ≠ 0`, and Gårding, existence and the Fredholm alternative already allow a non-symmetric operator with a drift.
- Interior regularity.
- Maximum principles.
- Hölder estimates.

## Decisions (approved 5 November 2026)

1. **Confirm the licence approach,** and that EllipticPDE may be added to the sources in section 14 of `plan.md`.
2. **Setting.** EllipticPDE's general theory is coordinate-free, over a finite-dimensional real inner product space `E`. Section 14 puts Sobolev spaces on Ω ⊆ ℝ^d, never in an abstract setting. *I recommend* specializing to `EuclideanSpace ℝ (Fin d)`, where its coordinate statements already live. The abstract Hilbert-space layers, `GardingForm`, `Variational` and compact operators, would go to FunctionalAnalysis, as the rules allow.
3. **Scope.** *I recommend* porting by dependency closure from targets, as section 14 requires, rather than wholesale. The order is:
   1. Weak derivatives and H¹₀ on Ω.
   2. Gårding, existence and Fredholm.
   3. Interior regularity and maximum principles.
   4. Embeddings and Hölder.
   5. Spectrum.
   6. Extension and boundary regularity, last, when a target needs them.
4. **Definitions.** These go to `Spec/` with notes and audits, and are reserved for your review: the weak derivative, W^{k,p}, H¹₀ as a closure of test functions, and the elliptic coefficient structure. This is where fidelity matters, so check these:
   - `HasCompactSupport` against `tsupport ⊆ Ω`.
   - The endpoint p = ∞.
   - Measurability, since `∫` is 0 for a non-integrable function.

   About 40 headline theorems would get notes and challenges, from the two tables in EllipticPDE's README. Internal lemmas come across in bulk, with no notes.

## Phases

Each phase is one or more delegated packets.

- **Packet records.** Each packet records `source = "port: EllipticPDE/<path>@0ccb4cf"`.
- **Workers.** Codex or Antigravity do the work, within the limit of 2 Lean processes.
- **Audits.** Per the usual rule, the auditor comes from a model family that didn't write the statements.

| Phase | Packet | Content | Size |
|---|---|---|---|
| 0 | ELLIPTIC-PORT-PROBE | Compile EllipticPDE against our pin in a clone. Strip the module syntax, use `import Mathlib`, and count errors per file. Run `lean-deps` closures for each README headline. Check each `Analysis/` file against Mathlib and our `AnalysisBase`. The output is a report and a revised packet list. No code lands | Small: one build |
| 1 | ELLIPTIC-SPEC-DOMAIN | Statements only: `Spec/Sobolev/Domain.lean`, with the weak derivative on Ω, W^{1,p}, H¹₀, W^{k,p} and W₀^{k,p}, plus their notes and challenges | Medium; needs your review |
| 2 | ELLIPTIC-SOBOLEV-DOMAIN | Proofs for phase 1: completeness, the graph space, Poincaré on bounded Ω and Rellich–Kondrachov | About 5,000 lines in the source |
| 3 | ELLIPTIC-FORMS-EXISTENCE | Bilinear forms, Gårding, existence and uniqueness, and H⁻¹ | About 6,500 |
| 4 | ELLIPTIC-FREDHOLM-SPECTRUM | The abstract `GardingForm` and `Variational` layers, the Fredholm alternative, the resolvent and eigenvalues | About 5,000 |
| 5 | ELLIPTIC-MAXIMUM | Weak, strong and classical maximum principles, and Hopf | About 4,000; replaces ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE |
| 6 | ELLIPTIC-INTERIOR-REGULARITY | Difference quotients, Caccioppoli, H², higher-order and C^∞ regularity. Probably several packets | About 12,000 |
| 7 | ELLIPTIC-EMBEDDING-HOLDER | Sobolev, Morrey, Gagliardo–Nirenberg and Campanato | About 8,700; replaces the C1-* and HOLDER packets |
| 8 | ELLIPTIC-EXTENSION-BOUNDARY | The C¹ extension operator and boundary tangential regularity | About 8,500; deferred until a target needs it |

**Expected size.** Earlier ports shrank to 20–60% of their source lines once refactored onto Mathlib (see `docs/PORTING_LOG.md`). The source here is newer and already built on Mathlib, so expect less shrinkage, perhaps 60–80%. Even so, splitting files to stay under 1,000 lines and renaming namespaces is substantial work.

**Order against current priorities.** Phases 0–3 serve the stationary existence plan directly, and can follow the current GR and GU packets. Phases 0 and 1 are cheap, and would tell us whether the rest is a port or a rewrite.

## Not ported

- The Python tooling and the Palomar records.
- `AxiomAudit.lean`, which uses `#guard_msgs` and `#print axioms`. Our kernel replay and axiom gate cover the same ground, and our metaprogramming scan would reject it.
- The `Challenge.lean`/`Solution.lean` pair as code. Its Fredholm statement may still serve as a reference when we write our challenge.

## Probe result (5 November 2026)

Built unchanged against our pin, with the source's options: 95 of 214 modules compiled, and 5 failed, with 10 errors, all small API changes between `v4.35.0-rc3` and `v4.35.0`. The other modules weren't attempted, because an import failed. With our `autoImplicit = false`, 8 modules failed with 55 errors, mostly variables to declare. The module syntax compiles. Codex's analysis, with the closures of all 117 README rows and 30 proposed packets, is in `docs/ELLIPTIC_PORT_PROBE.md`. The log is in `~/WorkLocal/lean4mfg/probe/ellipticpde/`.
