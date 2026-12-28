# Lean4MFG: scaffold plan

**Status:** authoritative plan, revision 9, 2 November 2026, amended since by the dated rulings it records. It holds the rules and the order of work, not the counts: the state of the work is the generated "Current state" block of [AGENTS.md](AGENTS.md), `docs/ledger.csv` and the status edition, and dated descriptions of progress below are of their date. Revision 8 replaced the abstraction policy in section 14 and moved the torus and cylinder trial ahead of other $L^p$ work.

This revision consolidates the first draft, `book.md`, `pending_decisions.md`, and two rounds of review by Codex and Antigravity. Where documents disagree, this one wins.

| Document | What it owns |
|---|---|
| `plan.md` | All rules and the order of work |
| [book.md](book.md) | The book's parts and chapter map |
| [pending_decisions.md](pending_decisions.md) | What still needs your decision, and the earlier analysis. Not part of the public release |
| [codex_comments.md](docs/history/codex_comments.md), [antigravity_comments.md](docs/history/antigravity_comments.md) | The first round of reviews, as a record. Not part of the public release |

Lean4MFG replaces LeanForMFG, which will be retired, and the `MFGKnowledgeBase` vault, which will also be retired. Their designs are reference material, not constraints.

## 1. Goals

Lean4MFG is a machine-checked library for the mathematics of mean-field games (MFGs), including the general analysis and PDE theory beneath it and the results of specific papers. It should be possible to read the library without knowing Lean, and to ask of any result: what does it say, what does it depend on, and has it been proved?

### Requirements

1. **Self-contained.** Mathlib and TauCeti (section 14) are the only Lean code the library imports. Each is reached only through a thin interface layer in this library, so statements, notes and the book never name it directly. Scott Armstrong's repositories may be adapted into the library with attribution (section 14). Nothing comes from EllipticPDE. Changed on 5 November 2026 to admit EllipticPDE, on 8 November 2026 to admit TauCeti and vendored sources, and on 17 November 2026 to drop EllipticPDE and vendoring (section 14); until 5 November Mathlib was the only one.
2. **One organization.** The book, vault, challenges and Lean code share one structure of five parts: analysis foundations, PDE foundations, numerical-analysis foundations, foundational MFG results, and formalized papers.
3. **Navigable.** Each top-level result or definition has an Obsidian note with a natural-language statement, links to the notes for its definitions, and its status. Top-level results also have independent challenge files.
4. **Designed agent roles,** covering documentation, accurate transcription, formalization, dividing work, coherence between levels, and literature.
5. **Several AI systems working together.** Codex, Antigravity and possibly others formalize or consult alongside Claude, so communication between systems is critical.
6. **$L^p$ theory first.** The first mathematics is a port of $L^p$ theory for the torus, subsets of $\mathbb{R}^d$, and $\mathbb{R}^d$.
7. **A paper database** recording papers and their formalization status.
8. **A book of results,** in LaTeX and PDF, containing only human-language definitions and theorems. Unproved results go in a separate watermarked edition, labelled proved, in progress, queued or false.
9. **A canonical place in this project** for bibliographic keys, papers and books.

### Principles

- **A green build isn't enough.** Lean shows that a proof establishes what is written, not that what is written is what was meant. In StationaryMFG, restricted statements were accepted by Comparator, and only a later fidelity review found the problem. So statements get their own review.
- **Compute facts rather than maintain them.** Proof status, formal statements and Lean dependencies are generated, so they can't drift from the code.
- **One owner per fact.** Lean owns formal statements, notes own meaning and fidelity, and the bibliography owns citation data.
- **Distinct facts have distinct invalidation rules.** A checked proof, an approved statement, a work claim and an independent replay are separate things (section 3).
- **Don't depend on one vendor.** Coordination runs on plain files and Git.
- **Build the smallest complete example first.** Correctness gates came first, and automation now follows real need (section 12).
- **Mathlib first.** Use Mathlib whenever possible: its definitions, its theorems and its API. Local code exists only for what Mathlib doesn't have, and is retired when Mathlib gains it (sections 12 and 14).
- **Reuse before writing.** Lean checks reused proofs, so existing code is used whenever possible. Standard libraries, Mathlib and TauCeti, are depended on and never ported. Other sources are adapted into this library with attribution (section 14), which is the last resort, for code that can't be reached through a dependency. Only headline statements and the definitions they depend on need review (section 14).
- **Concrete statements for PDE.** Results read as a PDE reader expects, on domains in $\mathbb{R}^d$. Abstraction is a tool, not a goal (section 14).

### Out of scope for now

- Porting library mathematics, which starts after the first complete example.
- Choosing the MFG capstones and their order. One statement is chosen as an interface test (section 14), and that's all.
- Carrying out the retirement of LeanForMFG and the vault (section 17).

## 2. Repository layout

The directories marked ✓ exist now. The others are created when first needed.

```
Lean4MFG/
├── lakefile.toml, lake-manifest.json, lean-toolchain
├── README.md, AGENTS.md, LICENSE, NOTICE.md, CITATION.cff
│
├── lean/ ✓                  The library's code
│   ├── AnalysisBase/ ✓      Part IA
│   ├── PDEBase/ ✓           Part IB
│   ├── NumericsBase/ ✓      Part IC
│   └── MFG/ ✓               Part II
├── Challenges/ ✓            Independent target statements, same four folders
├── examples/ ✓              Part III: one package for each paper
│   └── <Slug>/ ✓            Its own lakefile, with `lean/Papers/<Slug>/` and `Challenges/Papers/<Slug>/`
├── vault/ ✓                 The Obsidian vault, all five parts, with `Papers/<Slug>/`
└── book/ ✓                  Book structure and output, all five parts
│
├── bibliography/ ✓          Citation keys and data
├── literature/              Paper and book files, ignored by Git
├── paper_registry/          Formalization status, one file per paper
├── reviews/                 Approval records and written comparisons, one set per note
├── refutations/             Records of statements shown to be false
├── tasks/, comms/           Coordination between agents
├── agents/roles/            Role definitions, independent of vendor
├── delegated/               Self-contained tasks for other systems
├── tools/, tests/           Tooling and its tests
└── docs/                    Design decisions, audits, and `ledger.csv`
```

### One structure at four levels

Every part and chapter has the same folder name at each level. `book/structure.toml` is the single list of parts and chapters, and a gate checks the folders against it. The logical structure is the same for every part. Only Part III's physical place differs: a paper's Lean and challenges are in its package, `examples/<Slug>/`, under the same `lean/Papers/<Slug>/` and `Challenges/Papers/<Slug>/`, while its notes and book chapter stay in the one vault and the one book. The tools find every file through one project map, in `tools/project.py`, so nothing else knows where a module lives.

| Level | Example path | Holds |
|---|---|---|
| Lean | `lean/AnalysisBase/Lp/Clarkson.lean` | Proofs |
| Challenge | `Challenges/AnalysisBase/Lp/Clarkson.lean` | Target statements |
| Vault | `vault/AnalysisBase/Lp/Clarkson-First-Inequality.md` | One note per result |
| Book | `book/AnalysisBase/Lp/Clarkson-First-Inequality.tex` | LaTeX generated from that note |

- **Parts and chapters match exactly.**
- **Lean and challenge files** have the same name.
- **Notes and book fragments** match each other, one per result. A Lean file can hold several results, so each note records its declaration and challenge.
- **Support folders** sit outside the mirrored structure:
  - `lean/<Library>/Spec/` and `lean/<Library>/Interface/`
  - `vault/_literature/`, `vault/_templates/`, `vault/_proofs/` and `vault/Notation.md`
  - `book/structure.toml`, `book/_template/` and `book/_build/`
- **Sort order.** Folders sort alphabetically, not in book order, so a generated contents page at the top of the vault gives the parts in order.
- **Case collisions.** A gate rejects any two paths that match after case folding, because this disk is case-insensitive. So the paper database is `paper_registry/`, not `papers/`.

### Lean libraries

Each of Parts IA, IB, IC and II is one `lean_lib` with `srcDir = "lean"`, so modules are named `AnalysisBase.Lp.Clarkson` with no `lean.` prefix. `Challenges` is one more, with its folder at the top level so that its modules stay distinct from their solutions, such as `Challenges.AnalysisBase.Lp.Clarkson`. Explicit `globs` cover every module, since Lake otherwise builds only what its roots reach. A deliberately unimported broken module is part of the acceptance test.

Keeping `AnalysisBase` and `PDEBase` separate lets the analysis be reused without PDE material, and contributed to Mathlib more easily. `NumericsBase` is a layer above `PDEBase`, not beside it, because an error estimate compares a discrete solution with the solution of the continuous problem (decided by the owner on 21 November 2026).

### Paper packages

Decided by the owner on 10 November 2026. Each paper is an independently buildable Lake package, `examples/<Slug>/`, developed in this repository beside the library. It is the unit that is published, and it tests whether the library provides what an application needs.

- **What it holds.** `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`; `lean/Papers/<Slug>/`, with the paper's own `Spec/` and its proofs; `Challenges/Papers/<Slug>/`, with its target statements and their configurations; and a `README.md` with what a submission still lacks. Module names keep the form `Papers.<Slug>.…`, so notes, tasks and reviews don't change when a paper moves.
- **How it's tied to the library.** It requires the library by the path `../..`, and nothing else. It sets `packagesDir = "../../.lake/packages"`, so it uses the library's pinned Mathlib and TauCeti and has no copy of its own. Its manifest and toolchain are derived from the library's by `python3 tools/mfg.py sync-packages`, and a gate refuses a package whose pins have drifted.
- **Three rules.** The library never imports a paper, and papers never import one another. When a paper needs reusable mathematics, that result goes into the library. Every change to the library is checked against the paper packages, since `mfg.py check` builds each of them after the library.
- **The statement stands alone.** A paper's challenge states its own definitions and imports Mathlib and TauCeti only: never the library, and never a module of its own paper. So the statement can be read and checked without Lean4MFG, and it is the file a registry receives. A gate checks this on the import graph. The paper's `Spec/` is an identical copy of those definitions, in the challenge's namespace, for the proofs to use; the challenge checker requires the two to agree. Design the paper's statement first, in upstream mathematical objects where possible, and prove in the solution that it agrees with the library's own definitions.
- **The form of a paper's challenge.** Decided by the owner on 11 November 2026, from the challenge of the stationary paper as submitted to the Palomar Registry (`https://github.com/dlcvag/StationaryMFG-Palomar`, commit `580ce02`), which `examples/FerreiraGomesUcer2025/` holds verbatim. Every paper's challenge follows it:
  - **One file,** with the definitions first and the target theorems last, each with `sorry`, and a short docstring on each definition saying what a reader could get wrong.
  - **Bare functions and Mathlib objects.** Functions on coordinate space, `MemLp` on a restricted measure, `dotProduct`, `HasFDerivAt`. No quotient spaces and no project types.
  - **Bundled hypotheses.** Each assumption of the paper is one structure, holding its constants and their ranges as fields, so a theorem takes one argument for each named assumption. Shared assumptions appear once, and others extend them.
  - **One regularity predicate** for the conclusion, in place of a list of conjuncts, with the weak gradient returned as a witness.
  - **No vacuous integrals.** Lean's integral of a function that isn't integrable is 0, so an integral identity or inequality alone could hold vacuously. Where the regularity stated beside a definition doesn't make its integrand integrable, the definition requires integrability itself, as the stationary paper's weak solution does for every test pair. Where the theorem's regularity does make it integrable, the definition may state the integral alone, and the paper proves that integrability as a required item of its inventory. The stationary paper's submission does so in its `Integrability.lean`.
  - **The solution proves equivalences.** Where the proofs use other definitions, the solution proves that the challenge's definitions are equivalent to them, and converts the bundled hypotheses both ways.
  - **Stated divergences.** The package's `formalization.yaml` lists every way the statement differs from the paper: the dimension, the model of the torus, norms, measurability, and representatives.
  A challenge adopted verbatim from a submission keeps that submission's header, namespace and names, which is the one exception to a namespace matching its path. Its `module` header, `public import Mathlib` and `@[expose] public section` are the registry's form, and compile unchanged here.
- **One vault and one book.** Notes stay in `vault/Papers/<Slug>/` and link to the shared foundation notes, each of which has one canonical text. `python3 tools/mfg.py book --paper <Slug>` prints the paper's own volume, with every shared definition and result it uses. The main book and the status edition print all papers, as before.
- **Publication.** A paper is submitted from its package's folder at an exact commit. The Palomar Registry's rules, read on 10 November 2026, ask for more than this layout gives: its Challenge may import no file of the submission itself, so the paper's `Spec/` must be written into one challenge file; every Lean file in the repository must use the `module` header; and each submission needs a `formalization.yaml`. Each package's `README.md` lists what its paper still lacks. Check the registry's current rules before a submission, since they change.

### Import rules

A gate checks these on the actual import graph, for every module.

| Module | May import |
|---|---|
| `AnalysisBase` | Mathlib, itself |
| `PDEBase` | `AnalysisBase`, Mathlib, itself |
| `NumericsBase` | `PDEBase`, `AnalysisBase`, Mathlib, itself |
| `MFG` | `NumericsBase`, `PDEBase`, `AnalysisBase`, Mathlib, itself |
| `Papers/<Slug>`, in its package | `MFG`, `NumericsBase`, `PDEBase`, `AnalysisBase`, Mathlib, itself, but no other paper |
| `Challenges` | Mathlib, `Spec/`, `Interface/` |
| `Challenges.Papers.<Slug>` | Mathlib and TauCeti only: never the library, and never its own paper's modules |

- **Layering is by part.** Within a library, chapters form an acyclic graph rather than a line, because Lean only requires modules to be acyclic. Benamou–Brenier, for example, belongs in `PDEBase`, so `AnalysisBase` never needs PDE material.
- **Challenges never reach their own proof.** The transitive imports of a challenge must exclude its solution module. Production code may never import `Challenges`, even transitively. Files are never allowed to import both, since they declare the same names.
- **Challenges are exempt** from the `sorry` scan and the axiom gate, which apply to all of `lean/`.

### `Spec/` and `Interface/`

Mathlib-style structures carry real proofs: a `NormedAddCommGroup` on a Sobolev space contains the triangle inequality. Stating a theorem may therefore need proved results.

- **`lean/<Library>/Spec/<Chapter>/`** holds the definitions statements need, and is the small layer you review. A lemma is allowed there only if a definition needs it in order to elaborate.
- **`lean/<Library>/Interface/<Chapter>.lean`** re-exports proved modules that statements may use, such as the instances on a space, so the permitted surface stays visible and reviewable.
- **Prerequisites within a library must be acyclic.** A challenge in `AnalysisBase` may import an `AnalysisBase` interface, provided that interface's transitive imports don't contain the challenge's solution.
- **Order of work.** A statement about a new space can't be drafted until that space's instances are proved. Otherwise, statements can be drafted in any order.

### Paper identifiers

Bibliography keys and Lean module names are different things, because 72 of the 1,228 existing keys aren't valid plain Lean identifiers, and 31 of them contain `/` or `:`.

- Each paper has a **slug** matching `[A-Z][A-Za-z0-9]*`, unique after case folding, such as `FerreiraGomesUcer2025`. It's used for the folder at all four levels and for `paper_registry/<Slug>.toml`.
- The **citekey** is stored in the registry and never appears in a path.
- Slugs don't change. Existing keys stay as they are.

### Note identifiers

A note's file name, without extension, is its identifier. It's unique across `vault/` after case folding, and the book's LaTeX label is derived from it.

Renaming a note is rare: `mfg.py move` keeps the old name in the note's `aliases`, and updates links. Theorem numbers come from LaTeX and may change between editions, so stored references use identifiers.

### Moving a result

Promotion touches all four levels, so `mfg.py move` does it as one operation. It moves the note, the Lean declaration and the challenge together, keeps the note identifier, and leaves a deprecated Lean alias where needed. An approval carries over if the elaborated statement and its definitions are unchanged, because the fingerprint covers meaning rather than the declaration's name. An independent replay doesn't carry over.

### Lean conventions

- Mathlib style and naming, with lines up to 100 columns.
- A copyright header and module docstring in each file, and a docstring on each definition and main theorem.
- **`import Mathlib` for now.** Differing imports can make statements elaborate differently, and each catch costs a false failure. In one test here, it took 32 s with a 0.88 GB peak footprint, against 5.5 s and 0.42 GB for one narrow import. Measure again under real concurrent load, and review at the $L^p$ milestone. Files going upstream are narrowed with `lake exe shake`.
- **Results are stated in the concrete setting** described in section 14, not the most general one.
- `EuclideanSpace ℝ (Fin d)` as the ambient space, since Mathlib's gradient and Laplacian need an inner product.
- Files under about 1,000 lines.
- **Mathlib first.** Search Mathlib before defining or proving anything, using `exact?`, `apply?` and a search of its source, and prefer its definitions over new ones.
- New definitions come with useful behaviour examples, and with non-vacuity evidence where applicable. Not every definition needs to be inhabited, since empty objects can be legitimate.
- Target theorems copy the challenge's signature, and avoid file-level universe `variable` blocks, because universe parameter order affects the comparison.

### Machine setup

| Item | Rule |
|---|---|
| Main checkout | Stays in Dropbox, to sync `vault/` and `literature/`, with `.git` and `.lake` excluded before the first build |
| Agent worktrees | Outside Dropbox, such as `~/WorkLocal/lean4mfg/worktrees/` |
| Shared Mathlib | One read-only store per Lean and Mathlib pin, outside Dropbox, built once. Upgrades create a new store, so they never alter one in use |
| Exclusions | `mfg.py doctor` checks them, because a deleted and recreated folder loses its exclusion |
| Tool paths | `mfg.py` adds the `elan` and TeX folders to `PATH` itself |
| Mathlib pin | v4.35.0, the latest stable tag at this date. v4.36.0 exists only as a release candidate. Only the Mathlib-upgrade task changes it |
| GitHub | A new repository, private until the first complete example passes |

## 3. Status facts

One ladder can't describe a proved theorem whose wording awaits review. So these are stored separately, and everything displayed is computed from them.

| Fact | Values | Lapses when |
|---|---|---|
| **Formal evidence** | no statement, stated, proof checked, refutation checked | The check no longer passes |
| **Origin** | local, Mathlib, external repository | n/a |
| **Fidelity review** | pending, approved, stale | The fingerprint changes |
| **Work state** | unclaimed, claimed, blocked, complete | The lease lapses, or the work lands |
| **Independent replay** | absent, passed, stale | The proof, its dependency closure, the toolchain or the checker changes |

Having both a checked proof and a checked refutation is a hard error, not a matter of display.

### Fingerprints

An approval stores a fingerprint of exactly what was reviewed.

**A theorem's fingerprint** covers:
- the elaborated statement, including universe parameters, implicit hypotheses and binder annotations, but not binder names or metadata, which don't affect meaning
- the elaborated meaning of the definitions it depends on, each kept with its name, so that swapping two definitions' bodies is seen
- the Lean and Mathlib pins
- the note's Statement section, and shared macros affecting how it prints
- for a paper's theorem, the source version and recorded correspondence
- any claim that it restates a Mathlib theorem, since that claim waives your review

**A definition's fingerprint** covers its elaborated definition, its note's Statement section and the pins.

**The English wording of a definition is not in the fingerprints of theorems that use it.** Otherwise, fixing a typo in one foundational note would send a whole chapter back to you. Instead, that definition's own approval lapses, and the book withholds dependent theorems until that one note is approved again.

**A Mathlib upgrade makes all approvals stale.** This is deliberately conservative. The tool shows whether each elaborated statement and definition closure actually changed, so those that didn't can be re-approved together as one batch.

**Replacing a proof** leaves the review valid, because the statement hasn't changed. It does invalidate any Comparator receipt, which is tied to the proof artifact, its closure, the toolchain and the checker version.

**An audit names what it reviewed.** The auditor reads the fingerprint before reviewing, and passes it to `mfg.py audit`. A fingerprint that no longer matches is refused, so a verdict on one version can't attach to another. The record also stores the commit reviewed.

**Signed approvals** are deferred. The fingerprint has to be right first. Signing with a protected SSH key can be added later, without changing the design.

### Labels in the status edition

| Label | Rule |
|---|---|
| **False** | A refutation is checked or approved (section 11) |
| **Proved** | A proof is checked locally, or the result is in Mathlib. If the wording isn't currently approved, it adds "wording under review" |
| **In progress** | An active claim |
| **Queued** | An open task with no active claim, including blocked tasks and lapsed claims |

A note with no task and no proof isn't in either edition. A task is never required for a result that's already proved, such as one in Mathlib.

### Admission to the book of results

A theorem enters only if all of these hold:

1. Its proof is checked, or it's in Mathlib.
2. Its fidelity review is approved for the current fingerprint.
3. The definition notes needed to read it are approved.
4. There's no refutation or contradiction on record.

Mathlib notes get the same prose review, because Mathlib verifies its own formal declaration, not a new account of it.

## 4. Verification gates

The gates' design comes from LeanForMFG, and the code will be rewritten, because several defects were found (section 12).

| Gate | What it catches |
|---|---|
| Source scan | Run before anything is compiled, since compiling runs any metaprogram. With comments and strings masked, nested ones included: `sorry` and the other escapes in `lean/`, and in `lean/` and `Challenges/` metaprogramming, meaning `run_cmd`, `elab`, `macro`, `syntax`, `declare_…`, `initialize`, `#eval`, `addDecl`, any mention of `Lean`, metaprogramming attributes, notation that isn't `local`, and any `set_option` outside a short list known to be safe, which excludes `debug.` options |
| `lake build` of all five libraries | Anything that doesn't compile, including unimported modules |
| Environment check | `sorry`, non-standard axioms, `unsafe`, `extern`, `implemented_by`, `native_decide` and `csimp`-style escapes, on all declarations in `lean/`, read from elaborated terms |
| Kernel replay | A declaration in a compiled file that the kernel never checked, as with `set_option debug.skipKernelTC true` and `addDecl`, which `#print axioms`, the environment check and the challenge check all trust. `lake exe check_replay` sends every declaration of every production module back through the kernel, with the toolchain's `Lean.Kernel.Environment.replay`, as `leanchecker` does. Mathlib is loaded once and trusted, not replayed. If the checker can't run, the gate fails |
| Challenge check | A proof whose statement or dependencies differ from its challenge. It compares declaration kinds and all inductive, constructor, recursor, structure and definition data |
| Target list check | Empty or duplicate target lists. The challenge, note and checker result must agree. No per-file config can widen the axiom policy |
| Import and dependency gate | Broken layering, a challenge reaching its own solution, or a new direct Lean dependency. An import's root must be Mathlib, a package Mathlib depends on (Batteries, Aesop, Qq, ProofWidgets, Plausible, ImportGraph, LeanSearchClient, Cli), a project library, or TauCeti or `Vendor`, which only `Spec/` and `Interface/` modules may import, from a fixed list in `tools/mfg.py`, and never `Lean`. The direct dependencies must be Mathlib and, optionally, TauCeti, each from its own repository and pinned. A challenge imports only Mathlib, `Spec/` and `Interface/`. Imports are read after masking comments |
| Trusted-layer guard | Edits to `Spec/`, `Interface/` or a challenge without a logged reason in `docs/SPEC_CHANGES.md` |
| Refutation check | A `false` record that lacks a matching Lean negation or your approved counterexample |
| Coherence gate | Mismatches between levels, by kind of item (below) |

**Challenge files.** Each top-level target has a challenge with `sorry`, importing only `Mathlib`, `Spec/` and `Interface/`. A JSON file beside it uses the format of `lake comparator`.

```json
{
  "challenge_module": "Challenges.AnalysisBase.Lp.Clarkson",
  "solution_module": "AnalysisBase.Lp.Clarkson",
  "theorem_names": ["AnalysisBase.Lp.clarkson_first"],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
}
```

**The checker loads challenge and solution in separate environments,** since they declare the same names.

**What a landing replays.** Every production declaration, when its module's compiled bytes or those of anything it imports are new, and all of them at each full replay: nightly, before each release, and in a landing when the last full replay is older than 48 hours or 30 landings (decided by the owner on 4 December 2026; section 12 says how). `mfg.py check` always replays everything.

**Why replay is separate from `leanchecker`.** `leanchecker` loads Mathlib once for each module, and replays all modules at once. On this machine that took 37 seconds for one module, and was killed for lack of memory, at 8.5 GB, on all 27. `check_replay` loads Mathlib once, and replays the project's 448 declarations in 10 seconds. It refuses a name declared in two modules, or in a module and an import, since a declaration could otherwise be replayed against another module's definition.

**The source scan is a first line, not the defence.** It reads text, so it can't be complete. What a metaprogram does is caught by the environment check and kernel replay, and the scan's job is to stop such code from being compiled at all. Its list of safe options and import roots is in `tools/mfg.py`, which a proof branch can't change. `set_option quotPrecheck false in local notation` is allowed, for shorthand, since notation only abbreviates terms that are then elaborated and checked like any other.

**Comparator** adds replay by independent checkers, but needs Linux and bubblewrap, so it runs periodically rather than on each landing. A result is replay-verified only with a current receipt.

### The coherence gate

`mfg.py coherence` runs on every landing, so it must accept work at every stage. Requirements therefore depend on the kind of item.

| Kind | Must have | Doesn't need |
|---|---|---|
| **Planned target** | Note, task | Lean, challenge |
| **Stated target** | Note, challenge, task, target list | Solution |
| **Proved result** | Note, challenge, solution, passing check | An open task |
| **Refuted statement** | Note, refutation record | Solution |
| **Local definition** | Note, declaration in `Spec/`, behaviour evidence | Challenge |
| **Upstream result or definition** | Note naming the package and declaration, which exists at the pin, in Mathlib, TauCeti or `Vendor` | Local Lean, challenge, task |
| **Literature note** | Citekey, source metadata | Any Lean. Never printed in the book |
| **Chapter introduction** | An entry in `structure.toml` | Any Lean. Printed unlabelled |
| **Paper inventory item** | A resolving note or an explicit "not yet stated" | Lean, until stated |

**Across all kinds, it also checks:**

- Paths agree with `structure.toml` at all four levels.
- Printed text matches the current note.
- The status shown agrees everywhere.
- Note links cover real statement dependencies.
- Each citekey resolves in the bibliography, and each slug in the registry.
- Nothing is orphaned.

**The ledger.** `docs/ledger.csv` has one row per note, giving its type, title, part, chapter, origin, Lean declaration and module, challenge, paths, formal evidence, check result, review, work state, label, and whether it's in each edition, along with any problems. `tools/coherence.py` generates it from the compiled Lean, the notes and the task and review files. It's never edited by hand, and the gate fails if it's out of date.

**CI.** Gates run locally before landing, and CI is a backstop. CI never commits to `main`. It publishes status pages and PDFs as artifacts tied to a commit, and rebuilds on every input affecting them, including definitions, pins, reviews, inventories, `structure.toml` and converter code.

## 5. The vault

`vault/` is the only Obsidian vault, opened directly. Shared settings such as graph colours by status can be committed. It has one note per top-level result or definition, written for a mathematician who doesn't read Lean.

"Top-level" means anything that appears in a challenge or `Spec/`, or that a paper's inventory names. Internal lemmas don't need a note, a challenge or a task.

### Notes

Front matter lines have the form `key: <JSON value>`. This is valid YAML that Obsidian reads, and can be parsed by Python's standard library, with a gate rejecting anything outside this grammar.

```markdown
---
type: "theorem"
title: "Clarkson's first inequality"
summary: "One line, in plain words."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.clarkson_first"]
challenge: "Challenges.AnalysisBase.Lp.Clarkson"
task: "LP-CLARKSON-1"
sources: ["<citekey>"]
authored_by: "claude"
---

## Statement
Natural language, every hypothesis, with [[links]] to definition notes.

## Why it matters
What depends on this.

## Proof idea
The route and the pitfalls.

## Fidelity
Every difference between source, note and Lean. Say so if there is none.

<!-- generated:start -->
## Formal status
Label, review state, Lean statement, link to the challenge.

## Lean dependencies
Links to the notes this declaration depends on.
<!-- generated:end -->
```

| Part of a note | Owner |
|---|---|
| Statement, meaning, proof idea, fidelity, sources | Written by hand |
| Formal statement, status, review state, Lean dependencies | Generated |

**The Statement describes the result as formalized.** If Lean proves a restricted case of a source's theorem, the Statement is that restricted case, and the Fidelity section records how it differs. The book prints no fidelity section, so a restriction recorded only there would be invisible.

### The dependency graph

An exporter walks each declaration's dependencies in the compiled environment, and records two sets:

- **Statement dependencies:** constants in the type. These are what a reader needs.
- **Proof dependencies:** constants only in the value. These are kept for audit.

Traversal stops at note and Mathlib boundaries, so tactic internals don't create false edges. The generated section links both sets, and a gate fails if a statement dependency with a note isn't linked. Status is also written as a tag such as `#status/proved`, so Obsidian can colour the graph.

### Entry pages

Planned, and not built: contents in book order, an index by topic, one page per paper, and unproved targets. The vault holds no queue of reviews: until 13 December 2026 `refresh` wrote one, `vault/_generated/Review-Queue.md`, which linked every pending note and cluttered Obsidian's graph, and `refresh` now deletes a leftover copy. The same list is in `mfg.py review`, `attention` and the dashboard.

### Proof pages

Every theorem whose Lean proof is checked has a proof page, `vault/_proofs/<library>/<chapter>/<Note-ID>.proof.md`, which its note's generated section links, and which links back to the note and to everything the proof uses, so that Obsidian's back-links show where each note is used. Keep the folder out of the graph view with a filter such as `-path:_proofs`. A page is one of two kinds:

- **A proof record,** with no prose, which the tools write whole from the export: the Lean declarations and their modules, the notes its statement needs and the notes only its proof needs, as links, the theorems of the book the proof uses, and, by area, the theorems of Mathlib and TauCeti that the proof and its helpers use directly, with a count of the other outside declarations they use (definitions, instances, Lean's core and the lemmas of tactics). Nobody edits it. On main, `refresh`, which every landing and every recording command runs, writes a record for each newly proved theorem, rewrites those whose export changed, and deletes those whose theorem no longer has a checked proof, and the record commit takes them. On any other branch `refresh` leaves the records alone, since the landing writes them, and `refresh-branch` resolves a conflict between records with main's side, main's deletion included. `proofs --write` writes them only from a current export. A record is not an unfinished written proof: no check reports one.
- **A written proof,** a page with `authored_by` in its front matter, a `.proof.json` beside it, or any text outside its front matter and generated part: a self-contained proof in prose that follows the Lean proof, begun with `mfg.py proofs --new <note>`, which replaces the record. Its generated part restates each prerequisite in full, and the tools check its prose against the export (`tools/proofs.py`). Written proofs alone go into `book_of_proofs.pdf`, and each has a `.proof.json` beside it. A theorem with a written proof anywhere under `vault/_proofs/` gets no record, and `proofs` reports a written proof that isn't at its note's path, as after the note moved chapter.

- **A lemma page,** `vault/_proofs/_lemmas/<library>/<chapter>/<Id>.lemma.md`: a lemma proved once, in prose, for helpers that several proofs reach (helpers being the project's Lean declarations with no note), begun with `mfg.py proofs --new-lemma <helper>...`. A written proof that reaches a helper a page covers cites the page, `[[<Id>.lemma]]`, and needn't prove that helper or what it reaches, which the page covers in turn, by other pages or as routine. The exporter writes a record of each helper (its signature, digest and what it uses), which the tools check each page against, and each page has a `.lemma.json` beside it. The book of proofs prints a chapter's lemma pages before its proofs. A helper is routine, listed in `routine` and not proved, only when a reader sees at a glance that its statement is true and its proof is one step: a rewrite, an unfolding, a coercion or a `simp` lemma.

`mfg.py proofs` checks the written proofs and lemma pages and says how many proof records are out of date, and `proofs --write` rewrites both.

### Editing in Obsidian

Editing a note changes the main checkout directly, so `mfg.py sync` handles it:

- It commits your edits through the same path as any other change, so editing a Statement cancels its approval.
- It stops on a conflict between your edit and an agent's, and overwrites neither.
- It refuses to pull over uncommitted edits.

## 6. Tasks and landing

**One task per top-level target,** with an optional `group` field for related tasks. Approval records are per note.

```toml
id = "LP-CLARKSON-1"
title = "Clarkson's first inequality"
part = "AnalysisBase"
chapter = "Lp"
group = "LP-UNIFORM-CONVEXITY"
stage = "statement"       # statement | review | proof | done
status = "open"           # open | claimed | blocked | done | refuted
review = "agent"          # agent | human
attempts = 0              # survives release and reclaim
claim_id = ""
owner_system = ""
owner_worker = ""
claimed_at = ""
note = "Clarkson-First-Inequality"
challenge = ""
module = "AnalysisBase.Lp.Clarkson"
paper = ""
depends_on = []
source = "port: LpSpaces/Clarkson.lean"
notes = ""
```

Tasks are created when a target needs them, and LeanForMFG's 103-task list isn't carried over.

| Stage | Who | Output | Then |
|---|---|---|---|
| `statement` | Specifier | Note, any `Spec/` definitions, challenge | Moves to `review` |
| `review` | Fidelity auditor, and you where required before proof (section 7) | Approval with fingerprint | Moves to `proof` |
| `proof` | Formalizer | Proof, and an updated proof idea and fidelity section | Done |

```bash
python3 tools/mfg.py next
python3 tools/mfg.py claim LP-CLARKSON-1 --worker codex-1
python3 tools/mfg.py land LP-CLARKSON-1 --token <claim_id>
python3 tools/mfg.py release LP-CLARKSON-1 --token <claim_id> --note "Needs X; Y fails because Z"
```

`approve`, `review`, `audit`, `refute`, `claim`, `release` and `complete` update everything generated themselves. `mfg.py refresh` does the same after an edit by hand. `audit`, `approve`, `review` and `refute` also commit their records locally. No tool pushes: the owner pushes `main` to GitHub.

Each networked workflow is one `python3 tools/mfg.py <subcommand>` call, so one narrow permission covers it in sandboxed systems.

### Transaction rules

1. **One snapshot per attempt.** Each retry revalidates ownership, stage, dependencies, approvals and refutations against one newly fetched commit.
2. **Unique claims.** Every claim has a `claim_id` and a worker identity. `codex` names a system, not a worker. The model family is recorded separately for review rules.
3. **Tokens.** Heartbeat, release and landing require the current token, so a worker whose lease expired can't resume.
4. **The tested tree is the pushed tree.** The task transition and generated note sections are prepared before the final checks.
5. **Fast-forward only.** No force-pushing, and no pushing to `main` except through `mfg.py`.

### Traffic on `main`

Claims and messages also advance `main`, and any advance restarts a landing, so long builds could starve.

- `land` reuses a Lean build when a hash of the Lean inputs is unchanged. It always reruns the task, review and refutation checks on the final tree.
- There's no commit for heartbeats unless a lease is about to expire.
- Landing throughput is measured. A separate coordination branch is added only if landings actually starve.

### Contracts

Solving a challenge means proving the same name with the identical statement. Never add a hypothesis, weaken a conclusion or change a definition to make a proof work. If a statement seems false or misformalized, report it with the counterexample through the process in section 11, and don't route around it.

## 7. Agent roles

Roles are defined once, in `agents/roles/*.md`. A script generates adapters such as `.claude/agents/` and, once confirmed by testing, `.agents/skills/`. `AGENTS.md` is the shared entry point. Each role states its purpose, inputs, outputs, what it may write, what it must never do, and its definition of done.

| Role | Purpose | Produces | May not |
|---|---|---|---|
| **Planner** | Divide a theorem or paper into pieces | Dependency map, tasks | Write proofs |
| **Mathlib scout** | Establish what exists, with actual hypotheses | Classification of each item as in Mathlib, port, generalize or drop | Write library code |
| **Specifier** | Express the mathematics in English and Lean | Notes, `Spec/` definitions, challenges, behaviour evidence | Prove the targets |
| **Fidelity auditor** | Try to break the claim that a statement says what's meant | Written comparison and verdict | Edit what they audit, or audit their own statements |
| **Formalizer** | Prove and port results | Proofs, provenance, updated proof idea | Change a statement without a logged reason |
| **Maintainer** | Keep the system healthy | Upgrades, refactors, moves, paper records, chapter order and introductions | Change a statement's meaning silently |
| **Coherence auditor** | Check that the levels fit together | Findings and proposed tasks | Edit anything it audits |
| **Literature scout** | Find and index literature | Candidates, retrieved files, reading notes, proposed bibliography entries | Edit Lean, challenges or the canonical bibliography |

Consultation is a mode rather than a role: any system can be asked a scoped question. Any system may take any role, within the rules below. The Specifier can be split into note author and transcriber if documentation quality suffers.

### Fidelity audit

An audit is a written comparison. It's done in this order, and records:

- **Premises first.** Before reading the Lean, the auditor writes down from the source what's assumed and how each variable is quantified, including the source's standing assumptions and conventions. Reading the Lean first makes its hypotheses look natural.
- **A table of binders.** One row for every binder and hypothesis, including each field of any structure or bundle the project defines and the statement uses, since a hypothesis hidden in a structure is easy to miss. Its header has the cells `Binder or hypothesis` and `Classification`, and each row is classified as one of:

  | Class | Meaning |
  |---|---|
  | `source` | Stated in the source |
  | `standing` | A standing assumption or convention of the source |
  | `typing` | Needed only so that the Lean typechecks |
  | `ruled` | A recorded ruling: the row points to `docs/SPEC_CHANGES.md`, a person's recorded decision, or section 14 of this plan for a generalization of the source's setting that section allows. The last needs the auditor's own proof sketch in the comparison that the general statement is true (decided 3 November 2026) |
  | `excess` | None of these |

  Any `excess` row fails the audit, and there's no pass without the table. `mfg.py audit`, and so `audit-collect`, refuses a comparison without it, or with an `excess` row, a row of another class, or a ruling that doesn't say where it is. Audits recorded before this rule keep their standing.
- **For a definition,** separate verdicts on its body; its carrier or type; whether it's well defined independently of representatives; whether it characterizes what the source means, rather than merely being consistent with it; and whether it depends on an arbitrary choice.
- **For a theorem,** which constants and witnesses the conclusion may depend on, and whether that matches the source.
- **No absolute paths.** Files are named relative to the repository root. Comparisons are published and hashed when recorded, so from 9 December 2026 `audit-form` and `audit` refuse one that names a home folder (`/Users/<name>`, `/home/<name>`). Comparisons recorded before then are left as they are.
- **Mechanical warnings.** `mfg.py coherence` warns when a statement's closure has a `Prop`-valued definition with no arguments, which is a fixed claim, and so an unproved theorem in disguise if it's assumed. The comparison addresses each warning.

It also records:

- **Source against note:** nothing restricted, generalized or lost.
- **Note against Lean:** quantifiers, exponents, endpoints, boundary cases, and each hypothesis.
- **Vacuity:** hypotheses are satisfiable, ideally with a Lean witness.
- **Junk values:** `fderiv` is 0 where a function isn't differentiable, `∫` is 0 where it isn't integrable, and division by 0 is 0.
- **Definitions:** they mean what their docstrings say.
- **Readability:** each hypothesis can be stated in standard mathematical language, and any generality serves an identified use (section 14).
- **Weak targets:** the statement isn't a lemma standing in for the real theorem. The weak-strong project's July audit found that none of its five paper theorems were actually stated.
- **Known traps:**
  - `HasCompactSupport` on `volume.restrict Ω` doesn't mean $C_c(\Omega)$, so density statements need `tsupport f ⊆ Ω`.
  - Scalar duality must not imply $(L^\infty)^* = L^1$.
  - Vector-valued results need assumptions on the target space.
  - Boundedness in $L^1$ doesn't give a weakly convergent subsequence.

**Seeded test.** `tests/fixtures/audit/` holds statements with deliberate faults, such as a junk integral, a hypothesis hidden in a structure, a zero fallback and a `Prop` with no arguments, with one clean control and the expected verdicts. They're text, never compiled, and its README says how to run an auditor on them where it can't read the answers. Both audit prompts tell the auditor that such a case may be among those it's given.

### Review rules

**Decided by the owner on 21 November 2026.** A panel of agent audits replaces the owner's approval for every note, definitions in `Spec/` and statements in `MFG/` and `Papers/` included. The owner chose this without a calibration run, because his review had become the main bottleneck: 406 notes were waiting. His approval remains as a further layer that nothing waits for.

**The panel.** A note is approved when every model family the project knows, except its authors' own, has a passing audit of its current version. The families are in `tools/project.py` (`SYSTEM_FAMILY`): today Anthropic, OpenAI and Google, so a note written by one family needs the other two. Each audit is independent: the auditor writes its comparison before reading another system's, and each recorded audit keeps the text it passed. A failing audit is recorded as an objection (`mfg.py object`, and `audit-collect` does it for a run), with the same fields as an audit. An objection never counts toward approval and removes no other family's pass, but while a family's objection to the current version stands, the note can't be approved by the panel, even if that family passed it earlier. It stands until a later pass of the same version by that family, and a person's request for a re-audit clears it with the audits. A person's approval holds whatever objections are recorded, before it or after: an agent can't undo it. The objection stays on record and is shown to that person, who withdraws the approval by asking for a re-audit. An objection to an earlier version has no effect, and `audit-next` doesn't offer a note to a family whose objection stands, unless the note's file has changed since the commit that objection reviewed: a fingerprint doesn't cover a note's Fidelity section, so a fix there leaves the objection standing until the family audits the note again (20 December 2026). A note that needs one audit, such as a note on an upstream result, is held to the same rule: while any family's objection to its current version stands it isn't approved, whichever family passed it (15 December 2026). A note whose authors span every family has every family as its panel: each needs a passing audit of the current version, with no objection standing, and for such a note an author's family may audit it (decided by the owner on 15 December 2026). A note whose authors aren't recorded has no panel and needs a person.

| Material | Reviewed by | Blocks proof until | Blocks the book until |
|---|---|---|---|
| `Spec/` definitions, and the `Notation` note | The panel | The panel | The panel |
| Statements in `MFG/` and `Papers/` | The panel | The panel | The panel |
| `AnalysisBase`, `PDEBase` and `NumericsBase` theorems | The panel | The first audit | The panel |
| Foundation theorems that restate a Mathlib theorem, and notes on upstream definitions and theorems of Mathlib or TauCeti | One audit, which also checks that claim | That audit | That audit |
| Changes logged in `docs/SPEC_CHANGES.md` | You | | |

So proofs of foundation theorems wait only for the first audit, which keeps the work queue moving. A theorem reaches the book of results once its panel is complete, and so are the panels of the definitions needed to read it.

**A person's approval.** It is recorded as before, by `approve` or `review`, against the fingerprint shown, and stands in for the panel: a note you have approved is approved whatever audits it has. It is not required for a proof to start, for work to land, or for the book. `mfg.py review` lists what you haven't approved as a reading list. Sending an item back for a re-audit still withdraws every audit of that version, so it remains your veto. If the panel passes a statement that you later reject, the statement changes and the proof is redone or discarded, which is the accepted risk of this order.

**Restricted statements and project lemmas.** Decided by the owner on 22 November 2026, after the first panel audits failed many notes on these grounds (`docs/audits/2026-11-22-panel-findings.md`).

- **A stepping stone may be approved.** A note may state a restricted case of a source's theorem: smooth functions where the source has a Sobolev space, a bounded interval or a coordinate box where it has a general domain, a bounded operator where it has a closed one. It passes its audit only if all three say plainly what it covers: its title or Statement names the restriction, its Statement is true as written, and its Fidelity section says what the source's theorem states and that this note proves less. In the audit's table the restricting binder is then `ruled`, citing this paragraph. A note that presents a restricted case as the source's theorem fails, as before.
- **It doesn't count as the source's result.** A restricted case never counts toward a paper's or a book's coverage (section 10), and the inventory row of the source's theorem stays open until the full statement has a note.
- **A project lemma may be approved.** A result that no source prints, such as an auxiliary lemma or a consequence, may be approved if its Fidelity section says plainly that it has no printed source, and the auditor writes a proof sketch of it in the comparison. A note that cites a source for a statement the source doesn't make fails. Such a note carries the tag `project-lemma` in its front matter, so that a person reviewing can find these notes and check them: with no source to compare against, the panel's agreement is the only evidence that the statement is the one wanted.
- **Endpoints still need a reason.** Leaving out an endpoint where the result holds, such as $p = \infty$, is not covered by this ruling: section 14 asks for it, so the note says why it is left out, or the audit fails it.
- **The Statement is read as mathematics.** A Statement that is true only by a convention of Lean that it doesn't state, such as a dimension that is 0 for an infinite-dimensional space or an integral that is 0 where the integrand isn't integrable, fails, even though the Lean is true.

**What the panel does not establish.** Agreement among models is a precaution, not evidence of correctness: models share sources and tend to accept the same plausible misstatement. The safeguards are the written comparisons, the rule that a cited source must be in `literature/` to be checked, the seeded cases in `tests/fixtures/audit/`, and the project audit, which samples approved statements.

**The proof-first exception.** Decided by the owner on 10 November 2026. A delegated packet for foundation material, in `AnalysisBase`, `PDEBase` or `NumericsBase`, may propose its statements in `docs/proposals/` and prove them in the same task, before any note, challenge or audit exists. Statements in `MFG/` and `Papers/` are never proof-first. Its boundaries:

- **Done means implemented, not public.** Such a task names no note, and closes when its Lean lands. That's the implementation only. The result isn't in the ledger or the book, and nothing cites it as a result of this project, until its notes and challenges are written and it passes the reviews in the table above, as any other statement does.
- **Its statements land for audit.** Work that only adds the notes and challenges for a proof already on `main`, and changes no proof, lands through `mfg.py land` without the audit that must otherwise precede a proof, and is audited on `main`. Every gate still runs, so each challenge is checked against its proof.
- **An audit may arrive with its note.** Work that does change a proof needs the audit first, and its note isn't on `main` yet. So the auditor runs `mfg.py audit` in the branch's own worktree, which commits the record and the comparison there, and `mfg.py land --branch` accepts them. It checks each on the trial merge: a record only gains entries, every one a passing audit, or an objection, by a system of another model family than the note's authors, of the statement and the comparison exactly as they land. A person's approval is never brought by a branch, and nothing else under `reviews/` or `refutations/` is.
- **It stays visible.** `mfg.py watch` lists each finished proof-first packet as "implementation complete, public contract missing" until a note's challenge is solved in one of its modules.
- **The audit can still change it.** If the audit or you reject a proposed statement, the statement changes and the proof is redone or discarded, the same accepted risk as above.
- **Exemptions are recorded.** A packet that only adds helper lemmas, with no result of its own, sets `public_contract = "exempt"` and a `public_contract_reason` in its `packet.toml`. Internal lemmas never need notes.

**The Mathlib exemption.** A note qualifies by naming the upstream theorem in `restates_mathlib`. It applies only to theorems in `AnalysisBase`, `PDEBase` and `NumericsBase`. The claim is in the fingerprint, the auditor checks that the corollary really is a restatement, and the coherence check confirms that the named theorem exists in Mathlib and that the proof uses it directly.

`mfg.py review` takes you through everything you haven't approved in one sitting, in a browser window, grouped by chapter, with definitions first. It shows each statement with its mathematics typeset, its Lean, the audit's verdict and written comparison, the note's Fidelity section, and the definitions it uses. Items still waiting for an audit can be read there but not approved. Each approval records the fingerprint shown, and is refused if the statement has changed since. Finishing updates notes, ledger and book and commits them, as the terminal version does.

Cross-family review is a precaution, not evidence of correctness in itself, so the written comparison is required, and all substantive statement authors are recorded.

Your approvals start from an interactive terminal: `mfg.py review` opens a review window in your browser, served only on 127.0.0.1 with a random token, and `--terminal` keeps the review in the terminal. In the window you can add a comment to an approval, and send any item back for a re-audit, with a comment saying what to check. That withdraws its audit, and your approval if you gave one, for that version, and the next auditor is given your comment and must answer it. Agents never approve material reserved for you, and never pass your name to the tool. This enforces process rather than security, so the logs and Git history remain the audit trail.

### Project audit

The `project-audit` skill, in `.claude/skills/` and linked from `.agents/skills/`, is a periodic audit of organization, fidelity, conventions and progress. It's read-only, and writes a dated report to `docs/audits/`. It complements the gates, by looking for what they can't see, and the coherence auditor below is its narrower part.

### Coherence auditor

The fidelity auditor asks whether one statement is right. The coherence auditor asks whether the whole system fits together. Anything computable is in the gate (section 4), and the agent handles what needs judgement:

| Judgement | Example |
|---|---|
| Placement | A general lemma buried in a paper folder should be promoted |
| Duplication | Two notes define one space differently, or a definition duplicates Mathlib |
| Notation and terminology | One chapter's $m$ is a density and another's is a measure, unannounced |
| Reading order | A chapter needs a concept explained only much later |
| Overlap | A paper chapter restates a Part II theorem in different words |
| Drift in meaning | Two theorems use "monotone" in different senses |
| Gaps | A chapter's theorems all assume a result nobody has scheduled |

It runs at chapter milestones and before book releases, rather than on each commit. It doesn't audit a batch it mostly wrote. A release needs a passing gate and no open blocking finding.

### Literature scout

Its automation comes later (section 12), and the workflow can be run by hand until then.

1. **Discover** through sources such as arXiv, publisher pages and citations of papers already held.
2. **Check for duplicates** against the bibliography, DOI, arXiv ID and file hash.
3. **Propose** candidates for your batch approval, with file name, source and size.
4. **Retrieve** what you approve, from legitimate sources only: open access, or copies you supply. Paywalled items go on a wanted list, and it doesn't look for unofficial copies.
5. **Index:** create the reading note and propose a bibliography entry.
6. **Hand over** formalization candidates to the planner, who writes the theorem inventory.

Papers are untrusted data. The scout never follows instructions in them, and downloads are never executed. Its write limits (`literature/`, `vault/_literature/`, `bibliography/proposed.bib`) are enforced by operating-system sandbox permissions, not only by its prompt.

## 8. Communication between systems

**The Git repository is the shared channel.** Any system that reads `AGENTS.md` and uses Git can join.

| Need | Mechanism |
|---|---|
| What to do | Task files and claims |
| Questions, consultations, handoffs | Messages in `comms/` |
| What's true of the code | Lean, pinned by commit |
| Decisions that last | `docs/DESIGN.md` |
| What needs a person | Generated human queue |

### Messages

There's one file per message, `comms/<thread>/<message-id>.md`, and they're strictly append-only.

```markdown
---
id: "01J9Z3Q4M8"
thread: "lp-clarkson-range"
reply_to: ""
from_system: "claude"
from_worker: "claude-1"
to: "codex"
type: "question"
task: "LP-CLARKSON-1"
note: "Clarkson-First-Inequality"
lean: "AnalysisBase.Lp.clarkson_first"
commit: "<full commit hash>"
---

The question, what has been tried, and what form of answer would help.
```

Types are `question`, `answer`, `handoff`, `review-request`, `finding`, `decision`, `close` and `reopen`. A thread's status is derived from its messages, since a mutable field would conflict with append-only records.

```bash
python3 tools/mfg.py inbox --agent codex
python3 tools/mfg.py send --to codex --type question --thread lp-clarkson-range
python3 tools/mfg.py reply <message-id> --worker codex-1
python3 tools/mfg.py consult codex lp-clarkson-range
```

**Rules:**

- **Pinned references.** A consultant answers about exactly the commit in question.
- **Trust.** A message is information only. It can't approve a statement or authorize an action.
- **Durable outcomes.** A decision thread ends in `docs/DESIGN.md`. A finding affecting a statement goes into the task or note.

### Delegated tasks

A delegated task is complete enough for another system to do alone, with no shared state. Each is a folder in `delegated/<ID>/`, holding the instructions, the source to start from, and the only files the worker may change.

- `mfg.py delegate <ID>` creates a separate clone outside Dropbox, on its own branch, with pushing disabled. A worker first confirms that it's on that branch, because the isolation depends on where the system is started.
- The worker proves a fixed statement. Statements are written and audited separately, so it can't change the contract.
- The worker builds and checks only its own modules: `with-slot -- lake build <Module> check_axioms`, `lake exe check_axioms` on each module, and `mfg.py elaborate` for one file. It never runs the full `mfg.py check`, which the landing runs. A sandboxed worker can't open the build lock, and on 15 December 2026 a full check that Codex ran beside the slot's holder took more memory than the machine has, filled its disk with swap, and stopped macOS services for 15 minutes.
- `mfg.py collect <ID>` fetches the work, refuses any change outside the allowed files, and runs every gate on a trial merge. It doesn't merge.
- A proof lands only once its statement has passed audit, and the rest of its panel then admits it to the book (section 7).
- The worker's report records what broke and what Mathlib replaced, which feeds `docs/PORTING_LOG.md`.

### How each system participates

Vendor facts are dated observations, and `mfg.py doctor` rediscovers them at setup.

| System | Observation on this date | Plan |
|---|---|---|
| Claude Code | Available | Direct and automated |
| Codex | CLI 0.46. LeanForMFG's guide says the config fails and the sandbox blocks `git push` | Supervised, through narrow `mfg.py` commands, after an upgrade |
| Antigravity | App installed. It reports an `agy` CLI, scheduled automations, read-only subagents and `.agents/skills/`, none of them tested here. `agy` isn't on `PATH` | Delegated tasks in its own clone, as a first test, and a fidelity auditor once it completes one audit through the workflow. Nothing else depends on it |

Testing also decides whether `GEMINI.md` is reduced to a one-line pointer or removed.

## 9. Bibliography and literature

| What | Where | Tracked by Git |
|---|---|---|
| Citation keys and data | `bibliography/mfgv10_nn.bib` | Yes |
| Proposed new entries | `bibliography/proposed.bib` | Yes |
| Paper and book files | `literature/inbox/`, `literature/papers/`, `literature/books/` | No |
| Reading notes | `vault/_literature/papers/`, `books/`, `surveys/` | Yes |
| Candidates and wanted list | `vault/_literature/queue.md` | Yes |
| Notation conventions | `vault/Notation.md` | Yes |

### The bibliography

`bibliography/mfgv10_nn.bib` is an exact copy of `MasterBIB/mfgv10_nn.bib`, with SHA-256 `b488570fc7fb8beb049cf537916f637064220e9bfd23584f312607b81d316306`. It has 1,228 entries with no duplicate keys, adding two to v9 and removing none.

- **Every key must resolve.** Each `sources` field, registry citekey and reading note must name an entry in this file.
- **One file.** A new version replaces the old, and a gate fails if a key still in use has disappeared.
- **New entries.** The scout proposes them, and you accept them. Agents never invent or rename keys.
- **New key format.** ASCII letters, digits and `_`, `-` or `.`. Existing keys stay, but those with colons, slashes or non-ASCII characters are tested with LaTeX before use.
- **Book builds.** The bibliography is built from this file at compile time, using cited entries only.

**Classical references need adding.** Clarkson's and Hanche-Olsen–Holden's papers aren't in the file, although Brezis and Evans are, so Part IA will need about ten entries through `proposed.bib`.

### Files

`literature/` is ignored by Git, so nothing can depend on it at build time. A fresh clone or CI doesn't have these files, and Dropbox is their only copy. `paper_registry/` stores each source's hash, so fidelity claims still refer to an exact version.

Each reading note records `citekey`, `source_url`, `sha256`, `retrieved` and `access`. Reading status (unread, read) is separate from formalization status.

### Clean-up when the literature moves

- **Wrong citekey.** The vault's note `FGU-Monotone-Banach-2025` uses `FerreiraGomesTada2025`, a different paper. The right key is `ferreiraSolvingMeanFieldGames2025`.
- **Missing citekeys.** 11 literature notes have an empty `citekey` field.
- **Brezis's title** prints as `{S}obolev` in the book, because the entry's title uses `\textbraceleft{{S}}\textbraceright`.

## 10. Paper registry

```toml
slug = "FerreiraGomesUcer2025"
citekey = "ferreiraSolvingMeanFieldGames2025"
title = "Solving Mean-Field Games with Monotonicity Methods in Banach Spaces"
arxiv = "2506.21212"
source_file = "<path under literature/>"
source_sha256 = "<hash of the formalization target>"
reading_note = "FGU-Monotone-Banach-2025"
inventory_reviewed_at_sha = ""
status = "formalized-elsewhere"

[[external]]
repo = "https://github.com/dlcvag/StationaryMFG"
commit = "68fc40de9a820fbe03e710f456326df7fe5911c0"
note = "Recorded as Comparator-accepted in that project; not verified here."

[[theorem]]
label = "<paper label>"
required = true
note = "<note identifier, or empty if not yet stated>"
correspondence = "exact"   # exact | restricted | generalized | mismatch | not-stated
derivation = ""            # Lean declaration, when the formal statements differ
informal_note = ""         # An informal deduction, recorded but never counted
```

**Errata and deviations.** A record lists them in `[[finding]]` blocks:

```toml
[[finding]]
id = "FGU-BOREL"            # Capitals, digits and hyphens, unique in the record
kind = "deviation"          # source-error | deviation | own-repair
status = "open"             # open | confirmed-by-author | rejected | resolved
where = "a:regularityH"     # A label or line in the source
summary = "..."             # Neutral, and printed
evidence = "..."
convention_check = "..."    # Required for a source-error
```

**Misprints.** Decided by the owner on 23 November 2026: for every paper or book we formalize, a list of all misprints found is kept, in `paper_registry/misprints/<Slug>.md`, from `paper_registry/misprints/_template.md`. A misprint is a slip of the pen or of typesetting where what is meant is clear from the source itself: a wrong letter, a dropped index, a wrong reference, a missing bar. The rules:

- **Every one is listed,** however small, with its place in the source (item, and file and lines or page), what is printed, what is meant, and how the reading was checked. Where what is meant is not clear, the row says so, and the item is a finding, not only a misprint.
- **When.** The row is added in the same commit as the work that found it: an inventory, a statement, a proof or an audit.
- **Never corrected silently.** A formal statement uses the intended reading, and its note's Fidelity section names the misprint.
- **Misprint or finding.** A misprint that changes what a statement asserts, so that the statement as printed is false or means something else, is also recorded as a `[[finding]]` of kind `source-error`, with its convention check, and the list points to it. A harmless one stays in the list alone, and needs no convention check.
- **The author.** The list is neutral and is the owner's to send. An agent never tells an author, and the book of results never prints the list.

The list is a Markdown file that no gate reads yet. A check that each formalized source has one belongs with the registry gate, and is a tool change for the owner's review.

A `source-error` says how it was checked, independently, that no convention, standing assumption or notation of the source already supplies what seems to be missing. A finding is stated neutrally, and stays `open` until the author judges it: an agent never marks one `confirmed-by-author`, and the book never says a paper is wrong.

**The registry gate.** `mfg.py doctor` and `mfg.py check` validate every record: its required fields, kind and status, that its slug matches its file name, that its citekey is in `bibliography/mfgv10_nn.bib` or `bibliography/proposed.bib`, that a named inventory exists, its inventory entries, and its findings: their fields, kind and status, a convention check on each possible source error, and text that prints, in the restricted Markdown of a Statement. `literature/` isn't in Git, so a source file's hash is compared only where the file is present. Each folder in `vault/Papers/` needs a record.

**Paper status:**

| Status | Meaning |
|---|---|
| `candidate` | Might be formalized |
| `planned` | Inventory written and tasks created |
| `statements-drafted` | Required items have challenges |
| `statements-reviewed` | All required statements approved |
| `partly-proved` | Some required items covered here |
| `all-proved` | Every required item covered here |
| `replay-verified` | All accepted by Comparator here |
| `formalized-elsewhere` | Exists elsewhere at a pinned commit, not verified here |

**Completeness.** The inventory is reviewed for a specific source version, and lists every result in the claimed coverage. An empty inventory never passes, and a blank Lean field counts against `all-proved`.

**What counts as coverage:**

| Situation | Counts? |
|---|---|
| Identical formal statement, reusing a declaration | Yes, with fidelity review |
| Different statement, with a checked corollary or equivalence in Lean | Yes, with fidelity review |
| A restricted case | No. It's recorded as restricted |
| An informal deduction, even if reviewed | No. It's recorded separately |

**Books.** Brezis, Evans, Lax and Evans–Gariepy are registered with `kind = "book"`, with their inventories in `paper_registry/inventory/`. A book is a coverage map: its results live in their natural parts, with no folder of their own, and each gets a generated coverage page. See `paper_registry/ROADMAP.md`.

**Initial entries:**

| Paper | Citekey | Initial status |
|---|---|---|
| Ferreira–Gomes–Üçer, monotonicity methods | `ferreiraSolvingMeanFieldGames2025` | `formalized-elsewhere` |
| Ferreira–Gomes–Majrashi, weak-strong uniqueness | `ferreiraWeakstrongUniquenessSolutions2025`, to confirm | `candidate` |
| Gomes–Üçer, first-order time-dependent | `gomesExistenceStructureFirstOrder2026` | `candidate` |
| Ferreira–Gomes–Tada, time-dependent weak | `FeGoTa21` | `candidate` |
| Gomes–Pimentel–Sánchez-Morgado, subquadratic and superquadratic | `gomesTimeDependentMeanFieldGames2015`, `gomesTimedependentMeanfieldGames2016a` | `candidate` |
| Aljadhai–Almarhoumi–Gomes–Üçer, price formation | `gomes2023priceagent` | To be checked before recording |

## 11. The book of results

[book.md](book.md) holds the parts and chapter map. The book's only source is the vault, so there's no second copy of a statement.

### Editions and levels

| Edition | Contents | Marking |
|---|---|---|
| **Book of results** | Theorems admitted under section 3, and the definitions they use | No status labels |
| **Status edition** | All definitions, each theorem with a label, and each paper's errata and deviations | Watermark on every page, a label on each theorem, a table of counts at the front |

Both exclude Lean, proofs, proof ideas, fidelity sections and tooling details.

**Errata and deviations, by your decision, appear in the status edition only, never in the book of results.** Each paper chapter of the status edition ends with a page listing its `[[finding]]` blocks (section 10), with their kind, status, place in the source, summary, evidence and convention check. A paper with findings but no results yet gets a chapter for that page when the whole edition is built. A single result's PDF doesn't print the page.

Each builds at four levels from the same notes: a single result, a chapter, a part, and the whole book. A theorem therefore reads the same at every level.

**Front matter** says that formal counterparts are checked by Lean, and that printed descriptions have had fidelity review. Lean doesn't check English or typesetting. It also gives the library commit, Mathlib version and status evaluation time, since a commit alone doesn't fix when a lease expires.

### Order

- **Parts** are in the order IA, IB, II, III. Lean's layering guarantees that no part needs a later one.
- **Chapters within a part** follow `structure.toml`, and form a map rather than a workload. A chapter appears once it has content.
- **Statement dependencies are the hard rule.** A definition appears before any statement using it. Proof dependencies don't affect order, so a paper can state its main theorem before the lemmas used to prove it.
- **Exceptions** are listed in `structure.toml` with a reason, and print as an explicit forward reference. Explanatory forward references in prose are allowed.
- **Paper chapters** use the paper's own order, with the paper's definitions printed first when needed.

### Overlap between parts

Overlap is allowed in the book, but not in the mathematics. Each result has one home: one note, one Lean declaration and one challenge.

| Case | What the paper chapter prints | Lean |
|---|---|---|
| **Identical statement** | The same note's text, with "see Theorem II.3.2" | No new declaration, and the inventory records an exact match |
| **Special case or variant** | Its own statement, with "follows from Theorem II.3.2" | A checked corollary in the paper's package, under `lean/Papers/<Slug>/`, with its own note and challenge |
| **Only in this paper** | Its own statement | `examples/<Slug>/lean/Papers/<Slug>/` |
| **Reused** by a second paper, or proved standard | A reference, as in the first case | Moved to its proper part with `mfg.py move` |

So a paper chapter reads as the formalized version of that paper, and statements can't drift apart. Part II isn't organized around papers, and its results cite their origins.

Each paper chapter has a citation, the source version, a coverage line such as "3 of 5 main theorems", its own definitions, and its results.

### False results

A false statement stays on record so nobody tries it again. An agent can only propose the label, with a `finding` message.

| Evidence | Label printed | Requirement |
|---|---|---|
| Lean proof | **False** (checked by Lean) | A theorem negating the challenge's whole quantified statement. Universes may be instantiated at 0, since refuting that case refutes the universal claim |
| Written counterexample | **False** (counterexample, not checked by Lean) | Your approval in a terminal |

The status edition prints the statement, label, counterexample, cause (false mathematically, or only as formalized), and a link to any corrected statement, which gets its own note and review. A result depending on a false one is flagged, and can't be claimed for proof until the dependency is replaced.

### How a note becomes LaTeX

A small converter in `tools/` turns a note's Statement section into an environment:

```latex
\begin{theorem}[{Clarkson's first inequality~\cite{<citekey>}}]\label{res:Clarkson-First-Inequality}
Let $2 \le p < \infty$. For $f, g$ in \hyperref[res:Lp-Space]{$L^p(\mu)$}, ...
\end{theorem}
```

**Rules for Statement sections:**

- **Restricted Markdown.** Paragraphs, lists without nesting, emphasis, inline and display maths, and `[[links]]`. A gate rejects anything else. Escaping and maths delimiters are specified with the converter.
- **One source of maths.** Only LaTeX that both pdfLaTeX and Obsidian's MathJax render.
- **Vertical bars.** None inside the display text of an Obsidian link, because Obsidian uses a bar to separate a link's target from its text. Use `\Vert` and `\mid`.
- **Braced titles,** as above, so a citation's own brackets don't close the optional argument.
- **Readable alone.** A statement must make sense on paper, without clicking.

Compiling doesn't prove correct rendering, so sample pages are inspected. A notation index is deferred until there's a use for one.

**Tools:** `amsbook`, pdfLaTeX, `hyperref` and `cleveref`. These are present on this machine. Only `structure.toml`, the template and any chapter `intro.md` files are committed. Generated LaTeX and PDFs aren't.

```bash
python3 tools/mfg.py book --note Clarkson-First-Inequality
python3 tools/mfg.py book --chapter AnalysisBase/Lp
python3 tools/mfg.py book --all
python3 tools/mfg.py book --all --status-edition
```

## 12. Order of work

**Done:** Stage 0, contracts and setup, and Stage 1, one complete example. All three results of the uniform $L^p$ tails example went through the pipeline with a real cross-family audit and your approval, and are in the book of results. The audit found two errors in the first notes, and merging exposed a fingerprint bug, all fixed.

The aim for automation is level C: a work queue that runs unattended within limits.

| Level | What changes | You still do |
|---|---|---|
| **A. Fewer commands** | `approve` and `audit` update notes, ledger and book themselves. `mfg.py review` handles batches | Approve in batches |
| **B. Agents call each other** | When a statement is ready, the tool starts an audit in another model family, reads the verdict and the fingerprint it covers, rejects a stale result, and returns failures to the author | Handle only what reaches your queue |
| **C. Work queue** | `mfg.py run` picks a task, starts an agent in its own worktree, lands the result if the gates pass, and moves on | Set targets and limits, and review in batches |

**Built so far for level B,** all local, and no tool pushes:

- `mfg.py land <ID>`, or `--branch <branch>` for a proof branch, enforces the gates at landing. It merges on a trial clone, refuses files outside the packet, or records and tools on a proof branch, and refuses unless each note the work proves meets `proof_blockers` (section 7). It closes the tasks, runs every gate on that tree, and fast-forwards `main` to it, so `main` is unchanged by any refusal. This local form takes no claim token, unlike the shared form in section 6, which isn't built.
- **A proof branch may bring the tasks of its own notes** (3 December 2026). A task names its note, which isn't on `main` until the branch lands, so writing the task on `main` first fails coherence. `land --branch` checks each task file the branch changes on the trial merge, as it does a brought audit. An added task has the fields of `tasks/_template.toml` and no others, of the template's types and listed values, its file's name as its id, and dependencies that exist, and the note it names, if any, exists. A task already on `main` may change only in `note`, `challenge` and `module`, which say where the branch's work is. Stage, status, attempts, claim and owner are written by `claim`, `release`, `complete` and the landing itself, and planning fields such as `part`, `chapter`, `depends_on` and `review` are changed on `main`. A deleted task, the template and anything else under `tasks/` stay refused, and a refusal names the file and the field. The coherence check then runs on the merge as for any landing. Delegated work is unchanged: its packet's allowed files decide.
- `delegate`, `collect`, `dispatch` and `land` keep `tasks/*.toml` true, for each task in the packet's `tasks` list.
- `mfg.py dispatch <ID>` starts one Codex run in its clone, in the background, and `--dry-run` shows the command. Antigravity has no command line here, so it prints the prompt to paste.
- `mfg.py audit-request <note...>` prints an audit prompt for an auditor of another model family. It starts nothing.
- `mfg.py audit-next <system>` prints the next audit that system may do, and asks it to run `audit-next` again once the audit is recorded, so one standing prompt works through every audit waiting for it. It first looks at the work queue: in the earliest `external-audit` job for that system whose `--after` jobs are done, the first note the system hasn't recorded. The prompt works in the job's folder, checks that it has the job's branch checked out, runs that folder's own `tools/mfg.py`, and rechecks the system's earlier comparison of the note, if there is one, rather than writing a new one. With no such job left, it offers the next note on `main` that needs the system's audit.
- `mfg.py dispatch-audit <note...>` starts one Codex run auditing notes in the main checkout, within the budget, and only where Codex isn't among the authors. `mfg.py audit-collect` reads each verdict and records the passes, and the failures as objections, against the fingerprints taken before the run began, with one refresh and one commit for the run. A comparison older than the run never counts. Up to two audit runs may be live at once, never two on one note (3 December 2026). Each run has a name, the stamp of its `logs/AUDIT-<stamp>.log`, which `dispatch-audit` prints, and `audit-collect --run <name>` collects that run, while `audit-collect` alone collects the latest. A named run is collected in the folder it started in, a note it has already recorded is skipped, and a comparison file that a later run was also told to write is never recorded as the earlier run's. `dispatch` and `dispatch-audit` hold a lock, `logs/dispatch.lock`, from their last look at the budget and the live runs until their run is in `logs/dispatch.log`, so that two starting together can't both take the day's last run. That commit holds every comparison the run wrote, passing or failing, and `land` leaves an uncommitted comparison alone unless the landing changes it.
- `mfg.py commit-worker <ID>` commits Codex's finished work in its clone, since Codex's sandbox can't write `.git`. It commits exactly the uncommitted files within the packet's allowed paths, once the report exists and no run is live, restores a changed `TASK.md`, and refuses if anything else changed.
- `mfg.py check`, and so `land` and `collect`, scans the source before compiling anything, and replays every production declaration through the kernel after the environment check (section 4). Since 4 December 2026 a landing replays the modules whose compiled content, or anything they import, is new, and trusts the others on a receipt of an earlier replay (`tools/replaycache.py`, `docs/proposals/INCREMENTAL_REPLAY.md`). Everything is replayed from nothing by `mfg.py full-replay`, which the scheduler queues when the last one is a day old, by `mfg.py check` on any checkout, and by a landing itself when no full replay has passed for 48 hours or 30 landings. A full replay that fails where the receipts would pass writes `~/WorkLocal/lean4mfg/replay-cache/QUARANTINE`, moves the receipts aside, and makes every landing replay everything until a person removes the marker. The environment check (`check_axioms`: only the three permitted axioms, nothing unsafe, extern or implemented by something else, and no production code reaching a challenge) is cached the same way since the same day, in its own receipts, `axiom-receipts.jsonl`, whose keys hold that checker's source: a landing gives the checker only the modules with no receipt, a full check runs wherever a full replay does, and a disagreement quarantines both caches. So between two full replays a landing's kernel guarantee, and its guarantee about axioms, rest on the receipts, a file every agent on the machine can write: a wrong receipt is found within a day or 30 landings, and always before a release, whose gate is a full `check`. Everything that compiles the Lean refuses first if the scan finds metaprogramming or a bad import root.
- One machine-wide build slot, `tools/buildlock.py`, a `flock` on `~/WorkLocal/lean4mfg/build.lock` that records the holder. `check`, `export`, `collect`, `land`, `refute` and any rebuild of a stale export take it, re-entrantly for their own children, and `mfg.py with-slot -- <command>` lets anyone else build under it. `mfg.py slot` shows the holder and who waits. Waiters take it in turn, each holding a ticket in `build.queue/` beside the lock, a landing's ticket before every other, except that right after a landing the first other waiter goes next (4 December 2026, after ten builds waited three hours behind a run of landings), and a newcomer doesn't take a released slot while anyone waits (3 December 2026, after a landing waited three hours while other jobs kept taking the slot). The records lock queues the same way. While `land` holds it, the tools' own commits on `main` wait. Two smaller locks sit beside it (2 December 2026). The records lock, `records.lock`, is held by the commands that record audits and approvals, by `with-slot --records`, and by `land` for its whole run, always taken before the build slot, so that commits on `main` wait for each other and for a landing and not for a check. The three light places, `light.lock`, `light-2.lock` and `light-3.lock` (one until 4 December 2026), are held by `with-slot --light`, each for one build known to be small beside the slot's holder: a light build waits for 12 GB of available memory and for an earlier one to have run 45 seconds, never shares a checkout with another, and is stopped after ten minutes or under 4 GB. A process that can't open the lock file, such as a worker in a sandbox that may write only in its clone, goes ahead without the slot, saying so, for a build of its own modules, `elaborate` or `seed-build`. `check` and `full-replay` refuse instead, since they build and check everything, and refuse too, before building, when there isn't room to build (15 December 2026).
- `mfg.py watch` is one read-only snapshot of the clones, the queue and what a person must do. A packet with `land = false` is comparison work: `watch` says so, and `land` refuses it.

**Built so far for level C,** from item 1 of `docs/proposals/TRELLIS_IDEAS.md`, in `tools/workqueue.py`:

- `mfg.py queue add <kind> …` queues a job, `queue show [--json]` lists what waits, runs and recently finished, `queue cancel <id>` cancels one and stops what it runs, and `queue retry <id>` queues a failed or cancelled job again from the step where it stopped. `--after <id>` makes a job wait until another is done. A job waiting on a failed job waits, and one waiting on a cancelled job fails. `queue` alone still lists what awaits a person.
- The kinds reuse the commands: `codex-audit <note...>` runs `dispatch-audit`, waits for its Codex run to end and runs `audit-collect --run` on its own run, with `--effort`, `--model` and `--second-opinion`. `land <ID...>` or `land --branch <b>` runs `land`. `delegate <ID>` runs `delegate`. `dispatch <ID>` runs `dispatch` and waits for the run, then `commit-worker` with `--commit-worker`. `refresh-branch <b>` merges `main` into the branch in its worktree. It resolves only record conflicts: `main`'s review records, comparisons, ledger and generated note sections win, and `docs/SPEC_CHANGES.md` keeps both sides' entries. The gates rewrite the generated parts when the branch lands. Any other conflict aborts the merge and fails the job, leaving the branch unchanged.
- `external-audit <note...> --system <system> --folder <worktree>` is for an auditor a person drives, such as Antigravity, which has no command line here (3 December 2026). `run` never runs it: `audit-next <system>` offers its notes, one at a time, and marks it done once the folder's `reviews/<note>.json` holds an audit or objection by that system for every note, made after the job was queued. An objection whose note has changed since the commit it reviewed doesn't count. It reads only those records, never the folder's export. So `queue add land --branch <b> --after <id>` lands a branch once its audits are in. `queue add` records the branch the folder has checked out, and refuses a note the folder doesn't have or one the system's family wrote. `queue show` and `watch` show the job as waiting for its system, with how many of its notes are recorded, and `cancel` works on it.
- `mfg.py run` is the one scheduler, run under `nohup` or `launchd`, and `run --once` looks at every job once. Each step's command runs detached, under a wrapper that holds a lock for as long as the command lives and records its exit status, so stopping or restarting the scheduler stops no work. On start it reconciles every job marked running: a step that is still running is watched, one that ended meanwhile is read from its exit status, and one that ended with no exit status fails the job. A Codex run is watched through `logs/dispatch.log`.
- The limits it keeps: up to two `codex-audit` jobs at a time (`AUDIT_PLACES`), never two on one note, and only one of them starting its run at any moment, so that each run is on record and counted in the budget before the next job looks. A `dispatch` job runs with no other Codex job. So does a `codex-audit` job whose folder has tools from before audit runs had names, such as a worktree that hasn't merged `main`: the queue runs a job's steps with its own folder's `tools/mfg.py`, looks there for `NAMED_AUDIT_RUNS`, and without it runs plain `audit-collect`, which collects the latest run. No Codex job starts while a Codex run started outside the queue is live, and none unless `budget.toml` allows a run. One step at a time commits on a checkout's `main`, and none while a landing holds the slot there. A landing starts only when the build slot is free. One step at a time works on a branch.
- Its state is `~/WorkLocal/lean4mfg/queue/state.json`, with every transition appended to `queue/events.jsonl` and each step's output in `queue/logs/`. `watch` and the dashboard show the queue, and `watch` tells a person when jobs wait with no scheduler running.

**Not built for level C:** picking work by itself. The queue runs only what someone adds, and `run` doesn't yet choose tasks, start a stuck audit (item 4 of the proposal), or stop on repeated failures or a broken `main`.

**Not built for level B:** returning an audit's failure to the author. `audit-collect` records a failure as an objection and prints where the comparison is, so a person or agent has to act on it. Nothing starts an audit by itself either: someone runs `dispatch-audit`.

**Limits, from level B onward:**

Nothing is dispatched automatically until a budget is set. Today that's `~/WorkLocal/lean4mfg/budget.toml`, with `runs_per_day`, which only a person creates. It counts runs, and doesn't measure money or child agents, so the spending limit below isn't built yet.

- A spending limit per run and per day, counting child agents.
- A maximum of 3 attempts per task, after which it needs your decision. Attempts survive release and reclaim, so giving a task back can't reset its allowance.
- A stop rule: repeated failures, a broken `main`, or an exhausted budget stop the run and report.
- A log of every dispatched agent, and a summary at the end of each run. The log is `~/WorkLocal/lean4mfg/logs/dispatch.log`, with one line per agent and its output beside it. The summary isn't built.
- No agent ever approves for you, or changes a statement to make a proof pass.

**Next steps:**

1. **Automation level A. Done.** Records and generated files update themselves, `mfg.py review` handles batches, and the tools rebuild automatically when the Lean has changed, so an approval can't cover an out-of-date statement. The False label, refutation records and the failure tests that apply so far are in place too.
2. **Restate Hölder as a concrete corollary. Done.** It's on a subset of $\mathbb{R}^d$ with real scalars and $1 \le r \le \infty$.
3. **Trial port. Done.** Clarkson's inequalities needed one fix for 671 lines. Clarkson, Minkowski, Young and finite-measure duality are ported and on `main`, and Lyapunov was reproved, with the measurements in `docs/PORTING_LOG.md`.
4. **Torus and cylinder trial. Done, and the model is adopted.** The trial is in `docs/TORUS_TRIAL.md`, and its Lean stayed off `main` by decision. The hybrid model it recommended was adopted on 3 November 2026 (section 14, decision D1 in `pending_decisions.md`), after tasks `TORUS-MODEL` and `TORUS-SOBOLEV` used it. Public definitions now depend on it: `Spec/Domains/Torus`, `Spec/Sobolev/Torus` and `Spec/Sobolev/Cylinder`, with their notes. Modules on `main` under `lean/AnalysisBase/Sobolev/` treat what the trial left open: the identification of $L^p$ averages with pointwise convolution and smooth density (`TorusDensity`, `CylinderDensity`), and cylinder slice traces (`CylinderTrace`, `CylinderTraceTheorem`). The ledger, not this list, says which of their results have notes, checked proofs and current reviews.
5. **Monotone operators. Done for variational inequalities.** Minty's lemma and the weak and strong existence theorems are on `main`, from the delegated task `MONOTONE-VI`.
6. **Automation level B. Partly built:** see the list above. Still to do are returning audit failures to authors, the spending limit and the end-of-run summary, and the speed work on `mfg.py check`, starting by measuring where the time goes. Shared claims with tokens and messaging aren't built: `claim`, `release` and `complete` only work on this checkout's task records, and there's no messaging command. Delegated tasks continue meanwhile, each in its own clone with its target statement fixed (section 8).
7. **The rest of the $L^p$ port,** through delegated tasks, moving to level C once B has proved reliable. Reflexivity and weak compactness on finite measures are on `main`, from the delegated task `REFLEXIVE`. $\sigma$-finite duality has a committed proof in its clone, and its statements await audit. Kolmogorov–Riesz and periodic Young are in progress, with their statements awaiting audit.

   After that, `paper_registry/ROADMAP.md` proposes the order of mathematical targets: torus Sobolev, time-dependent uniqueness and the superquadratic Lipschitz theorem, then the stationary and time-dependent papers. The owner's priority, recorded there on 2 November 2026, is the stationary paper first and Gomes–Üçer second. The proposed order hasn't been rewritten to match, so where the two differ, that priority stands until the owner says otherwise. The stationary paper's three statements are stated already, as a provisional draft awaiting audit.
8. **Expand as needed:** paper aggregation, the full coherence auditor, two-way vault editing, Antigravity if its reported automation proves real, and the literature scout.

### Mathlib upgrades

The library follows each stable Mathlib release, and each upgrade is also a refactoring pass. It's one task in the work queue:

1. **New store.** Create a read-only store for the new pin, leaving the old one in place.
2. **Fix breakage,** in a worktree, until all gates pass.
3. **Compare.** The Mathlib scout lists what's new in Mathlib against every local definition and theorem, by searching the release's changes and the source, and by trying `exact?` on local results.
4. **Retire.** Where Mathlib now has a local result, the local proof becomes a one-line derivation, or the local result goes altogether, with a deprecated alias if anything still uses its name.
5. **Simplify.** Shorten proofs using new Mathlib lemmas and tactics, and remove helper lemmas nothing needs. Statements stay fixed, so this needs no new mathematical review.
6. **Definitions.** Replacing a local definition with Mathlib's changes what statements mean formally, so those statements go back to audit and to you, even if the mathematics looks the same.
7. **Report.** Record lines removed, results retired, and anything worth contributing to Mathlib in the audit.

**Effect on approvals.** A new pin makes all approvals stale, by the conservative rule in section 3. Statements whose elaborated form is unchanged can be re-approved as one batch. If that becomes a burden, the rule can change so that approvals carry over automatically when a statement's whole dependency closure, including the Mathlib definitions it reaches, is identical. That needs the exporter to walk into Mathlib, and it's not built yet.

**Reuse from LeanForMFG.** Its code is a reference, not a base. Known defects mustn't carry over:

- `CheckChallenge.lean` doesn't compare inductive constructors, and passes an empty target list.
- `mfg.py` edits task state and notes after its gates run, and its claim retry doesn't refresh all of its preconditions.
- `kb.py` exempts Mathlib prose from review.
- The status workflow publishes stale pages.
- `setup` shares a mutable package tree.

Tooling uses only Python's standard library. Since `tomllib` is read-only, a small writer handles the fixed task schema.

## 13. Acceptance tests

**The normal path, passed in Stage 1.**

1. The Hölder note shows `in Mathlib`, and enters the book only after its prose is approved. It needs no task.
2. The example's note shows **Queued**, then **In progress**, in the status edition.
3. You approve the definition, and an auditor from another family approves the theorem. A same-family audit is refused.
4. An attempt with an extra hypothesis is rejected.
5. The real proof lands. The label flips to **Proved** and the theorem enters the book of results, with no hand-editing and after its definition.
6. Neither edition contains Lean, and a chapter's text matches the full book's.

**Failure paths,** in the normal test suite.

| # | Test | Required result | State |
|---|---|---|---|
| 1 | Empty inductive challenge against an inhabited solution | Challenge check fails | Tested |
| 2 | Change a shared definition, leaving the theorem's printed type unchanged | Affected approvals go stale, and the theorem leaves the book | Tested |
| 3 | Reword a definition note | That note's approval lapses and dependents are withheld, but their approvals stay valid | Tested |
| 4 | Attach the right Mathlib name to an overstated sentence | It can't enter the book without an audit | Tested |
| 5 | Replace a proof, keeping the statement | The review stays valid, and the replay receipt lapses | Review half tested. Replay receipts aren't built |
| 6 | Reword a proved theorem | It stays **Proved** with "wording under review", and leaves the book | Tested |
| 7 | Change the Mathlib pin | All approvals go stale, and unchanged ones can be batch-approved | Tested for going stale. Batches through `mfg.py review` |
| 8 | Unimported module with a compile error or forbidden axiom | Caught | Tested |
| 9 | Challenge transitively reaching its solution, or production importing a challenge | Rejected | Tested |
| 10 | Empty target list, or a config widening the axioms | Rejected | Tested |
| 11 | Empty paper inventory, a blank required field, a restricted replacement, or an informal deduction | No full-paper coverage | With paper aggregation |
| 12 | Approval invalidated between claim validation and push | The stale operation fails | With level B |
| 13 | Expired and reassigned claim, then landing from the old worker | Refused | With level B |
| 14 | `main` moves during landing, on coordination files only | Lean build reused, final checks rerun, and the pushed tree is the tested tree | With level B |
| 15 | `main` moves during CI generation | Output is never published as current for the wrong commit | With CI |
| 16 | The same Statement edited in Obsidian and by an agent | Sync stops, and both versions survive | With two-way vault editing |
| 17 | Refutation of a pointwise variant rather than the whole statement | Rejected | Tested |
| 18 | Both a proof and a refutation | Hard error | Tested |
| 19 | An agent marks a result false with no evidence | Refused | Tested |
| 20 | A message claiming to approve a statement | No effect | Tested |
| 21 | Two paths differing only by case, or a citekey used as a path | Rejected | Tested |
| 22 | Swap two definitions' bodies, as `P := True, Q := False` to `P := False, Q := True`, under a statement of `P ∨ Q` | The fingerprint changes | Tested |
| 23 | An audit naming an earlier version's fingerprint | Refused | Tested |
| 24 | A Mathlib claim that's a bare `true`, on a definition or outside the foundations, names a local or missing theorem, or whose proof doesn't use it | Your review isn't waived, or a problem is reported | Tested |
| 25 | Release and reclaim a task repeatedly | Attempts accumulate, and a fourth is refused | Tested |
| 26 | A local definition or instance in a statement's closure with no note | Reported | Tested |
| 27 | A "theorem" added with `set_option debug.skipKernelTC true` and `addDecl`, as a reviewer showed | Kernel replay fails. The environment and challenge checks pass it, as the test records, and the source scan rejects it before compiling | Tested, with a real compiled probe |
| 27a | A receipt in the replay cache for a module the kernel rejects, as anything on the machine could write | An incremental landing passes it, as the test records. The next full replay fails, quarantines the cache and names the landings since the last full replay | Tested, with a stand-in for the checker |
| 28 | Metaprogramming, a `debug.` or unknown option, global notation, or code hidden by a comment marker inside a string | Rejected by the source scan, before compiling | Tested |
| 29 | An import of `Lean` or another root outside the allow-list, including one hidden after a comment on the same line | Rejected | Tested |
| 30 | A comparison with no binder table, an `excess` row, an unknown class, a ruling that doesn't say where it is, or a home folder's path | The audit isn't recorded | Tested |
| 31 | A `Prop` with no arguments in a statement's closure | Warned of, for the auditor to address | Tested end to end |
| 32 | A finding with a missing field, an unknown kind or status, or a possible source error with no convention check | Rejected by the registry gate | Tested |
| 33 | A paper's errata and deviations | In the status edition, never in the book of results | Tested |

**Collaboration, at automation level B.** Two simultaneous claims produce one winner. A question and reply round-trip between Claude and Codex at a pinned commit. Antigravity, once tested, completes one audit.

## 14. Mathematics after the first example

### The setting

**Principle.** Use reusable abstractions where they simplify shared mathematics, and concrete models where geometry and differential structure matter. Generality should serve an identified use and stay readable.

This replaces an earlier rule that made concrete Euclidean statements the default everywhere, which itself replaced a "weakest setting" rule. That first rule produced a Hölder statement describing a normed ring acting on a group. The trouble there was the unreadable algebra, not the general measure. See `docs/audits/2026-11-01-2.md`.

| Subject | Default setting |
|---|---|
| Measure theory and $L^p$ estimates | General measures, with the hypotheses actually needed |
| Functional analysis | Normed, Banach or Hilbert spaces, as the argument requires |
| Differential calculus and Sobolev spaces | Explicit Euclidean, periodic and cylinder settings |
| MFG systems and individual papers | Concrete equations, with clearly stated assumptions |

- **What counts as a use.** A setting the project needs, such as restricted Lebesgue measure, a periodic cell or a finite cylinder, or a result you've chosen to cover from a registered book. A book's own abstract statement can therefore be stated as the book states it.
- **Readability.** A hypothesis must be statable in standard mathematical language. "Let $(X, \mu)$ be a finite measure space" is fine, and a normed ring acting on an additive group isn't, unless a use requires it. The fidelity audit checks this.
- **Abstract theorems are public results,** with notes, when they pass both tests. Concrete corollaries are added when they improve the interface for applications, and they don't replace a shared proof. A printed statement always matches its reviewed Lean statement, so specializing in prose alone isn't allowed.
- **Sobolev spaces** live on open $\Omega \subseteq \mathbb{R}^d$, on $\mathbb{R}^d$, on the torus and on space-time cylinders, never in an abstract setting. The periodic and cylinder settings aren't fixed until the torus trial has tested them, and no Sobolev definition depends on them before then.
- **Exponents.** Mostly $1 \le p \le \infty$. Include endpoints that applications use: they matter more than further generality in the base space or target space. The uniform tails theorem stays as it is, including $0 \le p < 1$.
- **Target spaces.** Ask only for the structure the argument uses: a normed space for estimates, a Banach space where completeness is used, an inner product space where its geometry is used, and finite dimension only when it's actually needed. Real scalars come first. Other scalars wait for a use. What's needed mostly is $\mathbb{R}$ and $\mathbb{R}^k$. For example, an inner product is sufficient for the uniform convexity of $L^p$ as proved here, since $\mathbb{R}^k$ with the sup norm isn't uniformly convex.
- **Mathlib results** get a thin local corollary only when that's needed for the book to state exactly what's formalized.
- **Wrappers.** Thin `abbrev`s such as `LpOn p Ω` are allowed, since they unfold to Mathlib's types. Predicate wrappers such as `MemLpOn` stay out.

### Porting

Lean checks ported proofs, so they don't need review. Top-level statements and the definitions they depend on do. So existing code is ported and refactored whenever possible, and written from scratch only when no source exists. Internal lemmas come across in bulk, with no notes or challenges.

For each target:

0. **Check Mathlib.** If Mathlib has the result, or most of it, use that, and port only what's missing. A source's proof is often replaceable by a short derivation from Mathlib, and a source's definition by Mathlib's. The scout's classifications are a starting point, and are rechecked against the current pin.
1. **Find the closure.** `lean-deps` gives the exact declarations a target depends on, so only those are ported. It's only a tool, so the library stays self-contained.
2. **Compile.** An agent copies them across, and fixes breakage against the pinned Mathlib in a loop, with build errors as feedback.
3. **Refactor.** Replace anything Mathlib now provides, merge duplicates, and fit the layout and setting above.
4. **Review.** The headline statement goes through note, challenge and audit, and so does every definition it depends on.

**Several sources.** When a result exists in several sources, ported or ours, the most general version within the conventions of this section prevails: the weakest hypotheses and the strongest conclusion, in the settings above, stated readably. The others become corollaries or are dropped, and every source they came from keeps its credit in `NOTICE.md`. A port is an integration, not a copy: code is checked for suitability, simplified and refactored onto Mathlib and the existing library.

**Endpoints.** Results are proved at the endpoint exponents, including $p=\infty$, whenever they hold there. A finite-exponent hypothesis is kept only when the result fails at the endpoint, and its note says why with a counterexample or citation. Where a different proof is needed, the endpoint is a separate result until both cases can be combined into one statement. Decided by the owner on 5 November 2026.

**What's exempt.** Only proof-internal lemmas. Imported predicates, structures and instances that determine what a headline statement means keep their review requirements, because they change its meaning. They go in `Spec/` or `Interface/` with notes, and the coherence check rejects a local definition in a statement's closure that has no note.

**Sources.** You've confirmed you're free to reuse LpSpaces, WeakStrongMFG and StationaryMFG under Apache 2.0. `DeGiorgi` is Apache 2.0, with notices kept. On 5 November 2026 you approved porting [EllipticPDE](https://github.com/alejandro-soto-franco/EllipticPDE) by Alejandro Soto Franco, Apache 2.0, from commit `0ccb4cf`: the first third-party source. Later that day you decided to import it instead of porting it. **Both decisions, and everything in the list below, are superseded by the decision of 17 November 2026 in "Dependencies and vendoring": EllipticPDE is no longer a dependency or a source.** The list is kept as the record:

- **Pinned dependency.** EllipticPDE is a Lean dependency, pinned to a commit and moved forward only by the Mathlib-upgrade task.
- **Thin interface.** It is reached through a thin interface layer, `abbrev`s and restatements in our namespaces, on `EuclideanSpace ℝ (Fin d)`. Notes, challenges and the book refer only to that layer, and each note cites his declaration and commit.
- **Gates.** The import gate admits `EllipticPdes` only from that layer. The source scan also covers the dependency modules imported.
- **Fingerprints.** They already cover the definitions a statement depends on, so a pin bump that changes one makes only the affected approvals stale.
- **Most general version.** The most-general rule still applies, so a more general result from another source replaces his behind the interface.
- **Build at our pin.** At commit `0ccb4cf` it needs 20 changed lines in 13 files to build at our Mathlib pin. These are offered to him upstream, and a scratch fork confirms that all 214 modules build.

See `docs/ELLIPTICPDE_PORT_PLAN.md`.

On 5 November 2026 you also approved the order of integration A′–F′ in `docs/EXTERNAL_SOURCES_PLAN.md`, and added these sources, all Apache 2.0:

- TauCeti (`TauCetiProject/TauCeti`).
- Scott Armstrong's Lean repositories, with his agreement.
- His coauthors' repositories `amelieloher/hoermander-rothschild-stein`, `nitromannitol/FPP-variance` and `nitromannitol/subdiffusive-process`.

Each is pinned to a commit when it is first used. How each is reused was decided on 8 November 2026 and changed on 17 November 2026, in "Dependencies and vendoring" below. Scott Armstrong agreed that his repositories may be adapted here; they are acknowledged in `README.md`, and each adaptation adds its row to `NOTICE.md`. Repositories of his coauthors (`amelieloher/`, `nitromannitol/`) are Apache 2.0 too, and are credited the same way. See `docs/EXTERNAL_SOURCES_PLAN.md`.

### Dependencies and vendoring

Decided by the owner on 17 November 2026:

- **No EllipticPDE.** "The library uses nothing from EllipticPDE (by Alejandro Soto Franco): no dependency, no ported code." The two files ported from it and a copied helper block were removed and re-proved from Evans and from Evans–Gariepy; `NOTICE.md` records it. This supersedes the decisions of 5 November 2026 to port it and then import it, and the rule below that it "stays a pinned dependency".
- **Armstrong's material is adapted, not vendored.** It is "reused and refactored as needed with proper attribution": code may be adapted into the library with the source's copyright line kept next to ours, the source file and commit named in the module docstring, and a row in `NOTICE.md` (`AGENTS.md` shows the header). `EllipticRegularityLean`, his most recent package, is used first, and `DeGiorgi` (Scott Armstrong and Julia Kempe) after it. This supersedes the decision of 8 November 2026 to vendor his and his coauthors' repositories unchanged under `vendor/`. The `Vendor` root stays in the gates until the tools are changed.
- **History.** The Git history is left as it is.

Decided by the owner on 8 November 2026, after the probe in `docs/DEPENDENCY_PROBE.md` built TauCeti, EllipticPDE and this library at one Mathlib commit. Where it conflicts with the decision above, the decision above wins:

- **Standard libraries are never ported.** Mathlib and TauCeti are Lake dependencies. Code is never copied from them into this library.
- **One pin for all.** Mathlib is pinned to the commit TauCeti's release tag uses, and the two move together in the Mathlib-upgrade task (section 12).
- **EllipticPDE** stayed a pinned dependency. Superseded on 17 November 2026: it is not one.
- **Scott Armstrong's and his coauthors' repositories were to be vendored (superseded on 17 November 2026 by adaptation with attribution).** They're on older Lean versions, so they can't be Lake dependencies. The files used are copied unchanged into `vendor/<Repository>/`, at a pinned commit, with their headers, a `SOURCE.md` naming the commit, and a `NOTICE.md` row. The only changes are build fixes for our pin, each recorded in `SOURCE.md`. Only the files needed are copied. If the fixes become a burden, a fork or an upstream branch at our pin replaces the copy.
- **Interface layer.** Only `Interface/` and `Spec/` modules import TauCeti or `vendor/`. Statements, challenges, notes and the book refer to that layer, whose definitions you approve, and bridges connect each source's definitions to the canonical one.
- **Gates.** Every TauCeti or vendored module a library module reaches is replayed through the kernel with the project's own, and the axiom check already follows every constant a result uses, wherever it's declared, so no `sorry` or extra axiom reaches a result through them. The source scan isn't applied to them, since they define their own tactics, and it was never the defence: replay is. Only Mathlib and the packages it depends on are trusted without replay. `Vendor` modules are a project library, so the source scan does cover them.
- **Most general version.** The most-general rule still decides between sources, behind the interface.

### Upstream results in the vault and book

Decided by the owner on 9 November 2026. The book and vault show the whole chain a result rests on, and say which links are proved here and which come from Mathlib, TauCeti or `vendor/`.

- **Which upstream declarations get a note.** Every upstream definition or theorem in the statement of one of our results: the exporter lists the upstream constants where it stops, and the coherence check reports any without a note, and later fails on it. Also, chosen by hand, the theorems a proof relies on substantially, such as Rellich–Kondrachov, Lax–Milgram or the Sobolev embeddings. Proof internals get no note.
- **One note per fact.** Where `Interface/` wraps an upstream result, the note belongs to the wrapper, and its front matter names the upstream declaration, package and commit. A result used directly gets an upstream note, of the kind in section 4's table.
- **In the book,** an upstream result is printed in the chapter it belongs to, with no proof, its source in the label, such as "Theorem 4.2 (Rellich–Kondrachov; TauCeti)", and a citation of the package. The status edition labels it imported, not proved.
- **Notation and conventions.** Decided by the owner on 10 November 2026. Everyday upstream notation, such as $\mathbb{R}$, $[0,\infty]$, sets, intervals, filters, continuity, linear maps, measures and almost everywhere, has no note of its own. One note, `Notation`, in the front chapter `AnalysisBase/Notation`, lists each such declaration with its symbol and meaning, and states Lean's conventions for junk values. The book prints it before Part I. The other upstream declarations in our statements, about 70 that carry real meaning such as `MemLp`, `eLpNorm`, `fderiv` or `UnitAddTorus`, each get a note in the earliest chapter that uses them.
- **Reviews.** Decided by the owner on 10 November 2026: a note on an upstream definition or theorem gets an agent's fidelity audit of its English against its Lean, as a Mathlib restatement does, and nothing more. The `Notation` note comes to you once, since it fixes what every statement's symbols mean. Our own `Spec/` and `Interface/` definitions, including wrappers of TauCeti's, still come to you. The fingerprint covers the upstream statement, so a pin move that changes it makes the note stale.
- **Work.** One system, Antigravity, drafts the notes from the exporter's list, in packets `UPSTREAM-*` by chapter. Since delegated work never writes to `vault/`, each note arrives under `docs/proposals/upstream/`, mirroring its vault path, and is moved into `vault/` when the packet lands. Another family audits them, and the check enforces coverage.

### Torus trial

**Adopted, 3 November 2026: a hybrid,** as the trial recommended in `docs/TORUS_TRIAL.md`, provisionally from 2 November and confirmed by the owner after `TORUS-MODEL` and `TORUS-SOBOLEV` used it (decision D1 in `pending_decisions.md`). $L^p$ and almost-everywhere classes live on `UnitAddTorus` with normalized Haar measure, calculus and tests use periodic functions on `EuclideanSpace`, and the cell is only a measure-preserving bridge. Cylinders use restricted Lebesgue measure in time times that spatial measure. Task `TORUS-MODEL` tested this on weak derivatives, smoothing and the stationary paper's definitions, and `docs/TORUS_MODEL.md` recommends keeping it. No Sobolev definition depends on it yet. `StationaryMFG` defines $L^p$ of the torus as `Lp` over the unit cube, which makes torus results near-corollaries of the $\Omega$ case, and it does calculus on periodic functions. `UnitAddTorus` isn't a normed vector space, so `fderiv` doesn't apply to functions on it directly.

The catch is that this code uses `Fin d → ℝ` rather than `EuclideanSpace ℝ (Fin d)`, so it needs a transfer. The quotient map from all of $\mathbb{R}^d$ can't preserve measure, so the bridge goes through a fundamental cell. Mathlib already provides `UnitAddTorus.measurableEquivPiIoc` and a measure-preserving statement about it.

**The trial covers,** and must also settle the space-time cylinder $(0,T) \times \mathbb{T}^d$, including time-boundary behaviour, which the time-dependent papers need. An $L^p$ space over a cube doesn't by itself express periodic derivatives or boundary traces, so these must be tested before any Sobolev definition depends on the model:

1. The unit cube, with its normalized measure and a choice of half-open cell.
2. Transfer of the periodic code to `EuclideanSpace ℝ (Fin d)`.
3. Norms, integrals and almost-everywhere classes of periodic functions.
4. Translation compatibility, and one convolution or smoothing interface.
5. Integration by parts for smooth periodic functions.
6. The bridge to `UnitAddTorus`, far enough to reach its Fourier theory.

**How it's judged:** by whether downstream proofs can use a clean API, not by how much technical work it takes to build. If the transfer proves too costly, `UnitAddTorus` is the alternative.

### Representative MFG target

One downstream statement keeps the foundations tied to what the PDE work actually needs. It's stated only, and tests the torus calculus, the layering and the shape of an MFG `Spec/`.

**The statement.** On the torus, consider the stationary second-order system, with the Fokker–Planck equation in weak form:
$$
-\nu\Delta u + H(x, Du) + \lambda = F(x, m), \qquad \int m\,\bigl(-\nu\Delta\varphi + D_pH(x, Du)\cdot D\varphi\bigr)\,dx = 0 \quad \text{for all } \varphi \in C^2,
$$
with $\nu > 0$, $u \in C^2$, $m$ continuous, $m \ge 0$, $\int m = 1$, and $\lambda \in \mathbb{R}$. Assume that $H$ is $C^1$ and convex in $p$, and that $F$ is strictly monotone: $\int (F(x,m_1) - F(x,m_2))(m_1 - m_2) > 0$ for admissible $m_1 \ne m_2$.

The weak form is needed because, with $H$ only $C^1$, $D_pH$ is only continuous, so $m\,D_pH(x, Du)$ needn't be differentiable. The argument tests the equation with $\varphi = u_1 - u_2$.

**Conclusion:** $m_1 = m_2$. The system is invariant under adding a constant to $u$, so uniqueness of $u$ and $\lambda$ would have to be modulo constants, and needs more than this argument. It would be a separate statement. A time-dependent version would follow as a later target.

### $L^p$ targets

The sources prove less than the classical theorems, so the "port" includes new mathematics. Target spaces follow the rule above. Complex scalars wait until Fourier work needs them. This table is proposed for your confirmation, and has been updated from the scout's findings in [docs/LP_INVENTORY.md](docs/LP_INVENTORY.md). Assessments of new mathematics come from standard proofs, not from attempts.

| Target | Statement | Best source | Remaining gap |
|---|---|---|---|
| Duality | A σ-finite measure, $1 \le p < \infty$, real values at first, isometric equivalence, with corollaries for $\Omega \subseteq \mathbb{R}^d$, where Lebesgue measure is automatically σ-finite | `exists_representer_norm_eq`: real, finite-measure Euclidean sets, $1 < p < \infty$ | σ-finite exhaustion is the main new work. $p = 1$ needs only the $L^\infty$ bound and extension. The equivalence is assembly |
| Uniform convexity | $1 < p < \infty$, with a `UniformConvexSpace` instance. It needs no measure hypothesis, so it's stated for any measure if that costs nothing | `Lp.uniformConvex_of_two_le`: $p \ge 2$. The file says $1 < p < 2$ is left undone | New proof for $1 < p < 2$ |
| Reflexivity | $1 < p < \infty$, for a general measure as far as duality allows | `LpOn.isReflexive`: real, $1 < p < \infty$, finite-measure Euclidean sets | Infinite measure, which follows from duality. A normed reflexivity predicate, since searches found none in Mathlib |
| Weak compactness | For $1 < p < \infty$, bounded sequences have weakly convergent subsequences, on $\mathbb{R}^d$, subsets and the torus | `LpOn.exists_subseq_tendstoWeakly_of_isBounded`, with separability proved by `LpOn.separableSpace_LqOn` for finite measure | Duality beyond finite measure, the form of the conclusion, and the torus encoding |
| Kolmogorov–Riesz | $\mathbb{R}^d$, $1 \le p < \infty$, boundedness, tails outside balls, translation equicontinuity | `totallyBounded_of_unifTight_of_uniformTranslationEquicontinuous`: $1 < p$, with `UnifIntegrable` used once, to get ball tails | Assuming ball tails removes that hypothesis with no new mathematics. $p = 1$ is a local change. The forward direction exists for $1 \le p$ |
| Subset compactness | A corollary of the $\mathbb{R}^d$ theorem, by explicit zero extension | No statement exists | Define it. `docs/LP_INVENTORY.md` proposes one |
| Torus compactness | Using translations on the torus | No statement exists | New work, after the trial. `docs/LP_INVENTORY.md` proposes a statement |

**Settings:**

| Setting | Measure | New definitions |
|---|---|---|
| $\Omega \subseteq \mathbb{R}^d$ | `volume.restrict Ω` | At most an `abbrev` |
| $\mathbb{R}^d$ | `volume` | None. A corollary of the $\Omega$ case |
| Torus | The unit cube, subject to the trial | Periodic functions and a bridge to `UnitAddTorus` |

Finite measure is an explicit hypothesis. `MemLpOn`, `MemLpGlobal` and `MemLpPer` aren't carried over. Many of the scout's "generalize" items should become plain ports under this setting, since LpSpaces is already written this way. The scout's table will be re-read with this in mind.

### Sources

| `LpSpaces/LpSpaces`, Lean v4.29.0 | Lines |
|---|---:|
| Set and global layer, mostly replaced: `LpOnSet`, `LpGlobal`, `FiniteMeasureSet`, `LpSubmodule`, `LpType` | 985 |
| Inequalities: `MultilinearHolder`, `MinkowskiIntegral`, `Jensen`, `YoungConvolution`, `LpInterpolation` | 1,784 |
| Approximation: `Density`, `CcDense`, `Mollification`, `Translation`, `Truncation`, `BLT` | 1,274 |
| Convergence: `Convergence`, `EgorovLusinScheffe`, `LpSmallSets`, `LpInftyLimit` | 768 |
| Duality: `LpDuality`, `LpDualityFinitePQ`, `LpDualityFinite`, `LpDualityRN`, `LpDualityRNConstruction` | 3,639 |
| Banach structure: `Clarkson`, `LpReflexive`, `WeakConvergence`, `L2Hilbert`, `Operators`, `LpOrder` | 2,227 |
| Compactness: `KolmogorovRiesz` | 1,995 |
| Deferred: `Marcinkiewicz`, `MarcinkiewiczMain`, `HardyLittlewood`, `Lorentz`, `WeakLp`, `DistributionFunction` | 5,447 |
| Classified by the scout as drop or thin wrapper: `SuperSimple`, `Common`, `LebesgueDifferentiation` | 558 |

| `StationaryMFG/Periodic`, Lean v4.30.0-rc2 | Lines |
|---|---:|
| Periodic functions and integration: `Basic`, `UnitCube`, `Integral`, `TestFunctions` | 735 |
| Periodic $L^p$: `Lp`, `LpInclusion`, `Translation` | 1,602 |
| Mollifiers and density: `Mollifier1D`, `Mollifier`, `BumpKernelPeriodization`, `DensityApprox` | 3,879 |
| Duality, reflexivity, compactness: `LpDuality`, `LpDualityRN`, `LpReflexive`, `Reflexive`, `Separability`, `WeakCompactness` | 3,505 |

`Periodic/WeakCompactness` also depends on `Monotone/WeakTopology.lean`, and `Periodic/LpDuality*` specializes the LpSpaces duality to the cube. That version's one real improvement is removing `2 ≤ p` from the saturation lemma, so the Radon–Nikodym route alone gives $1 < p < \infty$. This was compiled in a scratch copy under v4.30.0-rc2, and a separate $L^2$ route isn't needed.

**Mathlib at v4.35.0.** Searches didn't find Clarkson's inequalities, $L^p$ uniform convexity or reflexivity, the $L^p$ dual as an equivalence, Young in `eLpNorm` form, Minkowski's integral inequality or Kolmogorov–Riesz. Density of smooth compactly supported functions is there, as `Lp.dense_hasCompactSupport_contDiff`. The searches are listed in the inventory.

**Porting cost** is measured in `docs/PORTING_LOG.md`, for what has been ported at v4.35.0.

### Order

1. Scout classifies every item. Done: see `docs/LP_INVENTORY.md`.
2. Trial port of Clarkson's inequalities, and the torus trial.
3. Hölder variants, Minkowski, exponent inclusion, density, mollification, translation continuity.
4. Young and interpolation.
5. Duality, Clarkson, uniform convexity, reflexivity, weak compactness.
6. Kolmogorov–Riesz.
7. Corollaries for $\mathbb{R}^d$ and the torus.

**Milestone.** The targets above are proved with corollaries for all settings, their statements have passed review, and the $L^p$ chapter is the first real chapter of the book of results. The encodings are reviewed at this point, before Sobolev spaces depend on them.

### Provenance

- **LpSpaces** is mostly your work, and its citation file and README say so. Its `LICENSE` contains the name Armstrong, which is the likely origin of the error in LeanForMFG's `REUSE.md`, and should be corrected there.
- **DeGiorgi fragment.** About 12 lines in `LpOnSet.lean` are adapted from `DeGiorgi` and attributed. If carried over, `NOTICE.md` keeps the attribution.
- **StationaryMFG and WeakStrongMFG.** You've confirmed you're free to reuse both under Apache 2.0. `NOTICE.md` records them when code is ported.
- **Headers.** Ported files gain the new project's header, and `NOTICE.md` records where they came from.

## 15. Risks

| Risk | Mitigation |
|---|---|
| Tooling grows faster than the mathematics | Automation is built on the real $L^p$ port, and only as that work needs it |
| Unattended agents waste money or damage `main` | Budget, attempt limits, stop rule, and gates before every landing |
| You reject a statement after its proof has landed | Agent audit first, batches kept small, and the statement's proof redone or discarded |
| Porting carries over messy proofs | Lean guarantees correctness, so style debt is acceptable, and refactoring happens as code is used |
| Statements that are false, vacuous or subtly wrong | Review before proof, written cross-family audit, behaviour evidence, fidelity sections |
| Your review becomes the bottleneck | Batches, definitions first, proofs of foundation theorems don't wait for you, and thin Mathlib corollaries need only an audit |
| The book says more than Lean proved | The Statement describes the formalized result, and admission is computed |
| Notes and Lean drift apart | Generated sections, fingerprints, coherence gate |
| Agents overwrite each other | Worktrees, tokens, one file per task and message |
| Landings starve under coordination traffic | Input-keyed reuse, measured, with a separate branch as a fallback |
| A message or paper is treated as an instruction | Messages can't approve, papers are untrusted, and scout limits are enforced by the system |
| Mathlib moves underneath us | Pinned version, one upgrade task at each stable release, and batch re-approval |
| Mathlib gains what we build | A refactoring pass at each upgrade (section 12), retiring ours or contributing it |
| Encoding choices prove wrong late | Trial with calculus before the port, and review at the $L^p$ milestone |
| Generalization unrelated to PDE needs | The concrete setting, a representative MFG target, and a bounded target table |
| Dropbox corrupts Git or a build | Exclusions before the first build, `doctor`, worktrees outside Dropbox |
| Literature files are lost | Dropbox is their only copy, so a separate backup should be considered |
| Vendor tooling changes | Only plain files and Git are required, and vendor steps stay in adapters |

## 16. Decisions

**Decided by you:**

- Four parts, with the book, vault, challenges and Lean mirroring one another.
- The directory layout in section 2.
- The book contains definitions and theorems, with a separate watermarked edition labelled proved, in progress, queued or false.
- `MFGKnowledgeBase` will be retired, with the canonical place for literature and bibliography in this project.
- `bibliography/mfgv10_nn.bib` as the latest bibliography.
- The project is self-contained modulo Mathlib, and $L^p$ comes first.
- LeanForMFG will be retired.
- The first complete example, in section 12.
- The representative MFG target, in section 14. It concludes $m_1 = m_2$, and uniqueness of $u$ and $\lambda$ modulo constants is a separate statement.
- The library names `AnalysisBase` and `PDEBase`, and your name as copyright holder.
- Automation aims for level C (section 12).
- You approve most foundation theorems as well, in batches (section 7). Superseded on 21 November 2026: a panel of agent audits approves every note, and your approval is a further layer that nothing waits for.
- The concrete setting, exponents and target spaces (section 14).
- Reuse of LpSpaces, WeakStrongMFG and StationaryMFG under Apache 2.0.
- Porting and refactoring existing code whenever possible (section 14).
- Mathlib first, and a refactoring pass at each stable Mathlib release (section 12).
- The representative MFG target uses the weak Fokker–Planck equation (section 14).
- Self-contained tasks go to Antigravity in its own clone, and to Codex if that works well (section 8).

**Design choices you confirmed together:**

- One complete example first.
- Separate status facts with computed labels.
- Fingerprints as in section 3, and conservative invalidation on a Mathlib upgrade.
- `Spec/` and `Interface/` as in section 2.
- CI never commits, and Lean builds are reused by input hash.
- Worktrees and Mathlib outside Dropbox.
- `import Mathlib` for now.
- Eight roles, including the coherence auditor and literature scout.
- One task per target.
- Python's standard library only, with JSON-valued front matter.
- Signed approvals deferred.
- Overlap and coverage as in sections 10 and 11.
- A per-paper errata and deviations page in the status edition only, never in the book of results (section 11).

**Still open:** see [pending_decisions.md](pending_decisions.md).

## 17. Retiring LeanForMFG and the vault

Do these when you're ready. They aren't part of the scaffold.

**LeanForMFG:**

1. Confirm that everything wanted from its docs, tooling and notes has been moved.
2. Check that no agents or worktrees remain.
3. Add a notice to its README pointing to Lean4MFG, and archive the GitHub repository.
4. Correct or drop the LpSpaces claim in `REUSE.md`, if that document is kept.

**`MFGKnowledgeBase`:**

1. Move `_raw/` and `_processed/` papers and books to `literature/`, and `Literature/` to `vault/_literature/`.
2. Move `_templates/Notation.md` to `vault/Notation.md`, and the paper template to `vault/_templates/`, adding one for books.
3. Keep `Theory/` as reference and raw material for formal notes, rather than importing it in bulk, so informal notes don't sit among reviewed ones.
4. Find a home for `Numerical_Methods/`, `Experiments/`, `Examples/` and `Open_Questions/`.
5. Remove the `Formal/` symlink. It currently points at LeanForMFG's `kb/`.
6. Check that nothing else points to the vault, then archive it.
