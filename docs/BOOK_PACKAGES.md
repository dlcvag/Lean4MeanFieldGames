# Book packages: formalizing a whole book as an example

**Date:** 23 November 2026. **Status:** a proposal. Nothing here is built, no tool has been changed, and no Lean has been compiled. The decisions marked **Owner** are the owner's to make.

On 23 November 2026 the owner decided that the library will hold book formalizations as examples, beside the papers, and that the first is Hung Vinh Tran, *Hamilton–Jacobi Equations: Theory and Applications*. This note says how a book's package differs from a paper's (section 2 of `plan.md`, "Paper packages"), and lists every place that assumes "paper". The convention follows the paper convention wherever it can.

Until now a book was only a coverage map: `kind = "book"` in `paper_registry/`, an inventory, and "no folder of its own" (`plan.md`, section 10; `book.md`, "Books aren't chapters"). Brezis, Evans, Lax, Evans–Gariepy and the others stay that way. A *formalized* book is a new thing: a book whose own statements are the targets, in the book's order and setting.

## 1. The convention in one table

| Question | A paper | A formalized book (proposed) | Decision |
|---|---|---|---|
| Slug | `[A-Z][A-Za-z0-9]*`, authors and year | The same rule: `Tran2021` | **Owner** (D1) |
| Package folder | `examples/<Slug>/` | `examples/<Slug>/`, the same | Follows the owner's words |
| Module root | `Papers.<Slug>.…` | `Books.<Slug>.…` | **Decided** (D2): `Books`, by the owner, 23 November 2026 |
| Lean | `examples/<Slug>/lean/Papers/<Slug>/` | `examples/<Slug>/lean/Books/<Slug>/` | With D2 |
| Challenges | One file for the paper | One file for each chapter: `Challenges/Books/<Slug>/Chapter<N>.lean`, each with its `.json` | **Owner** (D3) |
| What a challenge imports | Mathlib and TauCeti only | The same. A later chapter repeats the earlier definitions it uses | **Owner** (D4) |
| `Spec/` | One identical copy of the challenge's definitions | One file for each chapter, `lean/Books/<Slug>/Spec/Chapter<N>.lean`, each definition in exactly one of them | Follows D3 |
| Notes | `vault/Papers/<Slug>/` | `vault/Books/<Slug>/Chapter<N>/` | With D2 |
| Book of results | Part III, one chapter for each paper | A new Part IV, "Formalized books", one chapter for each book, with the book's chapters as sections | **Owner** (D5) |
| Registry | `kind = "paper"` | `kind = "book"`, and the book is a formalized one because `examples/<Slug>/` exists | **Owner** (D6) |
| Layering | Never imports another paper | Never imports a paper or another book, and nothing imports a book | Proposed, as for papers |
| Which items are targets | The paper's required results | Definitions, theorems, propositions, corollaries and lemmas. Examples by choice, remarks never | **Owner** (D7) |
| Reviews | Statement audited before proof | The same as a paper | **Owner** (D8) |
| Publication | Submitted from its package to a registry | None foreseen. The package still builds alone against the library | |

## 2. The decisions, with reasons

### D1. The slug: `Tran2021`

The registry names every book by authors and year: `Evans2010`, `Brezis2011`, `EvansGariepy2015`, `GilbargTrudinger2001`. The source supplied is the author's LaTeX, with a preface dated "Fall 2020" and a PDF created on 30 November 2020, and it has no copyright page. The year 2021 and the series volume (Graduate Studies in Mathematics 213) are from memory of the published book and were **not checked**. A slug never changes (`plan.md`, section 2, "Paper identifiers"), so the year should be checked against the printed copyright page before any file carries it into a module name. The registry record, the inventory and the bibliography proposal already use `Tran2021`; they are records, and could be renamed in one commit while no Lean exists.

### D2. Module root: `Books.<Slug>` or `Papers.<Slug>`

**Decided by the owner on 23 November 2026: `Books.Tran2021`,** choice A below. So the tool changes of section 4 are needed before the package's first Lean file, and none of them has been made. The two choices are kept as the record of what was weighed.

Two workable choices.

**A. A new root, `Books.<Slug>.…` (recommended).** Module names, note paths and the part of the book of results all say what the thing is. It costs the tool changes of section 4: about twenty places, all of the same kind, in which `Papers` is a literal.

**B. Reuse `Papers.<Slug>.…`.** No tool changes at all: a book is a large paper. `mfg.py`, the Lean checkers, the gates and the tests work today, and `examples/Tran2021/lean/Papers/Tran2021/Chapter1/…` would pass `doctor`. The cost is permanent: every module of the book is named `Papers.Tran2021.…`, its notes live in `vault/Papers/`, and the book of results prints a book of some 200 results as one chapter of Part III, "Formalized papers", between two papers.

Module names are meant never to change, "so notes, tasks and reviews don't change when a paper moves" (`plan.md`, section 2). So the choice should be made before the first Lean file, when it is free. A is recommended because the owner described books as a second kind of example ("in addition to papers"), and because B's cost can't be undone later without renaming every module, note and review. If the owner prefers to start at once with no tool work, B is sound, and everything else in this note holds with `Books` read as `Papers`.

### D3. One challenge file for each chapter

A paper's challenge is one file because a registry receives one file (`plan.md`, section 2, "The form of a paper's challenge"). A book is too large for that, and its natural unit of work, review and coverage is the chapter. So:

- `Challenges/Books/<Slug>/Chapter<N>.lean` holds the chapter's definitions first and its target theorems last, each with `sorry`, in the form section 2 of `plan.md` prescribes: bare functions and Mathlib objects, bundled hypotheses (one structure for each named assumption of the book, such as its Lipschitz structure condition), one regularity predicate for a conclusion, no vacuous integrals.
- `Challenges/Books/<Slug>/Chapter<N>.json` names the challenge module, the solution module and the targets, as now.
- An appendix that has targets gets `Appendix<Letter>.lean`.
- A long chapter may be split by section, `Chapter4/Section2.lean`, when its file would pass about 1,000 lines. The tools find challenges through their `.json` files (`project.load_challenges`), so several files in one package need no change. No existing package has more than one, so this is read from the code, not tried.

The solution module of a chapter's configuration is one module, `Books.<Slug>.Chapter<N>`, which gathers the chapter's proofs from as many files as it needs under `lean/Books/<Slug>/Chapter<N>/`.

### D4. Does a book's challenge stand alone?

For a paper the challenge "states its own definitions and imports Mathlib and TauCeti only", so that it can be read and checked without Lean4MFG. A book has no registry to satisfy, so the rule could be dropped, and a book's challenge could import the library's `Spec/` and `Interface/` as a library challenge does.

**Proposed: keep the paper's rule.** The reasons are the ones that hold for papers besides the registry: the statement is the small layer a person reviews, and it should not move when the library is refactored; and a book is then a real test of whether the library provides what an application needs, because the solution must prove that the book's definitions agree with the library's.

A book adds one question a paper does not have: Chapter 2 needs Chapter 1's definitions. Two ways:

- **Repeat (proposed, and needs no tool change).** Each chapter's challenge repeats the earlier definitions it uses, with the same names, in the same namespace. Challenges are never imported, so the copies never meet. Each definition has one `Spec/` copy, and the challenge checker compares every challenge's definitions with `Spec/`, so two copies cannot drift apart unnoticed. Each chapter's file can then be read alone.
- **Chain.** A chapter's challenge imports the earlier chapters' challenges of the same book. Shorter files, and one more exception in the import gate, which today reports every project module a paper's challenge reaches (`tools/mfg.py`, lines 358 to 364).

The choice can wait until Chapter 2's statements are drafted, since Chapter 1 needs nothing earlier. Whether `tools/lean/CheckChallenge.lean` accepts a repeated definition as it stands has not been tried: it must be, in the first build.

### D5. Where the notes and the printed chapter live

- **Notes:** `vault/Books/<Slug>/Chapter<N>/<Note>.md`. The tools take a note's chapter to be the first folder below the library (`project.load_notes`), which is the slug, so the chapter subfolders are free and cost nothing.
- **Note identifiers** are unique across the vault. A paper's notes carry a short prefix (`ABGU-…`). Proposed for this book: `Tran-<number>-<Short-Name>`, such as `Tran-1-18-Comparison-Static`. The book's own number is in the identifier because it is how a reader finds the result, and the numbers of a published book do not change.
- **Book of results:** `book/structure.toml` gets a part, `id = "IV"`, `title = "Formalized books"`, `library = "Books"`, whose chapters are slugs from the registry, as Part III's are. `book.md` and section 11 of `plan.md` give the order of parts as IA, IB, II, III: IV comes last. Printing the book's own chapters as sections inside its chapter needs a small change to `tools/book.py`; without it the results print flat, in the registry's order, as a paper's do.
- **Coverage.** A paper's chapter prints "3 of 5 main theorems". For a book the line should be by chapter. Proposed: an optional `chapter` key on each `[[theorem]]` block of the record.

**A point for the owner beyond layout.** The book of results would print, in our own words, the statement of every theorem of a book under copyright, chapter by chapter. Each statement is a restatement, not a copy, as for Evans or Brezis, but here the coverage is the whole book in its order. Whether that needs the author's or the publisher's agreement before the book's volume is distributed is the owner's to judge.

### D6. The registry

`kind` is `paper` or `book`, and the template says "A book has no Lean folder". Proposed: no new kind. A record of kind `book` whose slug has a folder in `examples/` is a formalized book; one without is a coverage map. The gate that requires a record for each package (`package_problems`) already holds for both. The alternative is a third kind, `formalized-book`, which makes the record say it and costs one line in `registry_problems`.

### D7. Which items are targets

The inventory of Tran's book has 299 numbered items: 23 definitions, 106 theorems, 12 propositions, 49 lemmas, 23 corollaries, 28 examples and 58 remarks. Proposed:

- **Targets, each with a note and a place in a challenge:** definitions, theorems, propositions and corollaries, and the lemmas the book numbers. That is 213 items, less those the library, Mathlib or TauCeti already has, which are cited instead (section 11 of `plan.md`, "Overlap between parts").
- **Examples** are targets when they make a checkable claim the owner wants (an explicit effective Hamiltonian, a counterexample), and are otherwise left out.
- **Remarks** are never targets. Where a remark carries a step a proof needs, the step is an internal lemma.
- **Exercises** are out of scope.
- **Standing assumptions,** which the book states as labelled displays and not as numbered items, become the bundled-hypothesis structures of the challenges, each with a note.

### D8. Reviews

Proposed: exactly as a paper. A book's statements are audited before their proofs, the proof-first exception stays with the foundations (`plan.md`, section 7), and a book theorem's fingerprint covers the source's hash and the recorded correspondence, as a paper's does (`project.paper_source`).

### Layering

`AnalysisBase` ← `PDEBase` ← `NumericsBase` ← `MFG` ← `Papers`, `Books`. A book may import the four libraries. It never imports a paper or another book, no paper imports a book, and the library imports neither. When a book needs reusable mathematics, that result goes into the library, with its own note and challenge there, and the book cites it. For Tran's book this matters at once: the Fréchet sub- and superdifferentials, the comparison principle and Perron's method are general, and the inventory marks them `library-candidate`.

## 3. The package

```
examples/Tran2021/
├── lakefile.toml          As a paper's, with Books in place of Papers
├── lean-toolchain         Written by `mfg.py sync-packages`, never by hand
├── lake-manifest.json     Written by `mfg.py sync-packages`, never by hand
├── README.md
├── lean/Books/Tran2021/
│   ├── Spec/Chapter1.lean         The definitions of Chapter 1's challenge, copied
│   ├── Chapter1.lean              The chapter's solution module: it gathers the files below
│   └── Chapter1/…                 Proofs
└── Challenges/Books/Tran2021/
    ├── Chapter1.lean              Definitions, then targets with `sorry`
    └── Chapter1.json
```

**The folder is not created by this work.** A package in `examples/` with no Lean file would change what the tools do, and the one thing that matters could not be checked without compiling:

- `mfg.py check` runs `lake build` in every folder of `examples/` that has a `lakefile.toml` (`tools/mfg.py`, lines 882 to 887). Whether Lake builds a library whose glob matches no module, in a source folder Git cannot keep because it is empty, is not known here, and finding out is a Lean build.
- `mfg.py state` would print a row with zeros for the package, and `state --check` would fail until the block in `AGENTS.md` is rewritten.
- `package_problems` would require a `lean-toolchain` and a `lake-manifest.json`, which only `sync-packages` may write.
- With the root `Books`, `package_problems` would reject the first Lean file, since it requires `lean/Papers/<Slug>/` (line 222).

So the skeleton's two hand-written files, `lakefile.toml` and `README.md`, are in `docs/proposals/book-packages/Tran2021/`, ready to be moved to `examples/Tran2021/` in the commit that adds the first Lean file and the tool changes. Nothing scans `docs/proposals/book-packages/`.

## 4. Every place that assumes "paper"

Found by `grep -n "Papers\|paper\|examples"` over `tools/`, `tests/` and the documents named, and by reading each hit. Line numbers are those of this branch's base, commit `ef0bd7f7`. **None of these changes has been made.** With the root `Books` decided (D2), all of them are needed.

### `tools/` (needs the owner's review)

| Place | What it assumes | Change for a `Books` root |
|---|---|---|
| `project.py:15` `LIBRARIES` | The five libraries, in layering order | Add `"Books"` after `"Papers"`. The order is the import rank (`mfg.py:318`), so also see the next row |
| `mfg.py:318, 372–377` import rank | A later library may not be imported; a paper may not import another paper | Give `Papers` and `Books` the same rank, forbid each to import the other, and apply the "another paper" test to both roots |
| `project.py:117–123` `paper_packages` | Each folder of `examples/` is a paper | No change to the code. Rename to `packages` in a later clean-up |
| `project.py:126–132` `package_of` | A package's modules start with `Papers.` | Accept `Papers` or `Books` as the root |
| `project.py:157–162` `module_path` | A package module is found from its slug alone | No change once `package_of` accepts both roots |
| `project.py:345–355` `paper_source` | Only `library == "Papers"` theorems carry the source hash in their fingerprint | `library in ("Papers", "Books")` |
| `mfg.py:93` `IMPORT_ROOTS` | The roots a module may import | Add `"Books"` |
| `mfg.py:182–187, 195–197` `structure_problems` | `lean/Papers/` and `Challenges/Papers/` must not exist; folders of `vault/Papers/` and `book/Papers/` are slugs | The same for `Books` |
| `mfg.py:222` `package_problems` | A package's Lean is under `Papers/<Slug>/` | Under `Papers/<Slug>/` or `Books/<Slug>/`, by the record's `kind` |
| `mfg.py:341–345` | Only modules of `project.LIBRARIES` with `Spec` or `Interface` in their name may import TauCeti | No change once `LIBRARIES` has `Books` |
| `mfg.py:353–364` | A package's challenge may reach no project module | No change for "repeat" (D4). For "chain", allow challenge modules of the same slug |
| `mfg.py:400` | `scoped` notation is allowed under `examples/` | No change |
| `mfg.py:496–497, 521–524` `registry_problems` | Kinds are `paper` and `book`; each folder of `vault/Papers/` needs a record | Also check `vault/Books/`. A third kind only if D6 is decided that way |
| `mfg.py:619–640` `compiled_view` | Links `Papers/<Slug>` and `Challenges/Papers/<Slug>` from each package's build | The same for `Books` |
| `mfg.py:1010` `book --paper` | Prints one paper's volume | Accept a book's slug too, or add `--book` |
| `mfg.py:2028` `stated_after_proof` | Proof-first never applies in `MFG` or `Papers` | It tests `FOUNDATIONS`, so no change: only the docstring |
| `mfg.py:3047` | A packet's path under `examples/` holds the same `lean/` tree | No change |
| `coherence.py:46–50` `module_chapter` | Under `Papers`, the slug is the chapter and `Spec/` sits below it | `parts[0] not in ("Papers", "Books")` |
| `coherence.py:268`, `preflight.py:218` | A note outside `Papers` must be in a chapter of `structure.toml` | Exempt `Books` too |
| `coherence.py:474–480` | A package challenge's definitions must also be in the package's library | No change |
| `book.py:184, 344, 348, 358` | `part["library"] == "Papers"` chooses the paper header, order, coverage line and errata page | The same for `Books`; then, optionally, section headings by chapter |
| `state.py:90` | The table is headed "Paper package" | "Example package" |
| `tools/lean/CheckAxioms.lean:26` | Production roots | Add `` `Books `` |
| `tools/lean/Export.lean:33`, `CheckReplay.lean:37` | Project roots | Add `` `Books `` |
| `tools/lean/CheckChallenge.lean:155–166` | Sources are in `examples/<Slug>/lean` | No change: it does not name `Papers` |

The three Lean checkers are compiled programs, so changing them needs a build and the owner's review.

### `tests/`

| Place | Change |
|---|---|
| `test_doctor.py:38–39, 49–50, 63–64, 97–133, 167–203, 310–315` | Add a `Books` part to the fixture's `structure.toml`, and cases mirroring the paper ones: a book's package passes, a book's Lean outside `Books/<Slug>/` fails, `lean/Books/` in the library fails, `vault/Books/<Slug>/` without a record fails, the compiled view links a book |
| `test_coherence.py:44–45, 360–361, 1181–1225` | `module_chapter` for `Books`; a book importing a paper and a paper importing a book are both refused; a book's challenge reaching the library is refused |
| `test_state.py` | The new table heading |

### Other files

| Place | Change |
|---|---|
| `.gitignore` | Add `/book/Books/**/*.tex` beside `/book/Papers/**/*.tex` |
| `book/structure.toml`, header comment and end | The comment says Part III's folders are paper slugs: say the same of Part IV. Add the part: `id = "IV"`, `title = "Formalized books"`, `library = "Books"` |
| `lakefile.toml`, comment before `Challenges` | "Part III has no library here: each paper is its own package": add Part IV and books |
| `plan.md`, section 2, tree | `examples/`: "one package for each paper or book"; `vault/` and `book/`: "with `Papers/<Slug>/` and `Books/<Slug>/`" |
| `plan.md`, section 2, "One structure at four levels" | "Only Part III's physical place differs": Parts III and IV |
| `plan.md`, section 2 | A new subsection, "Book packages", after "Paper packages", holding the table of section 1 above as decided |
| `plan.md`, section 2, import table | A row for `Books/<Slug>` (the four libraries, Mathlib, itself; no paper, no other book) and one for `Challenges.Books.<Slug>` |
| `plan.md`, section 10, "Books." | It says a book is a coverage map with no folder of its own: add that a book with a package is formalized as its own part, and name Tran's |
| `plan.md`, section 11, "Order" | Parts in the order IA, IB, II, III: add IV. "Paper chapters use the paper's own order": the same for a book |
| `plan.md`, section 16 | Record the owner's decision of 23 November 2026, and the decisions D1 to D8 as taken |
| `AGENTS.md`, opening of "Current state" | "one Lake package for each paper": and each formalized book |
| `AGENTS.md`, Layout table | `examples/<Slug>/`: a paper or a book, with `lean/Books/<Slug>/` for a book |
| `AGENTS.md`, Rules | Layering: add `Books` beside `Papers`, and "a book never imports a paper or another book". "A paper's challenge stands alone": the same for a book's, one file for each chapter |
| `CONTRIBUTING.md:5, 29–31, 70, 78` | "with formalized papers": and books. "One paper, one owner": the same for a book. The layering line and the trusted-layer list name books |
| `book.md:17, 81–92` | A row for Part IV, a section "Part IV: Formalized books", and "Books aren't chapters" narrowed to books that are coverage maps |
| `paper_registry/_template.toml:3` | "A book has no Lean folder": unless it has a package in `examples/` |
| `paper_registry/ROADMAP.md`, section 5 | Name Tran's book as formalized, not only mapped |
| `tasks/_template.toml` | `part`: add `Books`; `chapter`: "or a paper's or book's slug" |
| `CODEOWNERS` | `CONTRIBUTING.md` refers to one, and there is none in the repository. When it exists, an owner for `examples/Tran2021/` |

## 5. What was checked, and what was not

- Checked by reading the code: every row of section 4, and that `project.load_challenges` and the import gate handle several challenge files in one package.
- Checked by running, with no Lean build: `python3 tools/mfg.py preflight --base main`, which found no problems, and nine of the ten test modules, 498 tests, which pass: `PYTHONPATH=tests python3 -m unittest test_book test_buildlock test_coherence test_doctor test_landing test_lean_source test_preflight test_review_app test_state`.
- **Not run: `tests/test_lean_checkers.py`,** 49 tests. It runs `lake build check_challenge check_axioms check_replay lean4mfg_export` and compiles Lean files (its lines 22 and 44), so `python3 -m unittest discover -s tests` is a Lean build. It was started once by mistake in this work, in a worktree with no `.lake`, where Lake began cloning TauCeti into `.lake/packages`. It was stopped during that clone, before anything was compiled, and the partial `.lake` folder was deleted. This work changes no file that module reads.
- **Not checked,** because it needs a build: that Lake accepts a package of the proposed shape; that the challenge checker accepts a definition repeated in two challenge files; that a `Books` root works in the three Lean checkers.
- **Already failing before this work:** `python3 tools/mfg.py state --check` reports the block in `AGENTS.md` as out of date on this branch's base. This work does not touch that block.
