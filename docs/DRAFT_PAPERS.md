# Formalizing a draft paper outside the project

A paper that isn't published yet doesn't belong in this repository. Formalize it in a private repository of your own, built against this library, and bring to the library only the general mathematics it needs. This page says how. [CONTRIBUTING.md](../CONTRIBUTING.md) covers contributing to the library itself, and [AGENTS.md](../AGENTS.md) holds the rules for the code.

A draft's project is independent. The library never imports it, links to it or mentions it, and the draft's own theorems are never merged here while it is a draft.

## Why formalize a draft

1. **To check its proofs as written.** Every gap, error or repair is a finding for the authors.
2. **To find the general results it relies on.** Those are worth having in the library whatever happens to the paper.

## Setting up

Keep the drafts repository beside your checkout of the library:

```
Work/
├── Lean4MFG/            this repository
└── my-drafts/           your private repository
    └── <Slug>/          one Lake package for each draft
```

1. Create a private Git repository beside `Lean4MFG/`. Never push it anywhere public.
2. Copy `docs/draft-template/` from this repository to `my-drafts/<Slug>/`. The slug matches `[A-Z][A-Za-z0-9]*`, such as `AuthorOther2026`.
3. Replace `Slug` throughout `lakefile.toml`, and rename the two `Slug` folders.
4. Copy `lean-toolchain` and `lake-manifest.json` from `Lean4MFG/` into the package. Never edit them by hand, and copy them again when the library's pin changes.
5. Build the library first, then the package from its own folder:

```bash
lake build
```

The package uses the library's pinned Mathlib and TauCeti through `packagesDir`, so it downloads nothing. Never run `lake update`.

## Layout of a draft's package

| Path | Contents |
|---|---|
| `lakefile.toml` | Requires the library by the path `../../Lean4MFG` |
| `lean/Drafts/<Slug>/` | The draft's definitions, in `Spec/`, and its proofs |
| `Challenges/Drafts/<Slug>/` | The draft's statements, standing alone and importing Mathlib and TauCeti only, as a paper's challenge does |
| `paper/` | The draft's source, and `VERSION.md` saying which version was formalized |
| `FINDINGS.md` | What checking the proofs turned up |
| `GENERAL.md` | Results that belong in the library, and their status there |
| `SPEC_CHANGES.md` | Each change to the statements, with the version of the draft that caused it |

Module names are `Drafts.<Slug>.…` and `Challenges.Drafts.<Slug>.…`.

## Working rules

- **The library's Lean rules apply:** no `sorry` or extra axioms in proofs, no metaprogramming, Mathlib style.
- **Follow the draft's proof.** Mirror its steps. Each place where you had to depart from it goes in `FINDINGS.md`, with the line of the draft and, where a statement is false, the counterexample. That list is the main product.
- **The statements follow the draft.** When the draft is revised, the challenge changes with it, and the change is logged in `SPEC_CHANGES.md`. Never add a hypothesis or weaken a conclusion to make a proof pass without recording it as a finding.
- **A draft never imports another draft.**
- There is no review, ledger or book for a draft.

## Identifying what belongs in the library

As you formalize, sort every lemma the draft uses into one of four kinds:

| Kind | Test | What to do |
|---|---|---|
| In Mathlib | You found it by searching Mathlib at the library's pin | Use it |
| In the library | You found it under `Lean4MFG/lean/` | Use it |
| General | It is stated without the draft's model, notation or assumptions, a textbook or published paper states it, and other work could use it | List it in `GENERAL.md`, then contribute it |
| Specific | It only makes sense inside the draft | Keep it in the package |

Three questions settle most cases:

1. **Can you state it without the draft?** If the statement needs the draft's Hamiltonian, its constants or its named assumptions, it is specific. Often a general lemma is hiding inside: state that one, and derive the draft's version from it in the package.
2. **Is there a public source?** A library result cites a textbook or a published paper. If the only source is the draft, it stays in the package until the paper is public.
3. **Where would it go?** [book.md](../book.md) gives the test for each part. If no part fits, it is probably specific.

Search before you classify: Mathlib first, then TauCeti in `.lake/packages/TauCeti/`, then `lean/`. Record in `GENERAL.md` what you searched and when, because the library moves quickly.

Prove a general result in the package first if that is quicker. It moves to the library by the steps below, and the package then uses the library's version and deletes its own.

## Contributing a general result

A general result enters the library like any other contribution, on its own merits:

1. Open a branch in your fork of the library's repository and put the result where `book.md` says it belongs. Follow "New foundation results" in `CONTRIBUTING.md`: a proposal in `docs/proposals/`, then the proof with exactly that signature.
2. Cite the textbook or published source in the docstring and the proposal.
3. Open a pull request. When a release contains the result (section 6 of `CONTRIBUTING.md`), update the row in the package's `GENERAL.md` and replace the package's copy with the library's.

Results for `MFG/` are never proof-first: their statements need the owner's approval before a proof.

## Keeping the draft private

**Nothing in this repository may name a draft, its slug, its title, its authors' unpublished claims, or a result as coming from it.** That covers code, docstrings, notes, tasks, proposals, commit messages, branch names, pull requests, `sources:` fields, the bibliography and `paper_registry/`.

- A library result motivated by a draft cites its public source only. Say "needed for a weak-solution existence argument" if a reason helps, never which paper.
- A draft gets no entry in `bibliography/` or `paper_registry/`.
- Don't hand draft work to a tool or agent that works from a clone of this repository, and don't paste a draft's text into outside services.
- Co-authors decide what is shared. Ask them before giving anyone access to the drafts repository.

## When the paper is published

Its package can move to `examples/<Slug>/` as an ordinary paper package, without the drafts repository's history. Module names change from `Drafts.<Slug>` to `Papers.<Slug>`, the paper gets its bibliography key and registry record, and its statements go through audit and approval like any paper's. See "Paper packages" in section 2 of [plan.md](../plan.md).
