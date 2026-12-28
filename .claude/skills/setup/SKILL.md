---
name: setup
description: Set up a machine to work on Lean4MFG — check and install the prerequisites (Git and GitHub sign-in, elan and the pinned Lean, Python, LaTeX), create or link the shared Mathlib store, run the first build, and confirm with `doctor`. Also start a private project for formalizing a draft paper beside the library. Use this whenever someone is new to the repository, says the build or `doctor` doesn't work on their machine, asks what they need to install, asks how to get started, or asks how to create a drafts project or a draft paper's package, even if they don't say "setup".
---

# Setting up Lean4MFG

Two jobs: get a machine ready, and start a draft paper's project. Both use one script, which is standard-library Python.

## 1. Get the machine ready

Run the check. It only reads, and installs nothing:

```bash
python3 .claude/skills/setup/scripts/setup.py check
```

It prints one line for each prerequisite, `ok`, `MISSING` (required) or `note` (optional), and under each missing one the command that fixes it. `--json` gives the same in a form to read by program.

Then work down the missing items **in the order printed**, since later ones depend on earlier ones:

1. Tell the person what is missing and what you propose to install, in one short list, before installing anything.
2. Run a fix yourself only when it needs no password and the person has agreed. Run one at a time, and run the check again after each.
3. A fix marked "you run this" or "asks for your password" is the person's: give them the command in its own code block and wait. That covers `gh auth login`, Git's name and email, anything with `sudo`, and the LaTeX installer. Never type a password or a token, and never choose a Git identity for someone.
4. If the system is Windows, stop and say the project needs WSL 2.

What each prerequisite is for:

| Item | Why |
|---|---|
| Python 3.11 or later | All the project's tools, `tools/mfg.py` |
| Git, with a name and email | Commits |
| `gh`, signed in | Optional, but the simplest way to clone a private repository and open pull requests |
| `elan`, and the toolchain in `lean-toolchain` | Lean and Lake. Never install a different Lean version |
| `latexmk` and a TeX distribution | `doctor` requires it, and the book is built with it |
| The Mathlib store | One read-only copy of Mathlib and TauCeti for every checkout |

### The Mathlib store

This is the one long step: about half an hour and 14 GB, once for each pin. If the check says the store is missing, follow "Creating a store" in [docs/SETUP.md](../../../docs/SETUP.md) exactly, using the folder name the check printed. Say how long it takes before starting, and run the long commands in the background.

- Never run `lake update`, and never edit `lean-toolchain` or `lake-manifest.json`.
- Never change an existing store. If someone else on the machine already made one, only link to it.

When the store exists:

```bash
python3 tools/mfg.py link-store
```

### First build and confirmation

One Lean build runs at a time on a machine, so build through the slot:

```bash
python3 tools/mfg.py with-slot --purpose "first build" -- lake build
```

```bash
python3 tools/mfg.py doctor
```

The first build of the library takes a while. Setup is finished when `doctor` prints "all checks passed". The full gate, `python3 tools/mfg.py check`, takes much longer and isn't part of setup.

### If the checkout is in Dropbox

`.git` and `.lake` must be excluded from syncing, and the check says when they aren't. On another machine, clone from GitHub: Dropbox doesn't deliver `.git`. An excluded folder loses its exclusion if it's deleted and made again.

### After setup

Point the person to [CONTRIBUTING.md](../../../CONTRIBUTING.md) for how a change gets in, and [AGENTS.md](../../../AGENTS.md) for the rules. `literature/` isn't in Git: each contributor keeps their own copies of the books and papers there.

## 2. Start a draft paper's project

A paper that isn't published is formalized in a private repository beside the library, never inside it. Read [docs/DRAFT_PAPERS.md](../../../docs/DRAFT_PAPERS.md) first: it is the rule book, and this section only automates its "Setting up" steps.

Ask the person for two things: the slug, such as `AuthorOther2026`, and where the drafts repository is or should be. The usual place is a folder beside the library's checkout.

```bash
python3 .claude/skills/setup/scripts/setup.py new-draft AuthorOther2026 --repo ../my-drafts
```

This:

- creates the repository if it isn't there, with `git init`, a `.gitignore`, a `README.md` and an `AGENTS.md` pointing at the library's rules. It adds no remote;
- copies `docs/draft-template/` to `<repo>/<Slug>/`, renames the `Slug` folders, and fills in the slug and the path to the library in `lakefile.toml`;
- copies `lean-toolchain` and `lake-manifest.json` from the library;
- excludes the package's `.lake` from Dropbox, if it is in Dropbox.

It refuses a slug of the wrong form, a package that already exists, and a repository inside the library's checkout.

Then build the package from its own folder, after the library is built. It uses the library's Mathlib, and downloads nothing:

```bash
python3 ../../Lean4MFG/tools/mfg.py with-slot --purpose "draft" -- lake build
```

When the library's Mathlib pin changes, copy the two files again.

### Privacy, which is the point of the separate repository

- **Nothing in the library may name a draft:** not its slug, title, unpublished claims, or a result as coming from it. That includes commit messages, branch names, notes, tasks and this conversation's files in the library. Run `new-draft` and say nothing about it in the library.
- A private remote is the person's decision. Offer the command the script prints, and let them run it. Never make the repository public, and never push it unasked.
- Don't hand draft work to a tool or agent that works from a clone of the library, and don't paste a draft's text into outside services.
- Co-authors decide who may see the drafts repository.

### What to do in the new package

1. Put the draft's source in `paper/`, and record the version in `paper/VERSION.md`.
2. Write the statements under `Challenges/Drafts/<Slug>/`, standing alone, importing Mathlib and TauCeti only.
3. Prove them under `lean/Drafts/<Slug>/`, following the draft's own proof. Each departure goes in `FINDINGS.md`.
4. Sort every lemma the draft uses as in "Identifying what belongs in the library", and list the general ones in `GENERAL.md`. Those are contributed to the library by an ordinary pull request that cites a public source only.
