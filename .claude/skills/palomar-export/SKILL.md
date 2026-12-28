---
name: palomar-export
description: Export a paper formalized in Lean4MFG as a standalone project in the form of a Palomar submission — its own folder and git repository beside this one, with Challenge.lean, Solution.lean, the proof dependency closure under one library folder, comparator.json, formalization.yaml, a README and a source manifest — by copying, never moving, files out of Lean4MFG. Use this whenever someone asks to export, extract or package a formalized paper, to make a standalone or self-contained formalization, to prepare Palomar files or a Palomar submission, or to put a paper in Lean4MFG-Palomar, even if they don't say "Palomar". It isn't for formalizing the paper, for landing work, or for the deformalization document, which is the `deformalization` skill.
---

# Standalone export of a formalized paper

A paper's proofs in Lean4MFG depend on the library by path. A standalone export is a folder that
builds without Lean4MFG: the paper's statements, its proofs, and exactly the library modules
those proofs import. Exports live beside this repository, in `../Lean4MFG-Palomar/<Slug>/`, each
its own git repository. The layout follows `../Lean4MFG-older/stationary MFG/palomar-submission`.

**Copy, never move.** Nothing in Lean4MFG is changed. The source of truth stays here; the
export is regenerated from it, never edited by hand.

## Before you start

Export only what is finished. In `docs/ledger.csv`, every target of the paper should be
`Proved`, with `check_result` `pass` and `review` `approved`. If some aren't, say which and ask
before exporting. The library and the paper's package must have no uncommitted changes: the
script refuses otherwise, because the manifest names one commit.

Never name a draft or unpublished paper's export inside Lean4MFG.

## Steps

1. **Run the script.** Choose a short library name for the paper, such as `RankingMFP`.

   ```bash
   python3 .claude/skills/palomar-export/scripts/export.py <Slug> --lib <LibraryName>
   ```

   A paper with more than one challenge, such as its main results and a supplementary one, needs
   `--config MainTheorems`, and the README then says what the other challenge holds.

   It reads the challenge's configuration in `examples/<Slug>/Challenges/`, follows the
   solution module's imports, and writes into `../Lean4MFG-Palomar/<Slug>/`:

   | File | Contents |
   |---|---|
   | `Challenge.lean` | The paper's challenge, byte-identical |
   | `Solution.lean` | Imports the module that gathers the proved targets |
   | `<LibraryName>/` | The paper's modules, and the library modules they import under `<LibraryName>/AnalysisBase/` and so on, with only `import` lines changed |
   | `comparator.json` | The targets and permitted axioms, from the challenge's configuration |
   | `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | The same pins as Lean4MFG, without dependencies the closure doesn't use |
   | `reference/source-manifest.json` | The source commit, and each file's path and hash here and there |
   | `verification/Axioms.lean` | One `#print axioms` for each target; `verification/` is ignored by git |
   | `LICENSE`, `.gitignore` | |

2. **Link the Mathlib store and build**, through the build slot. Never run `lake update` or
   `lake exe cache get` here: the shared store already has this Mathlib built.

   ```bash
   mkdir -p .lake && ln -s ~/WorkLocal/lean4mfg/mathlib-store/<store folder> .lake/packages
   ```

   The store folder is the one `.lake/packages` links to in Lean4MFG. Then, from the export:

   ```bash
   python3 <Lean4MFG>/tools/mfg.py with-slot --purpose "<Slug> standalone export" -- bash -c 'lake build > verification/build.log 2>&1; lake env lean verification/Axioms.lean > verification/axioms.log 2>&1'
   ```

   A full build compiles every copied module, since the module names are new. Expect half an
   hour or more, and run it in the background.

3. **Read the logs.** The build must end with no error. The only `sorry` warnings allowed are
   in `Challenge.lean`, one for each target. Every line of `axioms.log` must list only
   `propext`, `Classical.choice` and `Quot.sound`.

4. **Write `formalization.yaml` and `README.md`**, following the stationary-MFG submission's:
   - `formalization.yaml`: the project's name and description, authors and maintainer, licence,
     arXiv and MSC classes (from the paper's source), the source paper and exactly which
     results are formalized, the relation to Lean4MFG, the scope, how the work was automated,
     and the divergences. Take the divergences from the "Stated divergences" and "Decisions"
     of the paper's `DESIGN.md` and from its findings in `paper_registry/<Slug>.toml`.
   - `README.md`: what the repository contains, the verification status, the mathematical
     content with a table of the targets, conventions and divergences, the layout, where the
     source comes from, and how to build.
   - The verification status says only what was run, on what date: the build, the axioms, and
     whether the comparator ran. Never claim a comparator result, a Linux preflight, or a
     Palomar review or registration that didn't happen.

5. **Make it a git repository and commit**, in the export's folder: `git init -b main`, one
   commit, with the same author as Lean4MFG and the agent trailer. Don't add a remote and
   don't push: publishing is the owner's.

6. **Add a row** for the paper to `../Lean4MFG-Palomar/README.md`.

## The comparator

`lake comparator --config comparator.json` compares the Solution with the Challenge and replays
the proofs in the kernel. It needs Linux's `bubblewrap` sandbox. On macOS it runs only with
`--inadvisably-no-sandbox`, which the permission system may refuse to an agent. If it is
refused, don't look for another way to run it: say that the comparator hasn't run, give the
owner the command, and say so in the README. In Lean4MFG the same statements already pass
`mfg.py check`'s own comparison and kernel replay; that is evidence about Lean4MFG's copy, and
the README may say so, without calling it a comparator result for the export.

The model submission also has `.github/workflows/palomar-preflight.yml`. It names the GitHub
repository it runs in, so add it only once the owner has created that repository and told you
its name.

## After the library or the paper changes

Run the script again with `--refresh`. It copies the sources again and removes library files the
proofs no longer import. Then rebuild, read the logs again, update the README's status and date,
and commit. A deformalization beside the export (`deformalization/`, ignored by git) fails its
validation when the challenge changes, which is the signal to review it.

## Reporting

Lead with where the export is and whether it builds. Then: how many modules and lines, the
source commit and whether that commit is pushed, the axioms, what was not run (the comparator,
a preflight), and that nothing was pushed.
