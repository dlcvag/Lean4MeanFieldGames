---
name: deformalization
description: Points to the deformalization skill, which now has its own repository. Use this whenever someone asks for a deformalization, a deformalization appendix or PDF, a human-readable account of what a challenge states, a blind reading of Lean statements, a declaration-by-declaration comparison of a challenge with its paper, or a document for a mathematician to check a challenge against the paper, even if they don't say "deformalization". It isn't for auditing a statement (the fidelity audit of section 7 of plan.md) or for the book of results.
---

# Deformalization of a challenge: moved

The skill has its own repository, with a search for Lean pitfalls, blind readings, comparisons with the
paper and conclusions by several models. **Don't write a deformalization with the script in this folder.**

1. **Find the skill.** Read the first of these that exists, and follow it:
   - `~/.claude/skills/deformalization/SKILL.md`;
   - `../deformalization/SKILL.md`, from the main checkout of Lean4MFG.

   If neither does, say so, and ask the owner for access to `https://github.com/dlcvag/deformalization`,
   which is private. Don't fall back on the script here.
2. **For a paper of Lean4MFG**, also:
   - The paper's source, with its path and hash, is in `paper_registry/<Slug>.toml`. Never compile inside
     `literature/`.
   - The notes in `vault/Papers/<Slug>/` state each declaration as mathematics, and record the reading that
     its Fidelity section chose. Use them when you write the human readings, never before the blind
     readings are done, and don't show them to a blind reader. Keep the two consistent.
   - The document holds the paper's text, which may be unpublished. **Never put it inside Lean4MFG.** For a
     paper exported with the `palomar-export` skill it goes beside the challenge, in a folder
     `deformalization/` that git ignores.

## The script that is still here

`scripts/deformalize.py` is the first version of the tool. It stays only because three documents made with
it (AlmadehBakaryanGomesUcer2026, AshrafyanGomes2026 and GomesUcer2026) name it in their instructions, and
validate with it. Use it only to validate those as they are. To change or rebuild one, use the new skill,
which reads their `paper_map.json`. Delete the script when all three have been redone.
