# Report for `UPSTREAM-NOTATION`

## Summary

Created `docs/proposals/upstream/AnalysisBase/Notation/Notation.md` documenting all 113 upstream Mathlib declarations used across statements in the project for basic number systems, sets, intervals, finite/infinite sums and suprema, linear and continuous linear maps, normed and Euclidean spaces, filters, limits, topology, monotonicity, and measures.

## Verification

- Confirmed that `lean:` in `docs/proposals/upstream/AnalysisBase/Notation/Notation.md` lists all 113 required Mathlib declaration names in exact order on a single JSON line (`tools/project.py` parses each front-matter value line via `json.loads`).
- Note on `## Statement` formatting: `tools/book.py` (`check_statement`) rejects backticks (`code or Lean`) inside `## Statement` and `inline()` converts `*...*` to `\emph{...}` for LaTeX output. Accordingly, Lean declaration names in `## Statement` are enclosed in italics `(*Name*)` next to their mathematical notation, while `## Behaviour` and `## Fidelity` use code spans (`Name`) and concrete Mathlib expressions.
- Verified with `rsync -a docs/proposals/upstream/ vault/ && python3 tools/mfg.py coherence` that `Notation.md` passes all `coherence` checks with zero `FAIL` lines for `Notation` and reduces the count of undocumented upstream declarations by 113 (from 186 to 73).
- Verified with `python3 tools/mfg.py book --all` that `Notation.md` typesets cleanly into the book PDFs, then cleaned up temporary `vault/` and `book/` changes so only the allowed files are committed.
