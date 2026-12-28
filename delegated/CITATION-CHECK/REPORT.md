# CITATION-CHECK Report

## Summary of Scope Checked

1. **Plan declaration citations (`docs/*_PLAN.md`, and the private finite-element proof plan):**
   - Checked all **35** plan files (`34` files matching `docs/*_PLAN.md` and the private finite-element proof plan).
   - Checked **2,740** backticked declaration/module citations (`835` explicitly prefixed with `Mathlib.`, `MeasureTheory.`, `TauCeti.`, `EllipticPDE.`/`EllipticPdes.`, `AnalysisBase.`, `PDEBase.`, or `MFG.`, plus `1,905` contextual citations attributed to Mathlib, `TauCeti`, or `lean/`) against `.lake/packages/mathlib/Mathlib`, `.lake/packages/TauCeti`, `vendor/`, `lean/`, and `examples/`.
   - Found **107** wrong citation entries (recorded in Section 1 of `docs/CITATION_CHECK.md`), including explicit confirmation of all `TauCeti` citations in `docs/GMT_PLAN.md` (`7` `TauCeti.*` names absent from pinned `TauCeti`, `1` under `TauCeti.W1p` instead of `TauCeti.Sobolev.W1p`, and `2` Mathlib declarations misattributed to `TauCeti`).
   - `28` `EllipticPdes.*` citations could not be checked in-clone because `EllipticPDE` is not in `.lake/packages/` and `vendor/` has only `README.md`.

2. **Book labels and pages in `lean/` docstrings:**
   - Checked **339** docstrings and module docstrings under `lean/` citing Evans–Gariepy (`99` mentions), Ekeland–Témam (`35` mentions), or Brezis (`222` mentions) against `EvansGariepy2015.pdf`, `EkelandTemam1999.pdf`, and `Brezis2011.pdf` in `literature/books/foundations/`.
   - Found **13** wrong citation entries across `12` Lean files (recorded in Section 2 of `docs/CITATION_CHECK.md`).

3. **Where we stopped:**
   - Did **not** stop early: completed **100%** of all 35 plan files and **100%** of all 339 book-citing docstrings across Evans–Gariepy (2015), Ekeland–Témam (1999), and Brezis (2011).

## Files Modified

- `docs/CITATION_CHECK.md`
- `delegated/CITATION-CHECK/REPORT.md`
