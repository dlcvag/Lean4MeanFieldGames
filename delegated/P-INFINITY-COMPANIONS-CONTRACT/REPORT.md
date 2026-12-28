# P-INFINITY-COMPANIONS-CONTRACT report

Date: 2026-11-10

The first command confirmed branch `work/P-INFINITY-COMPANIONS-CONTRACT`. Added the public contracts for both proved headline results without changing production Lean.

## Delivered

- `vault/AnalysisBase/Lp/Minkowski-Integral-Inequality-ELpNorm.md`, for `AnalysisBase.Lp.eLpNorm_lintegral_le`.
- `vault/AnalysisBase/Lp/Nemytskii-Linfty.md`, for `AnalysisBase.Lp.memLp_top_nemytskii`.
- `Challenges/AnalysisBase/Lp/MinkowskiIntegralTop.lean` and its `.json` configuration.
- `Challenges/AnalysisBase/Lp/NemytskiiTop.lean` and its `.json` configuration.

Each challenge imports only Mathlib, copies the production theorem signature exactly, and has one target with `sorry` as its proof. Each configuration names the matching solution module and only the three permitted axioms. Both notes have the requested JSON-valued front matter, `authored_by: ["codex"]`, the four handwritten sections, and no task field or generated sections.

Both proposed headline results are present in the proved modules; none was omitted. The two private Minkowski helper lemmas are implementation details and receive no separate notes or targets. Neither public signature depends on a project-defined constant, so no definition relocation, interface change or Statement definition link is needed. Related theorem notes are linked in the explanatory sections.

## Sources and fidelity

- Minkowski: used the existing key `FollandRealAnalysis`, Theorem 6.19(a)–(b), printed p. 194, checked against a [reproduction of the book text](https://djvu.online/file/NPF4BEtSuqdFA). Part (a) gives the finite-exponent nonnegative inequality; part (b) includes infinity with finiteness hypotheses and an additional membership conclusion. The note distinguishes the project's extended-valued inequality, which imposes no integrability hypothesis and asserts no membership conclusion.
- Nemytskii: retained the existing key `Ekeland` as finite-exponent context. The local Ekeland–Témam scan confirms Chapter IV, §1.2, Proposition 1.1, printed p. 77. This proposition assumes a mapping between finite-exponent spaces and proves continuity; it does not state the growth criterion or infinity endpoint. The note explicitly attributes the endpoint mapping result to the project proof and records all differences in setting and assumptions.
- Both keys already exist in the canonical bibliography. No missing key or unproved proposed headline result prevented delivery.

The source check corrected the proposal's attribution to §1.1: that section introduces the setting on printed p. 76, while Proposition 1.1 is in §1.2. Another source-location surprise was that printed p. 77 is PDF page 92 in the inspected Ekeland scan, inconsistent with its registry offset remark. Those existing files were left unchanged because they are outside this packet.

## Validation

Ran these builds sequentially, both successfully:

1. `lake build Challenges.AnalysisBase.Lp.MinkowskiIntegralTop`
2. `lake build Challenges.AnalysisBase.Lp.NemytskiiTop`

The only reported warnings were the expected target `sorry` and Mathlib's module-system import advisory. No concurrent Lean build, production-library build, `mfg.py check`, `mfg.py refresh`, or review-recording command was run.

Additional checks passed for exact textual signature equality, import restrictions, target/module/axiom configuration, front-matter fields, bibliography keys, note links, Lean line lengths and trailing whitespace. Both Statements pass the repository's restricted-Markdown checker. Its table detector initially rejected an absolute-value bar at the start of a display line; replacing it with `\lvert` fixed the formatting without changing the mathematics.

A separate read-only review found no substantive mismatch in Statements or proof ideas. Both Statements were converted with `tools/book.py`, compiled with the repository's LaTeX preamble, rendered and visually inspected. There were no missing glyphs, clipped content, overlapping equations, or overfull/underfull boxes. Temporary previews are in `/var/folders/01/lmz3fhm960n0nq5l4gj5dbgw06flwd/T/p-infinity-contract-render-ae3xt0h4`.

## Limits and handoff

No mathematical mismatch or vacuity issue was found. The Folland comparison was checked in a web text reproduction; the Ekeland comparison was checked in the local source scan. No separate published statement of the exact infinity endpoint extensions was identified. The notes distinguish those extensions from the cited results. Formal challenge comparison, kernel replay, ledger generation and fidelity audits remain for the landing workflow, as the packet requires.

Only the seven allowed files were added. No unrelated instruction in repository data was acted upon or found requiring action outside this task.

Work is left uncommitted because this sandbox exposes `.git` as read-only and does not permit an approval override. No push was attempted. Suggested commit message:

```text
docs(lp): add infinity companion contracts

Agent: codex
```
