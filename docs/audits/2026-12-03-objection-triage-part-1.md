# Objection triage, part 1 (objected notes, first 41)

Date: 2026-12-03. Read-only triage of fidelity-audit objections for the 41 notes listed in `objected_part_aa`. Nothing was built, recorded or edited except this file. For each note I read the objecting comparison (recovered from git by its recorded checksum where the file has since been overwritten), the note, and the Lean and challenge files it names, and I checked the nine named branches for non-merge commits touching the note or its Lean (merges of `main` into a branch are ignored). Page numbers and sources are cited only as the comparisons give them.

Class meanings: prose = Lean and challenge right, only the note's text needs fixing; statement = the Lean or challenge is wrong, weak or has an excess hypothesis; ruling = needs the owner's decision.

Reading the table: "Fixed on main" means the fix is already in the working tree history on `main` and the objection is stale; "Possibly addressed on <branch>" means an unlanded branch changes the note or Lean after the objection date.

| Note | Chapter | Objecting family | Class | What is wrong | Proposed fix or question | Already addressed? |
|---|---|---|---|---|---|---|
| Ae-Nonneg-Of-Weakly-Tendsto | Lp | openai | prose | Unsourced project lemma lacked the `project-lemma` tag (section 7, 22 Nov); mathematics passed. | Add the tag (done). | Fixed on main: tag present; openai PASS recorded 30 Nov on the same fingerprint. |
| Box-C1-Face-Trace-Inequality | Sobolev | google | statement | `hp_top : p ≠ ⊤` excludes p = ∞ where the inequality holds; no reason given. | p = ∞ as its own statement (section 14 allows a separate endpoint result); the note cites it. | Fixed on main: `Box-C1-Face-Trace-Inequality-Top` (22349174, 28 Nov) and note pointer (4502b1ec, 30 Nov). Needs a google re-audit. Branches `repair/p-infinity-top`, `claude/lipschitz-traces` only merge main. |
| Box-C1-Poincare-Face | Sobolev | google | statement | `hp_top : p ≠ ⊤` excludes p = ∞ where the inequality holds; no reason given. | Same: separate p = ∞ statement, cited from the note. | Fixed on main: `Box-C1-Poincare-Face-Top` and note pointer (4502b1ec). Needs a google re-audit. Untracked `comms/box-c1-poincare-face-p-infty/` holds the original finding (now moot). |
| Box-C1-Poincare-Wirtinger | Sobolev | anthropic, google | statement | (both) p = ∞ omitted without reason although it holds (telescoping averages); (anthropic) also no `project-lemma` tag and not a specialization of the cited theorem. | p = ∞ companion statement; add the tag and the no-printed-source sentence. | Fixed on main by ac3724e0 (29 Nov, after both objections): `Box-C1-Poincare-Wirtinger-Top`, tag and note text updated. Top note has a google PASS (30 Nov). Needs re-audit of the finite-p note. |
| Box-C1-Slice-Holder | Sobolev | google | statement | `hp_top : p ≠ ⊤` excludes p = ∞ where the Hölder slice bound holds. | Separate p = ∞ statement, cited from the note. | Fixed on main: `Box-C1-Slice-Holder-Top` and note pointer (4502b1ec). Needs a google re-audit. |
| Box-Rellich-Subsequence | Sobolev | anthropic, google | statement | `hp : p ≠ ⊤` excludes p = ∞ although both sources include it and Arzela-Ascoli gives it; the note gives no reason. | Add a p = ∞ result (new proof by Arzela-Ascoli on the box: bounded value and Lipschitz bound give a uniformly convergent subsequence), as a separate `-Top` note and challenge, or drop `hp` if one proof covers both. Logged in SPEC_CHANGES. | No. Untracked `comms/box-rellich-subsequence-p-infty/` records the finding only; no branch changes the note or Lean. |
| Box-Rellich-Totally-Bounded | Sobolev | anthropic, google | statement | Same excluded endpoint p = ∞ for total boundedness. | Same: p = ∞ total-boundedness result via Arzela-Ascoli (new proof), separate note or merged statement. | No. Untracked `comms/box-rellich-totally-bounded-p-infty/`; no branch change. |
| Cone-Constrained-Lagrangian-Strong-Duality | Convex | openai | prose | Normed-space binders restrict the source's locally convex setting and the note did not say so. | Add a scope paragraph saying the note proves a restricted case (done). | Fixed on main: scope paragraph present; openai PASS 30 Nov on the same fingerprint. Also add the source's numbering slip (Proposition III.5.3) to a misprint file for Ekeland-Temam if not yet there. |
| Convex-NonnegCone | Lp | openai | prose | Note says `Lp ℝ 0 μ` is the zero subgroup (false) and lacked the `project-lemma` tag. | Correct the description of `Lp ℝ 0 μ`; add the tag (both done). | Fixed on main: text and tag corrected; openai PASS 30 Nov. |
| Cube-To-Torus-Sobolev-Element | Sobolev | openai | prose | Missing `project-lemma` tag; stale statement that `cubeToTorus` is outside `Spec/`. | Add the tag; update the location sentence (done). | Fixed on main: tag present; openai PASS 30 Nov. |
| Cube-Torus-Weak-Derivative-Equivalence | Sobolev | openai | prose | Bridge theorem has no printed source but lacked the tag and an explicit no-source statement; stale Spec location. | Same (done). | Fixed on main: tag present; openai PASS 30 Nov. |
| Cylinder-Poincare-Wirtinger | Sobolev | anthropic, google | statement | `hp_top : p ≠ ⊤` excludes p = ∞ although the same-constant inequality holds and both sources include it. | p = ∞ case with a new proof (telescoping averages along coordinates, as for the box), as `-Top` note or merged. | No. Untracked `comms/cylinder-poincare-wirtinger-p-infty/`; no branch change. |
| Cylinder-Rellich-Subsequence | Sobolev | google | statement | `hp : p ≠ ⊤` excludes p = ∞ although the note itself says value compactness holds there (Arzela-Ascoli). | p = ∞ result for cylinder sequences (new proof), or a documented counterexample if the time direction breaks it; the note's summary currently says only p < ∞. | No. Untracked `comms/cylinder-rellich-subsequence-p-infty/`; no branch change. |
| Cylinder-Sobolev-Max | Sobolev | openai | prose | Note attributed the maximum theorem to the product rule item of Evans-Gariepy and had no project-lemma disclosure. | Say it is a consequence of the chain-rule item plus linearity; tag `project-lemma` (tag is now present). | Fixed on main: tag present; openai PASS 30 Nov. Branch `claude/lipschitz-traces` only merges main. |
| Cylinder-Spatial-Poincare-Wirtinger | Sobolev | google | statement | `hp_top : p ≠ ⊤` excludes p = ∞ although it holds and both sources include it. | p = ∞ case with a new proof. | No. Untracked `comms/cylinder-spatial-poincare-wirtinger-p-infty/`; no branch change. |
| Essential-Supremum-Countable-Subfamily | Lp | openai | prose | Cited Bogachev theorem not in `literature/`, so the source claim could not be checked; note said 'exact match'. | Provide the book (now `literature/books/foundations/Bog07-Vol1.pdf` exists) and record the disclosed generalization (extended values, any sigma-finite space). | Fixed on main: openai PASS 2 Dec on the same fingerprint. `rulings/r3-r5-r6` (R5/R6) touches the Lean file but not this statement. |
| Essential-Supremum-Countable-Subfamily-Real | Lp | openai | statement | Excess hypothesis `Integrable B μ`: neither source asks for L1; excludes valid cases (f = 1/x on (0,1)). | Drop the hypothesis (owner ruling R6); no new proof, the argument never used it. | Possibly addressed on `rulings/r3-r5-r6`: 9754f177 (R6) drops it in Lean, challenge and note; openai PASS on that branch (3 Dec 03:49). Not on main yet. |
| Essential-Supremum-Directed-Increasing | Lp | openai | prose | Same: cited book unavailable locally; 'exact match' claim unverifiable. | Same as above (book now present; disclose generalization). | Fixed on main: openai PASS 2 Dec on the same fingerprint. |
| Essential-Supremum-Family-Exists | Lp | openai | prose | Same: cited book unavailable; note's 'exact match' ignores extensions (empty family, extended values). | Same as above. | Fixed on main: openai PASS 2 Dec on the same fingerprint. |
| Exists-Subseq-Weakly-Tendsto-Prod | FunctionalAnalysis | openai | prose | No source, but no `project-lemma` tag. | Add the tag (done). | Fixed on main: tag present; openai PASS 30 Nov. |
| Gronwall-Integral-Form | TimeSpaces | openai | prose | Missing `project-lemma` classification; the note's constant-function non-vacuity witness fails for some constants. | Tag; replace the witness by C exp(L(t-a)) (stated in the comparison). | Fixed on main: tag present; openai PASS 30 Nov. Branch `claude/lipschitz-traces` only merges main. |
| Hardy-Littlewood-Strong-Type | Lp | openai | prose | Cited Folland (Theorem 3.17b) not in `literature/` so the locator was unchecked. | Make the source available and check the locator, or cite the Sawano-Di Fazio-Hakim corollary the audit used. | Fixed on main: `Folland1999.pdf` now in `literature/books/foundations`; openai PASS 2 Dec. |
| Hardy-Littlewood-Weak-Type | Lp | openai | prose | Evans-Gariepy locator is the differentiation theorem, not a weak (1,1) maximal estimate; Folland unchecked. | Drop or correct the Evans-Gariepy citation; cite Folland (now local) and the Sawano source. | Fixed on main: note now cites Folland and Sawano corroboration; openai PASS 2 Dec. |
| Heat-Backwards-Uniqueness-Torus | Parabolic | openai | prose | Unprinted periodic analogue lacked the tag; note said Evans assumes C-infinity (source says C2 on the closed cylinder). | Tag; correct the source description. | Fixed on main (tag) and openai PASS 30 Nov. Also `claude/heat-c21-241a2d` (727ba077) changes the solution class to C²₁ and edits this note and Lean; openai PASS there (1 Dec). Not on main yet. |
| Heat-Classical-Solution-Interval | Parabolic | openai | statement | Joint `c2` field is excess: Evans's class is C²₁; counterexample /t-1/2/^(3/2) with f = u_t. | Replace `c2` by joint continuity of u, u_x, u_xx, u_t on the closed cylinder (no new proof, proofs used `c2` only for continuity). | Possibly addressed on `claude/heat-c21-241a2d`: 727ba077 does exactly this (owner chose 1 Dec); openai PASS there (1 Dec). Not on main. |
| Heat-Energy-Uniqueness-Torus | Parabolic | openai | prose | Unprinted periodic analogue lacked the `project-lemma` tag. | Add the tag (done). | Fixed on main (tag); openai PASS 30 Nov. Also touched by `claude/heat-c21-241a2d` (class change), with PASS there (1 Dec). |
| Hilbert-Schmidt-Compact | FunctionalAnalysis | openai | prose | Note called the forward direction 'Theorem 6.12' without saying the converse and uniqueness are omitted; misdescribed the source's setting. | Add the scope paragraph (done). | Fixed on main: scope paragraph present; openai PASS 30 Nov. |
| Hilbert-Schmidt-Expansion | FunctionalAnalysis | openai | prose | Corrected a false pointwise claim of the source but the misprint was not in the registry. | Row in the Friedman misprint list (done) and a `finding`. | Fixed on main: `paper_registry/misprints/Friedman1982.md` row 1 exists and the note cites it; openai PASS 30 Nov. |
| Interval-C1-Poincare | Sobolev | google | statement | `hp_top : p ≠ ⊤` excludes p = ∞ where the C1 bound holds. | Separate p = ∞ statement. | Fixed on main by ac3724e0 (29 Nov, after the objection): `Interval-C1-Poincare-Top`, google PASS 30 Nov. Needs a re-audit of the finite-p note. |
| Interval-H1-Hilbert-Space | Sobolev | openai | statement | Carrier `I : Set ℝ` is arbitrary; the source needs an open interval (counterexample: (0,1) minus rationals). | Restrict `I` to open sets (ruling R4); proofs adapt. | Possibly addressed on `rulings/r3-r5-r6`: a1f6fbf2 (R4) and 51749562 update Lean and note. Re-audit there (3 Dec) still FAILs on note prose describing the arbitrary-set version: prose left. |
| Interval-Neumann-Linfty-Bound | Elliptic | openai | prose | Acknowledged unprinted consequence lacked the `project-lemma` tag. | Add the tag (done). | Fixed on main: tag present; openai PASS 30 Nov. |
| Interval-Neumann-Sign | Elliptic | openai | prose | Same: missing `project-lemma` tag. | Add the tag (done). | Fixed on main: tag present; openai PASS 30 Nov. |
| Interval-Sobolev-Completeness | Sobolev | openai | statement | Carrier `I : Set ℝ` arbitrary rather than open; derivative uniqueness is lost. | Restrict to open `I` (R4). | Possibly addressed on `rulings/r3-r5-r6` (a1f6fbf2, 51749562). Re-audit there (3 Dec) FAILs only on note prose still describing arbitrary sets. |
| Interval-Sobolev-Density | Sobolev | anthropic | statement | Conclusion weakened from C^infinity to C^1 (title says Smooth). | Conclude `ContDiff ℝ ⊤` (proof already builds smooth convolutions); logged challenge change. | Possibly addressed on `refactor/r1-interval-representatives`: 9f62cbdb (29 Nov) changes challenge, Lean and note to C^infinity. Not on main; openai PASS 28 Nov. |
| Interval-Sobolev-Dual | Sobolev | openai | prose | Note gave no reason for excluding p = ∞ from the representation. | State that (L^infinity)* is not L^1, so the representation fails at p = infinity (done). | Fixed on main: reason present; openai PASS 30 Nov. A new openai FAIL on `rulings/r3-r5-r6` (3 Dec) concerns a different prose error (Remark 21 'excludes p = 1'). |
| Interval-Sobolev-Reflexivity | Sobolev | openai | statement | Carrier `I : Set ℝ` arbitrary rather than open. | Restrict to open `I` (R4). | Possibly addressed on `rulings/r3-r5-r6`; 3 Dec re-audit FAILs only on obsolete arbitrary-set prose. |
| Interval-Sobolev-Separability | Sobolev | openai | statement | Same arbitrary-set carrier. | Restrict to open `I` (R4). | Possibly addressed on `rulings/r3-r5-r6`; 3 Dec re-audit FAILs only on obsolete prose. |
| Interval-Sobolev-Space | Sobolev | openai | statement | Arbitrary `I : Set ℝ` as carrier of the Sobolev space (Smith-Volterra counterexample: only zero tests). | Open `I` (R4). | Possibly addressed on `rulings/r3-r5-r6`; 3 Dec re-audit FAILs on note prose still describing arbitrary sets. |
| Interval-Sobolev-Spaces | Sobolev | openai | statement + prose | (1) Arbitrary `I`; (2) `intervalSobolevZero` at p = infinity is presented as Brezis's, who does not define it. | (1) open `I` (R4); (2) disclose that p = infinity is the closure space, not the zero-trace space, or restrict the definition to p < infinity. | (1) possibly addressed on `rulings/r3-r5-r6`; (2) still open: the 3 Dec re-audit FAILs on exactly this prose. |
| Interval-Sobolev-Zero-Dual | Sobolev | openai | prose | No reason given for excluding p = infinity. | Add the reason (L^infinity dual) (done). | Fixed on main: openai PASS 30 Nov; also PASS on `rulings/r3-r5-r6` (3 Dec). |
| Interval-Sobolev-Zero-Dual-Bounded | Sobolev | openai | prose | Same missing reason for p = infinity. | Same (done). | Fixed on main: openai PASS 30 Nov; also PASS on `rulings/r3-r5-r6` (3 Dec). |

## Summary

Counts by note (one row per note; where two families objected, the classes agree except for Box-C1-Poincare-Wirtinger and Interval-Sobolev-Spaces, which carry a statement and a prose part and are counted once under `statement`): statement 19, prose 22, ruling 0. Total 41.

No objection needed an owner `ruling` as the row classification. Every fix is either text or already settled by an existing ruling or by section 14 (endpoints as separate results, rulings R4, R5, R6 on the rulings branch, the 1 December owner choice on the heat class).

### Statement rows, by kind of fix

p = ∞ endpoint (10):

- Box-C1-Face-Trace-Inequality: already done on main (separate `-Top` statement); needs re-audit.
- Box-C1-Poincare-Face: already done on main (separate `-Top` statement); needs re-audit.
- Box-C1-Poincare-Wirtinger: already done on main (separate `-Top` statement); needs re-audit.
- Box-C1-Slice-Holder: already done on main (separate `-Top` statement); needs re-audit.
- Box-Rellich-Subsequence: open: needs a new proof at p = ∞ (Arzela-Ascoli for the two Rellich notes; coordinate-telescoping for the cylinder Poincare notes), as a separate `-Top` note and challenge with a SPEC_CHANGES entry.
- Box-Rellich-Totally-Bounded: open: needs a new proof at p = ∞ (Arzela-Ascoli for the two Rellich notes; coordinate-telescoping for the cylinder Poincare notes), as a separate `-Top` note and challenge with a SPEC_CHANGES entry.
- Cylinder-Poincare-Wirtinger: open: needs a new proof at p = ∞ (Arzela-Ascoli for the two Rellich notes; coordinate-telescoping for the cylinder Poincare notes), as a separate `-Top` note and challenge with a SPEC_CHANGES entry.
- Cylinder-Rellich-Subsequence: open: needs a new proof at p = ∞ (Arzela-Ascoli for the two Rellich notes; coordinate-telescoping for the cylinder Poincare notes), as a separate `-Top` note and challenge with a SPEC_CHANGES entry.
- Cylinder-Spatial-Poincare-Wirtinger: open: needs a new proof at p = ∞ (Arzela-Ascoli for the two Rellich notes; coordinate-telescoping for the cylinder Poincare notes), as a separate `-Top` note and challenge with a SPEC_CHANGES entry.
- Interval-C1-Poincare: already done on main (separate `-Top` statement); needs re-audit.

Excess hypothesis or domain (8):
- Essential-Supremum-Countable-Subfamily-Real: unused `Integrable B μ` (R6); possibly addressed on a branch.
- Heat-Classical-Solution-Interval: joint `c2` stronger than Evans's C²₁; possibly addressed on a branch.
- Interval-H1-Hilbert-Space: arbitrary `I : Set ℝ` instead of an open set (R4); possibly addressed on a branch.
- Interval-Sobolev-Completeness: arbitrary `I : Set ℝ` instead of an open set (R4); possibly addressed on a branch.
- Interval-Sobolev-Reflexivity: arbitrary `I : Set ℝ` instead of an open set (R4); possibly addressed on a branch.
- Interval-Sobolev-Separability: arbitrary `I : Set ℝ` instead of an open set (R4); possibly addressed on a branch.
- Interval-Sobolev-Space: arbitrary `I : Set ℝ` instead of an open set (R4); possibly addressed on a branch.
- Interval-Sobolev-Spaces: arbitrary `I : Set ℝ` instead of an open set (R4); possibly addressed on a branch.

Weak conclusion (1):
- Interval-Sobolev-Density: C^1 where Brezis gives C^infinity; possibly addressed on `refactor/r1-interval-representatives`.

Other (0).

### Addressed-already tally

- Possibly addressed on an unlanded branch (statement fixes), 9 notes: Essential-Supremum-Countable-Subfamily-Real (`rulings/r3-r5-r6`, R6), Heat-Classical-Solution-Interval (`claude/heat-c21-241a2d`), Interval-Sobolev-Density (`refactor/r1-interval-representatives`), and six interval Sobolev carrier notes (`rulings/r3-r5-r6`, R4): Interval-H1-Hilbert-Space, Interval-Sobolev-Completeness, -Reflexivity, -Separability, -Space, -Spaces. Heat-Backwards-Uniqueness-Torus and Heat-Energy-Uniqueness-Torus are also touched by `claude/heat-c21-241a2d`, but their objection (a tag) is already fixed on main.
- Stale on main (fix already landed): the 5 p = ∞ notes with `-Top` companions, and 21 prose notes whose tag, scope or citation fix is in the note.
- Truly open: 5 p = ∞ statements (Box-Rellich-Subsequence, Box-Rellich-Totally-Bounded, Cylinder-Poincare-Wirtinger, Cylinder-Rellich-Subsequence, Cylinder-Spatial-Poincare-Wirtinger), and the p = ∞ disclosure in Interval-Sobolev-Spaces.

### Things worth knowing

- The input list says openai's latest record is an objection for 22 notes, but `reviews/<id>.json` for those notes ends with an openai passing record (30 Nov or 2 Dec) on the same fingerprint as the objection. The `missing` column also still lists openai and anthropic for them. Either the list was built from a different ref, or those pass records do not count for a reason I could not see without running tools. Check this before acting on the list.
- Branch `rulings/r3-r5-r6` already holds new Codex audits dated 3 Dec 03:24 to 03:49: six interval notes were re-objected there, but only for note prose that still describes the arbitrary-set carrier (or, for Interval-Sobolev-Spaces, the p = ∞ zero space, and for Interval-Sobolev-Dual a false claim that Remark 21 excludes p = 1). Their Lean statements passed.
- Several comparison files were overwritten by later audits, so the objecting text lives only in git history; I recovered it by matching the recorded checksum.
- No file contained text addressed to me.

