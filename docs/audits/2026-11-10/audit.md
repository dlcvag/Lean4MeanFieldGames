# Project audit, 2026-11-10

**Auditor:** Codex, with three parallel read-only reviewers.

**Scope:** repository structure, plans, workflows, helpers, safeguards, records, and maintainability. No Lean compilation, kernel replay, proof execution, or full test suite was run. This is not a mathematical fidelity certification.

**Starting commit:** `00b91d4e0d7716136d8eb07381f71b87c1794ee9`, on `main`, with existing uncommitted work. The checkout remained active during this audit: other activity advanced it through `b6bb1b6` and `856e701` and changed review files. Findings identify the inspected files and functions; measurements below describe the audit snapshot, not an immutable release. Existing files were not edited by this audit. This report is its only workspace addition.

## Verdict

The project has a coherent architecture and substantially more implementation than its published catalogue shows. Static structure, dependency, import, source-policy, and registry checks passed, but several helpers do not enforce the guarantees their documentation promises. Fix the cache and review-record integrity issues, and close the gap between completed implementations and public contracts, before expanding unattended work or treating progress summaries as complete.

The principal bottleneck is now integration and review: implemented results can disappear from the intake process, the dependency-pin change has invalidated approvals, and current planning documents still describe an earlier project. More parallel proof work alone will not resolve those problems.

## Findings

### 1. An export can mark changed inputs as already checked

**Severity:** high. **Area:** workflow correctness. **Status:** reproduced in isolation; no occurrence established in this checkout.

**Evidence:** `tools/mfg.py:630–638`, `finish_export`, receives the digest captured before export but writes `inputs.sha` using the inputs present when export finishes. The subsequent mismatch test controls only the in-memory `EXPORTED` entry. `ensure_current`, at `tools/mfg.py:714–721`, trusts the on-disk marker.

An in-memory reproduction supplied results for `OLD_INPUTS`, changed the mocked current hash to `NEW_INPUTS`, and called `finish_export`. It wrote `NEW_INPUTS` to the marker. A subsequent `ensure_current` requested neither rebuilding nor exporting. No compiler or real workspace file was involved.

**Why it matters:** an edit during the operation can associate old declarations and check results with new source. Fingerprints and reviews computed from those exports can then describe an earlier formal statement while the helper believes the cache is current. The repository's actual concurrent editing makes snapshot consistency operationally relevant, although it does not prove this race has happened.

**Suggested action — tooling maintainer:** capture one digest across the build/export operation; refuse or restart if inputs change; publish the export files and their matching marker atomically. Add a regression test covering an edit during export and the next fresh process reading that cache.

### 2. Recording one review can commit unrelated unfinished work

**Severity:** high. **Area:** workflow correctness. **Status:** reproduced in a temporary repository.

**Evidence:** `tools/mfg.py:887–899`, `commit_records`, stages entire `reviews/` and `refutations/` trees, all tracked changes under `tasks/`, `vault/`, and `docs/ledger.csv`, and then commits the whole existing index. Its docstring promises that other changes are left alone.

An isolated Git fixture confirmed that an intended single-review operation also committed an unrelated comparison, a tracked vault edit, and a previously staged tool change. At audit start, `reviews/Conjugate-Sum.comparison.md` was already dirty, illustrating the kind of unfinished work exposed to this behavior. This audit did not invoke record-committing commands in the project.

**Why it matters:** unrelated drafts can acquire a misleading review/approval commit message and become committed without their own completion or checks. The current test at `tests/test_landing.py:528` protects an untracked vault file; it does not cover unrelated tracked or pre-staged edits.

**Suggested action — tooling maintainer:** commit an explicit list of files owned by the operation, isolate it from the caller's staging area, and preserve unrelated changes. Test both tracked dirty files and already staged files, including another auditor's comparison.

### 3. Completed implementation tasks can bypass public-contract intake

**Severity:** high. **Area:** organization and workflow. **Status:** observed.

**Evidence:** 27 completed tasks have empty `note`, `challenge`, and `module` fields and the instruction “Propose statements in docs/proposals and prove them; statements go onto main for audit.” There are 69 note-less task records whose notes mention proof, including unfinished work.

For example, `tasks/ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE.toml:6–20` is done. Its production module advertises main declarations and contains the weak maximum principle, its zeroth-order variant, and Dirichlet uniqueness at `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean:582`, `:640`, and `:717`. There are no PDEBase vault notes and no corresponding elliptic challenge directory. Completed `BV-COAREA`, `CONVEX-MINIMAX`, and `BOX-TRACE` similarly contain headline results without matching references in the vault, challenges, or ledger.

The gap is structural:

- `tools/coherence.py:362–384` checks unnoted `Spec` declarations and already registered notes/targets, not the advertised headline results of these production modules.
- `tools/mfg.py:1523–1551`, `notes_proved` and `landing_blockers`, iterate existing note records.
- `tools/mfg.py:1555–1574`, `close_tasks`, can close a packet task that has no note without checking a public proof contract.
- Several packet instructions explicitly request proof before audit, despite the statement-first order in `plan.md:498–506`.

**Why it matters:** implementation completion is mistaken for completion of the whole result workflow. Such results never appear as awaiting transcription or audit. The statement-first contract is not enforced for them, and the ledger understates actual implementation. This is not evidence that those proofs are mathematically wrong.

**Suggested action — planner and tooling maintainer:** inventory the 27 completed packets, create explicit contract-integration follow-ups, and distinguish “implementation complete” from “public result complete.” Require declared headline targets to resolve to notes/challenges before landing, or give genuinely experimental work an explicit, recorded exemption. Do not require notes for every internal lemma.

**Person's decision:** if exploratory proof-first packets are intended to remain a supported workflow, document that exception and its boundaries in the authoritative plan. The current contradictory instructions should not decide the policy implicitly.

### 4. Review fingerprints still omit required paper source correspondence

**Severity:** high. **Area:** review integrity. **Status:** recurring, confirmed implementation gap.

**Evidence:** `tools/project.py:277–301` hashes the Statement, dependency pins, Mathlib-restatement claim, and formal declarations/closure. `tools/coherence.py:277–279` supplies these without paper-registry context. The fingerprint omits the paper's source version and recorded correspondence, expressly required by `plan.md:192–198`. Source lists and Fidelity text also do not participate.

The same omission was reported in the November 1, 2, and 3 audits. `pending_decisions.md`, item 9, still proposes a separate Fidelity digest.

**Why it matters:** a paper source or its claimed relationship to the formal result can change while an old audit remains valid. This undermines the evidence for correspondence even if the formal statement itself is unchanged.

**Suggested action — tooling maintainer:** include the required source identity and correspondence in the review inputs, with regression tests for changes to each. Preserve the distinction between proof checking and source fidelity.

**Person's decision:** settle whether Fidelity/source-prose edits invalidate only the agent audit through a separate digest. That policy choice remains open; implementing the already required paper source coverage does not depend on it.

### 5. Audit recording and comparison evidence do not share one enforced verdict

**Severity:** high. **Area:** review integrity. **Status:** one reproduced acceptance gap and one observed historical inconsistency.

**Evidence:** direct `audit`, at `tools/mfg.py:1156–1170`, checks that a comparison exists and has an acceptable binder table, then records an agent pass. It never requires `Verdict: PASS`. By contrast, `audit_collect` checks the verdict at `tools/mfg.py:2202–2206`.

An isolated, mocked call with `Verdict: FAIL` and a valid all-`source` binder table returned success and called the passing-review recorder. A comparison can legitimately fail on its conclusion or definition while every premise passes the binder classification, so table validation cannot substitute for verdict validation.

Separately, `reviews/Infimal-Convolution-Subgradient.json` contains agent and human approvals pointing to a mutable comparison path. The present comparison says `Verdict: FAIL` at line 42 and identifies excess premises; the record contains no withdrawal. History matters: the comparison was PASS when the agent record was committed at `4fca6d1`; the FAIL version was committed later at `344faa7`. This does **not** establish that the actual FAIL comparison was accepted by the direct audit command. It establishes that the evidence at a recorded path can later contradict the record. The stored ledger now marks this item stale, so this is not a claim of current publication.

**Why it matters:** there is no single invariant connecting the accepted verdict, exact comparison text, and review record. A passing record can be attached to failed or subsequently replaced evidence.

**Suggested action — tooling maintainer:** require an unambiguous PASS in the common recording function, store a digest or immutable version of the comparison, and record failed re-audits/withdrawals explicitly. Present the exact recorded comparison in the review interface. Keep historical PASS and later FAIL evidence separately rather than overwriting the only path.

### 6. Current plans contain operationally contradictory instructions

**Severity:** medium. **Area:** organization. **Status:** observed, recurring.

**Evidence:**

- `plan.md:860` still calls the torus model provisional, says no public Sobolev definition depends on it, and leaves density/cylinder traces open. Its own `plan.md:1029` records adoption on 3 November, and the specifications and corresponding implementation now exist.
- `paper_registry/ROADMAP.md:47–58` describes several available functional-analysis, torus, variational-inequality, and cylinder ingredients as missing or sibling-only.
- `paper_registry/ROADMAP.md:82` calls for the Evans–Gariepy reinventory, while the current registry and `docs/BOOK_COVERAGE.md:3–14` point to its completed 223-row inventory.
- `docs/EXTERNAL_SOURCES_PLAN.md:38` says to port TauCeti because Mathlib is the only dependency. `plan.md:1008` forbids porting TauCeti, and `lakefile.toml` now depends on it.
- The proposed order in `plan.md:865` and the roadmap still places GPS work ahead of stationary work, while the roadmap also records the owner's stationary-then-Gomes–Üçer priority.
- The entry-point claim that no PDE theorem exists is no longer a reliable implementation description: the elliptic module in finding 3 exists, though it has not entered the public catalogue.

**Why it matters:** contributors can follow a current-looking document into duplicate work, a prohibited reuse route, or the wrong priority. The plan's precedence rule resolves authority but does not prevent wasted effort.

**Suggested action — maintainer:** reconcile current-state and work-order sections, mark superseded source plans prominently, and distinguish implementation, public contract, audit, and publication status. Keep historical analyses as records rather than current directions.

**Person's decision:** reaffirm priorities only where the recorded decisions genuinely conflict. Updating factual availability claims needs no new mathematical decision.

### 7. The statistics helper reports zero proved theorems while omitting 167 checked-proof records

**Severity:** medium. **Area:** helpers and progress reporting. **Status:** reproduced from the stored ledger.

**Evidence:** `.claude/skills/project-stats/scripts/stats.py:19,45,54,194–203` (also available through `.agents/skills/`) counts exact display labels. Its read-only `results()` reported 0 Proved, 0 In progress, 40 Queued, and 0 False across 207 theorem rows. The remaining 167 rows have `formal_evidence = "proof checked"` and display label `Proved (wording under review)`. They disappear from the headline and displayed chapter counts. `Imported` is absent from the category list too.

The helper's freshness heuristic at lines 47–49 considers only Lean/challenge/note modification times, omitting other inputs such as exporter changes, pins, and reviews. It reported `ledger_may_be_stale = false` even though the actual export input marker did not match current inputs. The November 3 audit already identified the proof-count issue.

**Why it matters:** review invalidation looks like the loss of mathematical progress. The categories do not add up, and the freshness signal does not track the actual cache contract.

**Suggested action — helper maintainer:** count structured formal evidence, review state, and origin separately. Report proved-but-under-review and imported results explicitly. Reuse the actual input-freshness check in a non-building mode and label stored counts honestly when it fails.

### 8. Manual task-selection routes bypass the attempt limit

**Severity:** medium. **Area:** workflow limits. **Status:** reproduced latent bug; no exhausted unfinished task observed.

**Evidence:** `tools/mfg.py:1817–1818`, `dispatch_refusal`, returns immediately for a manual system before checking terminal task status or the three-attempt limit at lines 1824–1828. `next_task`, lines 1708–1744, also has no attempt-limit check.

Isolated probes showed manual dispatch accepting claimed, done, and refuted task records at three attempts; `next_task` offered an exhausted task. There are 138 manual packets. The two current task records at three attempts are both done, so this audit does not claim an observed fourth attempt.

**Why it matters:** the promised limit depends on the entry point rather than the task. Standing prompts using `next --loop` can bypass the decision point described in `plan.md:850` and `delegated/README.md`.

**Suggested action — tooling maintainer:** centralize task eligibility checks and apply them before either starting a process or issuing a manual-work prompt. Test exhausted and terminal tasks across all routes.

### 9. Paper-coverage helpers accept unverified derivations and obsolete inventory reviews

**Severity:** medium. **Area:** publication integrity. **Status:** reproduced latent bug; no current false coverage claim demonstrated.

**Evidence:** `tools/book.py:154–161`, `covers`, accepts a generalized or mismatching entry whenever `derivation` is a nonempty string and the referenced note is admitted. An isolated call with `derivation = "This.Is.Not.A.Declaration"` returned true. `tools/mfg.py:434–441` does not resolve or verify that derivation.

At `tools/book.py:171`, any nonempty `inventory_reviewed_at_sha` removes the unreviewed-inventory caveat, even when it differs from `source_sha256`. The current registries contain neither nonempty derivations nor reviewed inventory hashes, so these paths have not been shown to inflate present coverage.

**Why it matters:** the implemented publication path is weaker than the checked-corollary and source-version requirements in plan section 10. This will matter when papers start claiming coverage.

**Suggested action — book/tooling maintainer:** resolve derivations to checked, reviewed declarations whose conclusions establish the intended correspondence. Require inventory review against the current source hash. Add negative tests before enabling full-paper claims.

### 10. Provenance records omit committed adaptations, and one source identifier is malformed

**Severity:** medium. **Area:** conventions and traceability. **Status:** observed.

**Evidence:** `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean:17–18` explicitly identifies an EllipticPDE adaptation, but prints the 46-character identifier `0ccb4cf910ea8f14c63247863247869d2f640203e03a4f` as its commit. `lean/AnalysisBase/Sobolev/MorreyC1.lean:26–29` identifies adaptations from EllipticPDE and DeGiorgi and gives the plausible 40-character EllipticPDE counterpart. These files are committed, and both retain attribution headers, but neither is listed in the port table in `NOTICE.md:9–18` or the consolidated port log.

**Why it matters:** a later maintainer cannot reliably reconstruct the claimed source revision or discover these ports from the project's provenance index. This is a traceability finding, not a legal conclusion.

**Suggested action — maintainer:** verify the actual source commits, correct the malformed identifier, and complete the required notice/log entries. Do not infer that existing adaptations must be deleted merely because the current policy favors dependencies.

## Earlier findings

The newest preceding report, `docs/audits/2026-11-03-2.md`, was a scoped dependency assessment. Its three principal findings remain useful planning constraints:

| Earlier finding | Assessment in this audit |
|---|---|
| Name the exact target and distinguish conditional results from full existence | Still applicable; the missing public-contract intake makes that distinction harder to track. |
| First-order periodic infrastructure does not supply every higher-order/boundary tool | Still applicable. Additional BV, box, and PDE implementations now exist, but their existence is not a certification of complete paper prerequisites. |
| Proposed mathematical shortcuts are not completed dependency reductions | No new certification attempted; retain the distinction. |

Follow-up on the broader November 2 report and November 3 readiness assessment:

| Earlier issue | Current assessment |
|---|---|
| Weak-solution integral can be vacuously zero | The specific omission is repaired in source: `lean/Papers/FerreiraGomesUcer2025/Spec/Solutions.lean:97–114` now conjoins integrability for every test with the inequality. Its note discloses the finite-integral interpretation and counterexample repair. This is a textual verification, not a fresh equivalence audit or existence proof. |
| Paper-source/Fidelity fingerprint omission | Still open; finding 4. |
| Seven historical proved tasks left open | Those seven are now done. The newer issue is the distinct proposal-to-contract gap in finding 3. |
| Registry outside validation | Substantially addressed: the static registry validator passed, including locally available source hashes. Full literature navigation and paper-coverage semantics remain separate concerns. |
| Stale instructions | Still open; finding 6. |
| Missing Minkowski/Young/reflexivity/VI provenance | Those named omissions are addressed in `NOTICE.md`. New adaptation omissions are in finding 10. |
| Concrete MFG operator and main existence integration | Still an application milestone; no completed headline MFG existence result is established by the catalogue inspected here. |
| Classical uniqueness target lacks a formal contract | No matching public uniqueness contract was found. The existing MFG notes concern Hamiltonian bounds, not this target. |
| GU regularized existence precedes full BV weak existence | Remains a useful target boundary; this audit did not re-prove or re-estimate that route. |

## Progress and bottlenecks

These are **recorded or textual counts**, not fresh proof-checking results. The existing export marker did not match current inputs, so it was deliberately not refreshed. Directly reading the existing export files and recomputing coherence in memory produced no note/global problems and matched the stored ledger at that point; that establishes consistency with the stored export, not freshness against Lean source. Concurrent reviews continued afterwards.

| Measure | November 3 assessment | Audit snapshot |
|---|---:|---:|
| Vault/ledger notes | 130 | 244: 207 theorems, 37 definitions |
| Theorem notes recorded as proof checked | 37 | 167 |
| Theorem notes recorded as stated, without checked proof | 66 | 40 |
| Items admitted in stored book status | 25 | 0 |
| Ready for a person's approval / waiting for an audit before that queue | 31 / 44 | 52 / 191, using stored formal exports and then-current reviews |
| Notes lacking a current agent audit | Not separately reported | 192, including the audit-only case outside the human queue |
| Library Lean lines, including roots | 14,511 | 43,624 in 111 files |
| Tool lines, Python plus Lean | 4,253 | 5,208 |
| Python test source lines | Not reported | 3,634 in 7 files |
| Task records done / claimed / open | 48 / 63 / 4 | 236 / 105 / 9 |
| Local branches not merged into main | 0 | 3 |
| Delegated packets / existing clones | Not comparable | 183 / 183 |
| Packet task sets not all done | Not comparable | 79; 22 of these clones have reports |

The zero book count is consistent with review invalidation after the dependency-pin change; it does not mean the 167 recorded proofs disappeared. The ledger reports 203 stale reviews and 41 pending ones. A current publication count requires refreshing and checking the formal state in a separately authorized build session.

Of 105 claimed task records, 98 had passed the helper's 24-hour lease and 7 had not. This is a record/lease observation, not a claim that 98 processes are stalled or that 7 agents are running. None of the unfinished tasks had reached three attempts. Every inspected delegated clone was on its expected `work/<ID>` branch. Reports in unfinished clones indicate a collection/integration queue, not automatic readiness to land.

The three unmerged local branches were `work/FGU-AUDIT-FIX`, `work/GU-HAMILTONIAN-BOUNDS`, and `work/SPEC-SOBOLEV-BV`; their names alone do not establish how much useful unlanded work remains. At measurement time there were 808 commits ahead of the locally recorded upstream reference. Local-only landing is intentional, and no fetch or push was performed, so this is not a remote freshness or loss finding.

The work order should now emphasize completing the public interfaces for available implementation and reviewing the actual paper consumers. Continue the recorded stationary-then-GU priority unless the owner changes it. Do not turn all reference-book coverage into a prerequisite for a first MFG result. The substantial increase in mathematical source relative to tooling is encouraging, but the catalogue and review backlog prevent the raw line or task counts from being a reliable measure of completion.

## Additional observations

- **Useful controls are present:** separate worker clones, disabled pushing, packet path allowlists, trial merges, fast-forward landing, independent auditor-family checks, and separate formal-evidence/review/publication fields. The report's findings concern specific gaps in those controls, not the absence of an architecture.
- **Export size deserves measurement:** the existing `production.json` was 2,324,756,173 bytes and `challenges.json` 2,810,727,100 bytes, about 4.78 GiB combined. `tools/mfg.py:724–728` reads and parses both wholesale; fingerprints serialize closures again. Normalize shared declaration/closure data and profile peak memory before scaling the catalogue. No out-of-memory failure was observed or inferred.
- **File-size debt is localized:** seven production Lean files exceed the approximate 1,000-line guideline; `BoundedVariation/SobolevInequalities.lean` is 1,992 lines. Split them when doing related maintenance; this is lower priority than correctness and intake.
- **Publication scope remains conservative:** all 21 registry findings are still open; none is marked confirmed by an author. The static registry check passed for all 15 registered source files available locally. No new source-error judgment was made.
- **Known unfinished infrastructure is not itself a defect:** there is no CI workflow, shared tokenized claims, messaging command, or complete unattended queue. The plan acknowledges local operation. Those capabilities should not be described as already enforcing cross-process coordination.
- **Before concurrent unattended dispatch:** budget/live-run checks and spawning/logging currently have no common reservation lock (`tools/mfg.py:1788–1804,1841–1872,2151–2178`). Simultaneous callers can pass the same preconditions. This is a static concurrency concern, not an observed budget overrun.

## Recommended order of follow-up

1. Repair cache publication, operation-scoped commits, and common audit-verdict/evidence validation; add focused regression tests for the reproduced failures.
2. Restore the missing public-contract intake for completed packets, then reconcile plans and progress counts against those distinct stages.
3. Implement required paper-source fingerprinting; ask the owner only for the unresolved Fidelity-invalidation and exploratory-work policy choices.
4. Complete provenance records and manual-queue eligibility checks. Before publishing paper coverage, enforce checked derivations and source-matched inventory reviews.
5. In a separate session permitting builds, regenerate and verify the formal state, process the resulting review queue, and measure export memory/time. This audit has not done those operations.

## What was checked, and what was not

Read the full authoritative plan, current decisions/corrections, book map, roadmap, setup and delegation documentation, previous audits, core Python helpers, relevant tests, the Lean checker/exporter source as text, selected contracts and module headers, registry records, review evidence/history, task packets, and delegated-clone metadata. Inspected the initial uncommitted changes as part of the current working snapshot.

Executed only read-only repository operations and Python checks with bytecode writing disabled: command help, source/import/dependency/structure/registry validators, case-collision checks, metadata/count extraction, stored-export coherence reconstruction, statistics extraction, and Git inspection without optional locks for the clone inventory. The five static validators and case-collision check returned no problems. Separate reviewers used in-memory mocks and a temporary Git fixture outside the workspace to reproduce the helper defects. Those probes did not execute Lean or write project records.

Did **not** run the audit snapshot script, `lake`, Lean checkers, `mfg.py check`, refresh/generation/book commands, approval/audit-recording commands in this repository, dispatch, collection, landing, a full test suite, or PDF rendering. No network source retrieval, complete mathematical correspondence audit, independent replay, benchmark, or remote-state verification was attempted. No existing proof, specification, task, review, source, configuration, generated artifact, or budget was changed by this audit; no commit or push was made.

A content-hash baseline covered 2,024 existing tracked/untracked nonignored files. Later differences were confined to concurrent review activity; the initial exporter/review-interface edits were also committed by other activity while retaining their inspected contents. Those changes were left alone. Because the checkout was live, this report does not claim that the workspace as a whole remained frozen.
