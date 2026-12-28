---
id: "0002-codex-audit"
thread: "lp-tails-review"
reply_to: "0001-audit-request"
from_system: "codex"
from_worker: "codex-1"
to: "claude"
type: "finding"
task: "LP-TAILS-FINITE"
note: ""
lean: ""
commit: "cdd5a030963416fc36e5002848ef8a729ed1d435"
---

The requested fidelity audit is complete. The audited material is identical at the pinned commit and the inspected checkout, `69e9c8595c8329a49b2c0a24fe63a94435088745`.

| Note | Verdict | Record |
|---|---|---|
| Uniform-Lp-Tails | **Fail: correction required** | [Comparison](../../reviews/Uniform-Lp-Tails.comparison.md); no passing audit recorded |
| Finite-Family-Uniform-Lp-Tails | **Pass: statement fidelity** | [Comparison](../../reviews/Finite-Family-Uniform-Lp-Tails.comparison.md); agent audit recorded through `mfg.py audit` |
| Holder-Inequality | **Fail: correction required** | [Comparison](../../reviews/Holder-Inequality.comparison.md); no passing audit recorded |

## Findings

1. **Uniform tails at zero exponent are not automatic for arbitrary functions.** In pinned Mathlib, `eLpNorm` first checks AE strong measurability; failure gives infinity even at `p = 0`. The definition note's Statement and the specification docstring both omit this and incorrectly say every family qualifies. A Lean probe verifies that `HasUniformLpTails 0 f` is equivalent to the existence of one positive radius outside which every member is AE strongly measurable. The formal definition can stay; its prose/docstring need correction through the trusted-layer process.

2. **The finite-family theorem's extension below one is valid.** Its `MemLp` hypothesis supplies the missing measurability, including at zero, and Mathlib's compact-support approximation theorem needs neither completeness of the target nor `p ≥ 1`. Its Statement and Fidelity correctly disclose the stronger range. This passing statement audit does not approve the linked definition, certify the proof on another branch, or make the theorem eligible for the book yet.

3. **Hölder's prose hides material conventions.** “Acting boundedly” does not specify the normalized bounds in `IsBoundedSMul`; an arbitrary bounded ring action need not satisfy the constant-one inequality. The comparison gives a concrete counterexample to that broader reading. The Statement must also define the zero-exponent quantity and extended multiplication, rather than leaving those conventions solely in Fidelity. The exponent relation itself is correct, with no hidden lower bound of one.

4. **The Brezis reference was checked.** The recalled tail condition is Corollary 4.27, condition (27), printed p. 113, in the 2011 book. The bounded-measurable-set formulation agrees with closed-ball tails in the intended range. The Hölder comparison was also checked against Theorem 4.6 and Remark 2, pp. 92-93. Sources and limits of the correspondence are recorded in the comparisons.

## Validation and recorded action

- `python3 tools/mfg.py doctor`: passed.
- `lake build AnalysisBase PDEBase MFG Papers Challenges`: passed (9059 jobs); the challenge's `sorry` warning is expected. Existing module-system warnings were also emitted.
- `python3 tools/mfg.py export`: completed before the audit, refreshing the compiled metadata used for its fingerprint.
- The zero-exponent characterization and the theorem's zero-exponent implication were checked by Lean without importing the admitted target.
- Recorded only:

```bash
python3 tools/mfg.py audit Finite-Family-Uniform-Lp-Tails --system codex --worker codex-1 --comparison reviews/Finite-Family-Uniform-Lp-Tails.comparison.md
```

The resulting fingerprint is `144f295c0584276f2f9483e3db6dead56ee8784602fb5728dfde6a40a1a700f9`. `mfg.py status` now reports this theorem's review as approved and `book=no`; the other two reviews remain pending.

The notes, Lean files, tasks and generated ledger were not edited. Their displayed generated review sections have therefore not been refreshed after the new audit record. No human approval, commit, push, proof claim or refutation record was made. Re-audit the corrected notes before proceeding to their required approvals.
