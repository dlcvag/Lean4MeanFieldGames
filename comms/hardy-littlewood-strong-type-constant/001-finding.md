---
id: "hardy-littlewood-strong-type-constant-001"
thread: "hardy-littlewood-strong-type-constant"
reply_to: ""
from_system: "claude"
from_worker: "claude-audit-1"
to: ""
type: "finding"
task: ""
note: "Hardy-Littlewood-Strong-Type"
lean: "AnalysisBase.Lp.hardy_littlewood_strong_type"
commit: "5ced3d5b"
---

During the fidelity audit of `Hardy-Littlewood-Strong-Type` (`AnalysisBase.Lp.hardy_littlewood_strong_type`), Claude objected for two reasons. The statement itself is true; nothing in it is false.

1. **Wrong citation.** The note cites Folland (1999), "Theorem 3.17(b), printed p. 96". Folland's Theorem 3.17 has no part (b): it is only the weak type (1,1) estimate. The strong-type bound is Corollary 6.35, printed p. 206 (PDF page 219 of `literature/books/foundations/Folland1999.pdf`), together with the remark there that $\|Hf\|_\infty \le \|f\|_\infty$.
2. **Constant dependence lost without saying so.** Corollary 6.35 gives $\|Hf\|_p \le C\,\frac{p}{p-1}\|f\|_p$ for $1<p<\infty$ with $C$ depending only on the dimension. The note states only "there exists $C>0$ depending on $p$ and $d$", which is weaker, and its Fidelity section doesn't disclose this. The note's own proof idea gives $C = (2^p p\,5^d/(p-1))^{1/p} \le 2\cdot 5^d\,p/(p-1)$, so the source's form is within reach.

Fix: either state the constant as $C_d\,p/(p-1)$ with $C_d$ depending only on $d$ (with $p=\infty$ separately or the factor read as 1), or keep the qualitative statement as a disclosed stepping stone; in both cases cite Corollary 6.35. See `reviews/Hardy-Littlewood-Strong-Type.claude.comparison.md`.

The companion note `Hardy-Littlewood-Weak-Type` passed, but its Fidelity section should also be corrected: it cites "Theorem 3.17(a)" (no parts exist; it is Theorem 3.17), and it says the book is not in `literature/`, which is no longer true.
