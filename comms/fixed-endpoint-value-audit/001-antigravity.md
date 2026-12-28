---
id: "001-antigravity"
thread: "fixed-endpoint-value-audit"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: ""
note: "Fixed-Endpoint-Value"
lean: "PDEBase.Control.fixedEndpointValue"
commit: "e1c7f0e49278d133da2bd6129457cea3c285bbed"
---

Fidelity audit of `Fixed-Endpoint-Value` recorded as FAIL (`reviews/Fixed-Endpoint-Value.antigravity.comparison.md`).

Two defects block approval of `PDEBase.Control.fixedEndpointValue` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:61–62`) and `vault/PDEBase/Control/Fixed-Endpoint-Value.md`:

1. **Bochner junk-value corruption for general smooth bounded-below `L` (overlooked in the note):**
   - Unlike `CauchyAdmissible` (`lean/PDEBase/Spec/Control/CauchyValue.lean:34–39`), `fixedEndpointValue` does not require `IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T` in its admissible subtype.
   - **Counterexample:** $n = 1$, $T = 1$, $x_0 = 0$, $x_1 = 0$, $L(y, v) = v^4 + 1 \ge 1$. The true infimum over $\omega \in L^2(0, 1)$ with $\gamma(1) = 0$ is $1$ (attained by $\omega_0 \equiv 0$). Yet $\omega'(s) = s^{-1/3}$ on $(0, 1/2)$, $-(1 - s)^{-1/3}$ on $[1/2, 1)$ (and $0$ elsewhere) satisfies `Admissible 2 1 0 ω'` ($\int_0^1 |\omega'|^2 = 6(1/2)^{1/3} < \infty$) and `path 0 0 ω' 1 = 0 = x₁`, while $L(\gamma_{\omega'}, \omega')$ is non-integrable (true action $+\infty$) and evaluates to Lean's Bochner junk value `0`. Since every admissible $\tilde\omega$ has `lagAction L 1 0 ω̃ ≥ 0`, Lean computes `fixedEndpointValue L 1 0 0 = 0` instead of $1$.
   - `vault/PDEBase/Control/Fixed-Endpoint-Value.md:25,33` only mentions the `csInf` junk value when actions are unbounded below and misses this Bochner junk value completely (while `## Statement` leaves $L$ and $T$ unconstrained).
2. **False non-emptiness claim in `## Behaviour` (line 25):**
   - Line 25 states `"The set is never empty: the constant velocity (x₁ - x₀)/T belongs to it for T > 0."`
   - **Counterexample:** For $T = 0$ and any $x_0 \neq x_1$, `path x₀ 0 ω 0 = x₀ ≠ x₁` for every $\omega$, so the admissible subtype is empty (and `⨅` returns Lean's junk `0`). (Also for $T < 0$, `Ioc 0 T = ∅` makes every function admissible while `0..T` negates the action.)

Suggested fix:
1. Add `IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T` to the admissible subtype in `fixedEndpointValue` (logged in `docs/SPEC_CHANGES.md`), matching `CauchyAdmissible`, and expand the docstring in `PeriodicTonelli.lean:60` to mention fixed $\mathbb{R}^n$ endpoints and $T > 0$ (or, if the definition is kept unchanged, clearly state the periodic Tonelli / quadratic-growth domain and Bochner-integrability caveat in `## Statement` and `## Behaviour`).
2. Correct line 25 of `vault/PDEBase/Control/Fixed-Endpoint-Value.md` to say "For $T > 0$, the set is nonempty..." and document the $T = 0$ ($x_0 \neq x_1$) empty-set and $T < 0$ degeneracies as well as the Bochner integrability condition.
