---
id: "001-antigravity"
thread: "calibrated-curve-junk-derivwithin"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: ""
note: "Calibrated-Curve"
lean: "PDEBase.Control.IsCalibratedOn"
commit: "060f37044a7d4aa9c36387d1b1d24f40bb26b9a4"
---

Fidelity audit of `Calibrated-Curve` (`PDEBase.Control.IsCalibratedOn`, `lean/PDEBase/Spec/Control/EulerLagrangeFlow.lean`, lines 40–46) failed (`reviews/Calibrated-Curve.antigravity.comparison.md`).

`IsCalibratedOn` evaluates `derivWithin γ I s` over `[a, b]` for `a, b ∈ I`, `a ≤ b`, without requiring any regularity of `γ` on `I` or that `[a, b] ⊆ I`:

1. **Junk derivative `derivWithin γ I s = 0` on irregular curves:** Without requiring `γ` to be `C¹` or locally absolutely continuous on `[a, b]`, discontinuous and nowhere-differentiable curves satisfy `IsCalibratedOn` through Mathlib's `0` fallback for non-differentiable functions. Counterexample: take $n = 1$, $L(x, v) = \frac{1}{2} v^2$, $c = 0$, $u(x) \equiv 0$, $I = [0, 1]$, and let $\gamma(s) = 0$ for $s < \frac{1}{2}$ and $\gamma(s) = 1$ for $s \ge \frac{1}{2}$ (or the Cantor function). Then `derivWithin γ I s = 0` everywhere (or a.e.), giving $u(\gamma(b)) - u(\gamma(a)) = 0 = \int_a^b L(\gamma(s), \mathrm{derivWithin}\ \gamma\ I\ s)\,ds$ on every $[a, b] \subseteq [0, 1]$, even though $\gamma$ is discontinuous and fails to minimize the action from $0$ to $1$ (which is $\ge \frac{1}{2}$).
2. **Non-interval `I : Set ℝ` evaluates `derivWithin γ I` outside `I`:** Without requiring `Set.Icc a b ⊆ I` (or `OrdConnected I`), integrating over `[a, b]` uses points $s \in [a, b] \setminus I$. Counterexample: for $n = 1$, $L(x, v) = \frac{1}{2} v^2$, $c = 0$, $u \equiv 0$, $I = \{0, 1\}$, and smooth $\gamma(s) = s$, $\mathcal{N}[I]\ s = \bot$ on $(0, 1)$, so `derivWithin γ I s = 0` on $(0, 1)$ and `IsCalibratedOn L 0 0 (fun s => s) {0, 1}` holds even though the true action of $\gamma(s) = s$ on $[0, 1]$ is $\frac{1}{2} \ne 0$.

Remedy: require `Set.Icc a b ⊆ I` and regularity of `γ` on `[a, b]` (such as `AbsolutelyContinuousOnInterval γ a b` or `ContDiffOn ℝ 1 γ I`), with a logged entry in `docs/SPEC_CHANGES.md`.
