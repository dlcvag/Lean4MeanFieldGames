# Fidelity comparison: Approx-Differentiable-At

Auditor: codex. Date: 2026-11-28.

## Source premises recorded before note body and Lean

Source: literature/books/foundations/EvansGariepy2015.pdf, section 6.1.3, Definition 6.1, printed p. 262, with approximate limit as in Definition 1.27, p. 56. For arbitrary f:R^n -> R^m and x:R^n, there exists a linear map L:R^n -> R^m such that the approximate limit of norm(f(y)-f(x)-L(y-x))/norm(y-x) is zero. Thus L can depend on f and x; epsilon and the radius are universally tested after L is fixed. No integrability assumption or global differentiability is imposed. The single value y=x is irrelevant for positive-dimensional Lebesgue density.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| n : ℕ | standing | Euclidean domain dimension. |
| m : ℕ | standing | Euclidean target dimension. |
| f : ℝⁿ → ℝᵐ | source | Arbitrary pointwise function. |
| x : ℝⁿ | source | Evaluation point. |
| L : ℝⁿ →L[ℝ] ℝᵐ, existential in the definition | source | One linear map fixed before all error thresholds; finite dimension supplies continuity. |
| L, implicit in HasApproxFDerivAt.approxDifferentiableAt | source | The supplied approximate derivative witness. |
| h : HasApproxFDerivAt f L x | source | The asserted approximate linear expansion. |
| ε : ℝ in HasApproxFDerivAt | source | Every threshold. |
| 0 < ε | source | Positive thresholds. |
| r : ℝ in the density map | source | Radius tends to zero from above. |
| y : ℝⁿ in the bad set | source | Quantification implicit in the measured set. |

## Comparison and checks

Source → note: Definition 6.1 is correctly located and the finite-dimensional continuity observation is valid. Note → Lean: the definition in `Spec/Lp/Approximate.lean` is precisely `∃ L, HasApproxFDerivAt f L x`. The auxiliary theorem at `Lp/ApproximateDifferentiability.lean:73` returns the very same L by existential introduction; it does not stand in for an a.e. differentiability theorem.

Definition verdicts: body PASS; carrier PASS; representative independence PASS with the source's point-value convention; characterization PASS; arbitrary-choice check PASS. The closure defines the bad set by ε norm(y-x) < norm(f(y)-f(x)-L(y-x)). For y≠x this is the quotient test. Tests using >ε and >=ε give identical zero-density conditions by comparing thresholds ε and ε/2. The bad set excludes y=x automatically since the remainder is zero there. Closed versus open balls changes no density. Ball volume is finite and positive on the right-hand radius filter; there is no fderiv or division-by-zero fallback.

The theorem's witness depends only on the supplied L (h certifies it); no radius-dependent or epsilon-dependent derivative is allowed. Linear and constant functions satisfy the predicate; |x| at zero in dimension one does not, since either half-line detects any proposed slope. In dimension zero the unique linear map works and the bad set is empty. As with approximate continuity, a.e. changes away from x are harmless but changing f(x) need not be. The definition is readable, includes vector targets and zero-dimensional endpoints, and asserts neither L1 compactness nor a dual-space identification.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: no warning for this note or its named declarations, including no no-argument `Prop` warning. The command reported two unrelated stale built book editions, five unrelated open-task warnings and an aggregate upstream-note backlog. This is a source/statement audit, not a fresh build or proof receipt. No challenge was assigned. No other auditor's comparison or audit fixture was read.

Verdict: PASS — the existential wrapper and its introduction theorem have the source quantifiers and derivative notion.
