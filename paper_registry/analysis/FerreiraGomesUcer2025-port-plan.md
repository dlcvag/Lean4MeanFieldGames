# Porting the stationary paper: plan

**Date:** 2 November 2026. **Status:** a proposal, with the decisions at the end still open.

This builds on [FerreiraGomesUcer2025.md](FerreiraGomesUcer2025.md), which has the full inventory and measurements. Costs below come from there, and only two probes of the source were compiled at v4.35.

## The abstract theorem

**Statement,** paper Theorem `thm:monotone.abstract-weak`, sibling `monotone_abstract_weak`: on a reflexive Banach space $X$, with $K$ convex and nonempty and $A : K \to X'$ monotone and coercive, there is $u \in \overline{K}$ with $\langle A v, v - u \rangle \ge 0$ for all $v \in K$.

**Proof, as formalized.** It follows the paper:

1. **Polytope case.** On the convex hull of finitely many points, a solution exists. The paper cites Debrunner–Flor, while the sibling proves it from Mathlib's Sion theorem.
2. **Uniform radius.** Coercivity, tested at the midpoint of a solution and the base point, bounds every polytope solution by one radius $r$.
3. **Compactness.** $\bar B_r \cap \overline{K}$ is weakly compact by reflexivity, and each set $\{u : \langle A v, v - u \rangle \ge 0\}$ is weakly closed.
4. **Finite intersections.** Polytopes containing the base point give the finite intersection property, so the full intersection is nonempty.
5. **Mazur.** The weak limit stays in the norm closure of $K$.

**What each chain uses:**

| Theorem | Uses the weak form | Uses the Minty upgrade | Why |
|---|---|---|---|
| T1, simple power growth | Yes | Yes | The regularized solution lies in a closed $K$ |
| T2, congestion | Yes | **No** | The solution needn't lie in $K$ (paper, line 1326), so a separate lemma does this work |
| T3, weak growth | Yes | Yes, for the regularized problem | As in T1 |

So the weak form with $u \in \overline{K}$ must be the main theorem, and the strong form is only a corollary. T2, the cheapest chain to port, couldn't use a theorem stated in the strong form.

## What moves as results

**Public, in IA `Monotone`.** These are already stated and are in delegated task `MONOTONE-VI`:

| Result | Lean | Role |
|---|---|---|
| Monotone, coercive and hemicontinuous operators | `IsMonotoneOperator`, `IsCoerciveOperator`, `IsHemicontinuousOperator` | Definitions |
| Weak VI on a reflexive space | `exists_weak_vi` | **The main theorem** |
| Weak VI on a polytope | `exists_weak_vi_convexHull` | Public, because the paper only cites it and the book should state what's proved |
| Minty's lemma | `strong_vi_of_weak_vi` | Paper remark `rmk:hemicontinuous-upgrade` |
| Strong VI on a closed convex set | `exists_strong_vi` | The classical Browder–Minty form. The sibling has it as `strongVI_Aepsi`, despite the name |

**Internal, with no notes:** the payoff construction, `finiteConstraintVI`, `compactFIP_upgrade`, the radius bound and the weak compact core.

**Dropped:**

- The typeclass `FiniteConvexHullWeakVI`, since a theorem proves it for every normed space.
- `IsCoerciveAt` as a public name.
- `weak_Aeps_congestion_exists`, `weakVI_Aepsi` and `exists_strong_solution_Aepsi_delta`. These sit in paper-specific files but restate the general theorem with the same hypotheses, and they're a small sign of how much of the sibling's size may be repetition.

**Added on demand,** when the first application needs them: stability of coercivity under adding a monotone operator (`isCoerciveAt_add_of_monotone`), and the bounded-domain case (`isCoerciveAt_of_bounded_domain`).

**Conventions the application confirms:**

- **Total operators.** The sibling extends $A_\varepsilon$ by zero outside $K$ (`Aepsi_CLM_opK_eq_zero_of_not_mem`), which fits a total $A$ with conditions only on $K$.
- **Closure in the conclusion.** The strictly positive cone isn't closed, so the sibling applies the theorem on the closed nonnegative cone instead (`K0_Aepsi`). The closure in the conclusion is therefore a real issue, not a technicality.

## How the rest of the paper is organized

| Part | Contents | Source size in proof closure |
|---|---|---:|
| IA `Monotone` | The results above | 866 |
| IA `FunctionalAnalysis` | Reflexivity of products and closed subspaces, weak sequential compactness | Part of `Periodic`, about 300 |
| IA `Lp` | Reflexivity of $L^p$, from duality. Separable duals | Part of `Periodic`, about 2,400, much of it replaced |
| IA `Domains`, `Sobolev` | Torus, mollification, $W^{1,p}(\mathbb{T}^d)$, density, Poincaré–Wirtinger | About 7,000, subject to the torus trial |
| IA `Convex` | Continuous subgradient field implies $C^1$, some infimal convolution | Unmeasured: `Envelope` is 177, and the general part of `Kernel` and `InfConv` needs extracting |
| III `FerreiraGomesUcer2025` | System, hypotheses, solution concepts, estimates, the three theorems | The rest, about 80,000 if T1 follows from T2 |

Part II stays empty at first. By the test in `book.md`, the solution concepts use this paper's right-hand side and exponents, so they start in Part III. They move to II `Systems` or `Weak` when Gomes–Üçer needs the same thing, because the need will then show what's actually common. Only the Lasry–Lions consequences (under 300 lines) go to II from the start.

## Order of work

1. **Land the abstract theorem.** Antigravity proves it, and Codex audits the statements. You approve the three definitions. This has no torus or $L^p$ dependency.
2. **Port the statements now, as a draft.** The sibling's `challenges/MainTheorems.lean` is 637 lines, imports only Mathlib, and states all three theorems in full. Bring it in as `Spec/`, challenges and notes in `Papers/FerreiraGomesUcer2025/`, keeping its cube model and labelling it provisional, with no approvals yet. This is the quickest way to see what the structure needs, and every statement appears in the status edition.
3. **Use those statements to judge the torus trial.** The plan judges models by downstream use, and these are the downstream statements. So the trial gets one more test: can each definition be restated cleanly in each model?
4. **Reflexive spaces.** $L^p$ reflexivity, products, closed subspaces and weak compactness. This depends on duality, not on the torus.
5. **Pilot: port or reprove.** Take `lem:ADFGU` and the coercivity proposition, and do them both ways. The proof sections of the paper are about 1,000 lines of LaTeX, against 91,000 lines of Lean in the closure. Our four delegated ports shrank to between 15% and 50% of their source, but those are small and clean, so they don't settle it.
6. **Torus Sobolev.** Weak derivatives, $W^{1,p}$, density and Poincaré–Wirtinger, once the trial is decided.
7. **T2, then T1 as a corollary, then T3.** Remark `rem:hierarchy` gives simple growth implies congestion at $\tau = 0$, which implies weak growth. T1 costs a further 46,802 lines if ported separately. The corollary hasn't been checked in Lean, and T2 needs its `hVPer` hypothesis resolved first.

## Decisions

| # | Decision | Recommendation |
|---|---|---|
| 1 | Port the statements now, on the sibling's cube model, marked provisional? | Yes. They'd be changed through `SPEC_CHANGES` if the trial chooses otherwise |
| 2 | Start solution concepts in Part III, and promote them on second use? | Yes |
| 3 | T2 first, with T1 as a corollary? | Yes, if the corollary checks out in Lean |
| 4 | "Measurable" in the hypotheses: Borel, as in the sibling, or the paper's reading? | Yours as author. Borel with a disclosure is the quick option, but it could exclude admissible data |
| 5 | State the sup norm on momentum, or Euclidean with a transfer theorem? | Euclidean in the statements, with Part III internals free to use a bridge. Confirm after the trial |

**Decided, 2 November:** 1, 2 and 5 as recommended. Decision 4: Borel, with the Lebesgue case a later corollary (task `FGU-LEBESGUE-COROLLARY`). The author confirms that H1 means Lebesgue measurable, so exact coverage of the paper needs that corollary. Decision 3 waits for the pilot. The hybrid torus model is provisionally adopted: see section 14 of `plan.md`. The statements are now in `lean/Papers/FerreiraGomesUcer2025/Spec/` and `Challenges/Papers/FerreiraGomesUcer2025/`. `FerreiraGomesUcer2025-bridge.lean` here proves them equivalent to the sibling's challenge, and isn't part of the build.
