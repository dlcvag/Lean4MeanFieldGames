# Fidelity Audit: `Weak-VI-On-TestSet-Of-Eventually-Eq`

Verdict: PASS

## Source status (project lemma)

- Front matter declares `sources: []` and includes the tag `project-lemma`.
- The note's Fidelity section explicitly states that no printed source states this lemma and identifies it as a project lemma, noting its motivating use in the limit step of the weak power-growth theorem of Ferreira, Gomes, and Üçer (2025) (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, lines 1963–1986), where infimal-convolution-regularized Hamiltonians agree with the original Hamiltonian at each bounded test function once the regularization parameter is small enough.
- Under `plan.md` section 7 ("Restricted statements and project lemmas", 22 November 2026), a project lemma is admissible when its Fidelity section says plainly that it has no printed source, it carries the `project-lemma` tag, the statement is true as written, and the auditor verifies it with a proof sketch.

## Formal declarations inspected

- Lean declaration: `AnalysisBase.Monotone.weak_vi_on_testSet_of_eventually_eq` in `lean/AnalysisBase/Monotone/EventuallyConstantRegularization.lean` (lines 38–45).
- Challenge: none (`Challenge: none`).
- Vault note: `vault/AnalysisBase/Monotone/Weak-VI-On-TestSet-Of-Eventually-Eq.md`.
- Related approved project lemma consulted for consistency: `vault/AnalysisBase/Monotone/Weak-VI-On-TestSet-Of-Regularized-Weak-VI.md`.

## Premises and proof sketch

**Premises (project lemma):** Let $X$ be a real normed space with continuous dual $X'$, let $K, D \subseteq X$ with $K$ convex and norm-closed, let $A : \mathbb{N} \to X \to X'$, $B : X \to X'$, $\varepsilon : \mathbb{N} \to \mathbb{R}$ with $\varepsilon_n \to 0$, $u : \mathbb{N} \to X$ with $u_n \in K$ for all $n$, and $u_0 \in X$ with $f(u_n) \to f(u_0)$ for every $f \in X'$. Assume that for every $n \in \mathbb{N}$ and every $v \in D$, $\langle (A_n + \varepsilon_n B)v, v - u_n \rangle \ge 0$.

**Proof sketch:**
1. *Weak sequential closedness of $K$ ($u_0 \in K$):* In any real normed space (completeness is not needed), every norm-closed convex subset $K$ is weakly closed by Hahn–Banach separation (equivalently Mazur's lemma): if $u_0 \notin K$, there exist $f \in X'$ and $\alpha \in \mathbb{R}$ such that $f(u_0) < \alpha \le f(x)$ for all $x \in K$; since $u_n \in K$, $f(u_n) \ge \alpha$ for all $n$, contradicting $f(u_n) \to f(u_0) < \alpha$. Hence $u_0 \in K$.
2. *Limiting weak variational inequality:* Fix $v \in D$ and $L \in X'$ such that $A_n v = L$ for all sufficiently large $n$. By linearity of $L \in X'$ and weak convergence $u_n \rightharpoonup u_0$, $L(v - u_n) = L(v) - L(u_n) \to L(v) - L(u_0) = L(v - u_0)$. Similarly, applying weak convergence to $B(v) \in X'$ gives $B(v)(v - u_n) \to B(v)(v - u_0)$ in $\mathbb{R}$, so $\varepsilon_n \cdot B(v)(v - u_n) \to 0 \cdot B(v)(v - u_0) = 0$ since $\varepsilon_n \to 0$. Therefore $L(v - u_n) + \varepsilon_n \cdot B(v)(v - u_n) \to L(v - u_0)$. For all sufficiently large $n$, $A_n v = L$, so this sum equals $((A_n + \varepsilon_n B) v)(v - u_n) \ge 0$ by hypothesis. Since the limit of an eventually nonnegative real sequence is nonnegative, $L(v - u_0) \ge 0$.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X : Type u_1}` | typing | Ambient carrier type for the real normed space. |
| `[NormedAddCommGroup X]` | ruled (plan.md section 7, project-lemma) | Normed abelian group structure of the real normed space $X$ (no completeness required). |
| `[NormedSpace ℝ X]` | ruled (plan.md section 7, project-lemma) | Real scalar multiplication making $X$ a real normed space. |
| `{K : Set X}` | ruled (plan.md section 7, project-lemma) | Admissible set containing the approximating sequence $(u_n)$. |
| `{D : Set X}` | ruled (plan.md section 7, project-lemma) | Separate test set (not required to be a subset of $K$ or to have any topological or convexity property). |
| `(hK : Convex ℝ K)` | ruled (plan.md section 7, project-lemma) | Necessary for weak sequential closedness of $K$ (fails for the closed unit sphere in $\ell^2$). |
| `(hK_closed : IsClosed K)` | ruled (plan.md section 7, project-lemma) | Necessary for weak sequential closedness of $K$ (fails for $(0, 1) \subset \mathbb{R}$). |
| `{A : ℕ → X → StrongDual ℝ X}` | ruled (plan.md section 7, project-lemma) | Sequence of operators into the continuous dual $X'$; no monotonicity or continuity assumed. |
| `{B : X → StrongDual ℝ X}` | ruled (plan.md section 7, project-lemma) | Fixed regularizing operator into $X'$; no monotonicity or continuity assumed. |
| `{ε : ℕ → ℝ}` | ruled (plan.md section 7, project-lemma) | Real regularization weights; no sign condition assumed. |
| `(hε : Filter.Tendsto ε Filter.atTop (nhds 0))` | ruled (plan.md section 7, project-lemma) | Vanishing regularization $\varepsilon_n \to 0$, needed so $\varepsilon_n B(v)(v - u_n) \to 0$. |
| `{u : ℕ → X}` | ruled (plan.md section 7, project-lemma) | Approximating sequence in $X$. |
| `(hu : ∀ n, u n ∈ K)` | ruled (plan.md section 7, project-lemma) | Membership of $u_n$ in $K$, needed for $u_0 \in K$. |
| `{u₀ : X}` | ruled (plan.md section 7, project-lemma) | Weak limit point in $X$. |
| `(hweak : ∀ f : StrongDual ℝ X, Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f u₀)))` | ruled (plan.md section 7, project-lemma) | Weak convergence $u_n \rightharpoonup u_0$ in $X$, needed for both conclusions. |
| `(hvi : ∀ n, ∀ v ∈ D, 0 ≤ ((A n + ε n • B) v) (v - u n))` | ruled (plan.md section 7, project-lemma) | Regularized weak variational inequality on $D$ for each $n \in \mathbb{N}$ (pointwise dual addition and scalar multiplication match $\langle (A_n + \varepsilon_n B)v, v - u_n \rangle$). |

## Mechanical warnings from `mfg.py coherence`

- `FAIL: Weak-VI-On-TestSet-Of-Eventually-Eq: task FGU-WG-LIMIT points to note ` — `tasks/FGU-WG-LIMIT.toml` currently has `note = ""` while the note's front matter sets `task: "FGU-WG-LIMIT"`. This is a task-metadata mismatch on the branch (the task is a multi-file proof packet for Ferreira–Gomes–Üçer Theorem 3), not a mathematical fidelity flaw in the statement. No statement-dependency or unproved-`Prop` warnings were reported for this note.

## Assessment

1. **Note vs. Lean:** The prose Statement in `vault/AnalysisBase/Monotone/Weak-VI-On-TestSet-Of-Eventually-Eq.md` matches the Lean signature `AnalysisBase.Monotone.weak_vi_on_testSet_of_eventually_eq` in `lean/AnalysisBase/Monotone/EventuallyConstantRegularization.lean` binder for binder and quantifier for quantifier. No project-defined `structure` types appear in the signature.
2. **Witness and constant dependence:** The conclusion asserts $u_0 \in K$ and $\forall v \in D, \forall L \in X', (\forall^\infty n, A_n v = L) \to 0 \le L(v - u_0)$; there are no existential witnesses or constants with hidden dependencies.
3. **Non-vacuity and junk values:** Satisfiable both trivially ($X = \mathbb{R}$, $K = D = \mathbb{R}$, $A_n = 0$, $B = 0$, $\varepsilon_n = 0$, $u_n = u_0 = 0$) and non-trivially ($X = \mathbb{R}$, $K = [0, \infty)$, $D = [1, \infty)$, $A_n v(w) = (\mathbf{1}_{n \ge 1} v) w$, $B v(w) = v w$, $\varepsilon_n = (n + 1)^{-1}$, $u_n = (n + 1)^{-1}$, $u_0 = 0$, $L(w) = v w$). No division, derivative, integral, or conditional supremum appears, so there are no junk values.
4. **Sharpness:** Every hypothesis is needed and minimal; no completeness of $X$, monotonicity, sign condition on $\varepsilon_n$, or inclusion $D \subseteq K$ is assumed.
