# Fidelity audit: `Front-Propagation-Minimal-Time-From-Set`

- **Note:** `vault/PDEBase/HamiltonJacobi/Front-Propagation-Minimal-Time-From-Set.md`
- **Lean / Challenge declaration:** `PDEBase.HamiltonJacobi.maximalSubsolutionOn_front_isGLB_minimalTimeSet` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:121–127`, config `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter2-HJ.tex`, Theorem 2.54 (`thm: representation of m-1 front K`, lines 1974–1982), with assumption `eq:front a` (lines 1851–1857) and Definition 2.51 / `eq:max sub K` (lines 1913–1946)
- **Misprints checked:** `paper_registry/misprints/Tran2021.md` (no misprint affects Theorem 2.54)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `dbbe7d3dd1d0376cf265b8c25bb722bb892444d3709eb8cb8f8965ee4c3ce1b1`
- **Date:** 2026-12-13

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/books/Tran2021/chapter2-HJ.tex`, Section 2.7 (lines 1851–1857, 1913–1946, 1974–1982):
- Ambient space: $\mathbb{R}^n$ with Euclidean norm $\lvert \cdot \rvert$.
- Constraint set: $K \subset \mathbb{R}^n$ is a closed set (line 1913; implicitly nonempty so paths starting at $\gamma(0) \in K$ exist and the constraint $u \le 0$ on $K$ is non-vacuous).
- Speed function $a : \mathbb{R}^n \to \mathbb{R}$ satisfies `\eqref{eq:front a}`: $a \in \mathrm{BUC}(\mathbb{R}^n)$ and there exist $\alpha, \beta > 0$ such that $\alpha \le a(x) \le \beta$ for all $x \in \mathbb{R}^n$ (note that $\alpha \le a \le \beta$ implies boundedness and $0 < \beta$).
- Hamiltonian $H(x, p) = a(x)\lvert p \rvert$ at level $\mu = 1$; $m_1(\cdot, K)$ is the maximal subsolution (Definition 2.51, lines 1934–1941) of $a(x)\lvert Du \rvert = 1$ in $\mathbb{R}^n \setminus K$ with $u \le 0$ on $K$, over $u \in C(\mathbb{R}^n) \cap C^{0,1}(\mathbb{R}^n \setminus K)$.
- Conclusion (lines 1976–1980): for every $x \in \mathbb{R}^n \setminus K$,
  $$m_1(x, K) = \inf \bigl\{ t > 0 : \exists\, \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n),\ \gamma(0) \in K,\ \gamma(t) = x,\ \lvert \gamma'(s) \rvert \le a(\gamma(s)) \text{ a.e.} \bigr\}.$$

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.maximalSubsolutionOn_front_isGLB_minimalTimeSet` (`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:121–127`; no project-defined structures appear in the hypotheses):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`; for $n = 0$, $K$ nonempty forces $K = \mathrm{univ}$, so $x \notin K$ is empty and the implication holds). |
| `a` | `{a : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Front speed $a : \mathbb{R}^n \to \mathbb{R}$ (`eq:front a`, lines 1851–1857). |
| `α`, `β` | `{α β : ℝ}` | source | Uniform positive lower and upper bounds for $a$ (`eq:front a`, line 1855). |
| `ha_uc` | `(ha_uc : UniformContinuous a)` | source | Uniform continuity of $a$; together with `haα`, `haβ` this is equivalent to $a \in \mathrm{BUC}(\mathbb{R}^n)$ (lines 1854–1855). |
| `hα` | `(hα : 0 < α)` | source | Strict positivity $\alpha > 0$ (which with `haα`, `haβ` at $0$ implies $0 < \beta$ as well). |
| `haα` | `(haα : ∀ x, α ≤ a x)` | source | Uniform lower bound $\alpha \le a(x)$ (`eq:front a`, line 1855). |
| `haβ` | `(haβ : ∀ x, a x ≤ β)` | source | Uniform upper bound $a(x) \le \beta$ (`eq:front a`, line 1855). |
| `K` | `{K : Set (EuclideanSpace ℝ (Fin n))}` | source | Target/initial set $K \subset \mathbb{R}^n$ (line 1913). |
| `hK` | `(hK : IsClosed K)` | source | Closedness of $K$ (line 1913). |
| `hK_ne` | `(hK_ne : K.Nonempty)` | standing | Implicit standing assumption of Section 2.7.3: paths must satisfy $\gamma(0) \in K$ (line 1979), and if $K = \emptyset$ then `minimalTimeSet` is empty while every constant function lies in `constrainedSubsolutions`, making the formula false. |
| `x` | `{x : EuclideanSpace ℝ (Fin n)}` | source | Evaluation point $x \in \mathbb{R}^n$ (line 1976). |
| `hx` | `(hx : x ∉ K)` | source | Domain restriction $x \in \mathbb{R}^n \setminus K$ (line 1976). |

No `excess` hypotheses appear.

## Source against note and Note against Lean

1. **Definitions inspected (`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:56–91`):**
   - `minimalTimeSet a K x`: `{t | 0 < t ∧ ∃ γ, AbsolutelyContinuousOnInterval γ 0 t ∧ γ 0 ∈ K ∧ γ t = x ∧ ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ‖deriv γ s‖ ≤ a (γ s)}`. Because $\gamma : \mathbb{R} \to \mathbb{R}^n$ is absolutely continuous on $[0, t]$ into finite-dimensional Euclidean space, $\gamma$ is differentiable a.e. on $(0, t)$, so `deriv γ s` equals the genuine derivative a.e. (no junk-value trap).
   - `maximalSubsolutionOn (fun y p => a y * ‖p‖) 1 K x`: supremum of `u x` over `constrainedSubsolutions`, i.e. `Continuous u ∧ LocallyLipschitzOn Kᶜ u ∧ IsStaticViscositySubsolution Kᶜ (fun y _ p => a y * ‖p‖ - 1) u ∧ ∀ y ∈ K, u y ≤ 0`. Because $K$ is closed, $K^c$ is open, so `frechetSuperdiffWithin Kᶜ` coincides with the ambient Fréchet superdifferential of Tran Definition 1.9. Reading $C^{0,1}(\mathbb{R}^n \setminus K)$ as `LocallyLipschitzOn Kᶜ` gives the same maximal subsolution because every subsolution satisfies $\lvert Du \rvert \le 1/\alpha$ in $K^c$ and the minimal time function $T$ is globally $(1/\alpha)$-Lipschitz on $\mathbb{R}^n$.
2. **Mathematical soundness (no Theorem 2.53 obstruction):**
   - Unlike Theorem 2.53 (`TRAN-THM-2-53-PATHS`), here $H(x, 0) = 0 \le 1$ and passing through $K$ only consumes positive time $t > 0$ (measuring from the last exit time $\tau = \sup\{s \in [0, t] : \gamma(s) \in K\} < t$ gives $u(x) \le u(\gamma(\tau)) + (t - \tau) \le t$). Hence the printed statement of Theorem 2.54 is true as stated (with $K$ nonempty).
3. **Witness / constant dependence:** No existential constants or witnesses appear in the conclusion.
4. **Vacuity, boundary cases, and junk values:**
   - Non-vacuous for every $n \ge 1$ (e.g., $a \equiv 1$, $\alpha = \beta = 1$, $K = \{0\}$, $x \ne 0$: both sides equal $\lVert x \rVert$, and in general $\mathrm{dist}(x, K)$).
   - For every $x \notin K$, taking $y \in K$ via `hK_ne` and the straight line from $y$ to $x$ at speed $\alpha$ shows $\lVert x - y \rVert / \alpha \in \mathrm{minimalTimeSet}\ a\ K\ x$, while $\lVert \gamma' \rVert \le \beta$ implies every element is $\ge \mathrm{dist}(x, K)/\beta > 0$. Using `IsGLB` avoids any `sInf` junk value.
   - `u ≡ 0` lies in `constrainedSubsolutions`, and every member satisfies $u(x) \le \mathrm{dist}(x, K)/\alpha$, so the `sSup` in `maximalSubsolutionOn` is finite and non-junk.
5. **Vault note and challenge config:** `vault/PDEBase/HamiltonJacobi/Front-Propagation-Minimal-Time-From-Set.md` matches both Lean and Tran Theorem 2.54 accurately, discloses $K$ nonempty and `IsGLB`, and `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.json` registers the theorem with standard permitted axioms.

## Mechanical warnings from `mfg.py coherence`

- `python3 tools/mfg.py coherence` reports `coherence: 1400 notes, 0 problems` with zero mechanical warnings on `Front-Propagation-Minimal-Time-From-Set` (no zero-argument `Prop` in its statement closure).
