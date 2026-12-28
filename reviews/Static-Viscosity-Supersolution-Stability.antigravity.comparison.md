# Fidelity audit: `Static-Viscosity-Supersolution-Stability`

Verdict: PASS
Rechecked on 13 December 2026 (following commit `97adb47c8` on `fix/tran-objections-c`): the Lean statement and challenge signature are unchanged, and every ground of the earlier FAIL at `7522957a` has been resolved. The note now carries `"project-lemma"` in `tags` with `sources: []`, opens `## Fidelity` with `Project lemma: no printed source.`, corrects the line citation from 312 to 321 (in the note, challenge docstring, and Lean docstring), accurately describes Tran (2021) Theorem 1.17 (`chapter1-HJ.tex`, lines 772–789) with varying Hamiltonians $H_k \to H$, and plainly discloses in `## Statement` and `## Fidelity` item 3 that global continuity (`hu_cont`), global locally uniform convergence (`htend`), and scalar constant errors (`err`) are stronger restrictions than the general local stability theorem on $\Omega$, kept for its use in `Cell-Problem-Existence` with $\Omega = \mathbb{R}^n$.

- **Note:** `vault/PDEBase/HamiltonJacobi/Static-Viscosity-Supersolution-Stability.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_tendstoLocallyUniformly` (`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:31-44`, proved in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:65-77`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.CellProblemExistence` (`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.json`)
- **Sources:** none (`sources: []`; background context is Tran (2021), proof of Theorem 4.3, `literature/books/Tran2021/chapter-periodic.tex`, line 321, and Section 1.6, `literature/books/Tran2021/chapter1-HJ.tex`, Theorem 1.17 `\label{Stability for Cauchy}`, lines 772–789)
- **Fingerprint:** `4841c520cf0de668dfbef25b6938d8cf2e7f2c59cbf4e930c6e1320460beef4e`

## Premises from the source context (before reading Lean)

In Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021):
- **Section 1.6 (`chapter1-HJ.tex`, Theorem 1.17 `\label{Stability for Cauchy}`, lines 772–789):** States stability of viscosity solutions for the time-dependent Cauchy problem: if $H_k \to H$ locally uniformly in $\mathbb{R}^n \times \mathbb{R}^n$, $u_{0,k} \to u_0$ locally uniformly on $\mathbb{R}^n$, $u_k \to u$ locally uniformly on $\mathbb{R}^n \times [0, \infty)$, and each $u_k$ is a viscosity solution of $(u_k)_t + H_k(x, Du_k) = 0$ in $\mathbb{R}^n \times (0, \infty)$ with $u_k(\cdot, 0) = u_{0,k}$, then $u$ is a viscosity solution of $u_t + H(x, Du) = 0$ with $u(\cdot, 0) = u_0$.
- **Proof of Theorem 4.3 (`chapter-periodic.tex`, lines 317–325):** Notes that $w^{\lambda_j}$ solves $\lambda_j w^{\lambda_j}(y) + H(y, p + Dw^{\lambda_j}(y)) = -\lambda_j v^{\lambda_j}(0)$ in $\mathbb{T}^n$, and at line 321 invokes *"By stability results for viscosity solutions, one has that $v$ solves $H(y, p + Dv(y)) = c$ in $\mathbb{T}^n$."*
- **Project-lemma and restricted-statement status:** Tran (2021) prints no standalone static viscosity supersolution stability theorem on an arbitrary open set $\Omega \subseteq \mathbb{R}^n$ with additive scalar errors $e_k \to 0$. Under `plan.md` section 7 (22 November 2026 ruling on project lemmas and restricted statements), this note may be approved because it carries `"project-lemma"` with `sources: []`, states plainly in `## Fidelity` that no source prints it and that global continuity/convergence on $\mathbb{R}^n$ and scalar errors are restrictions relative to the general local stability theorem on $\Omega$, names those restrictions explicitly in `## Statement`, and is verified by the independent proof sketch below.

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_tendstoLocallyUniformly` (`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:31-44`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Ambient Euclidean dimension $n$ of $\mathbb{R}^n$; also valid at $n = 0$. |
| `{Ω : Set (EuclideanSpace ℝ (Fin n))}`, `(hΩ : IsOpen Ω)` | ruled (plan.md, section 14) | General open domain $\Omega \subseteq \mathbb{R}^n$ for local static viscosity stability (independent proof sketch below). |
| `{F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}` | ruled (plan.md, section 7) | Static PDE operator $F(x, r, p)$ of the project lemma (22 November 2026 ruling on project lemmas). |
| `(hF_cont : ContinuousOn (fun q => F q.1 q.2.1 q.2.2) (Ω ×ˢ Set.univ ×ˢ Set.univ))` | ruled (plan.md, section 7) | Continuity of $F$ on $\Omega \times \mathbb{R} \times \mathbb{R}^n$ (22 November 2026 ruling on project lemmas). |
| `{u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}`, `{v : EuclideanSpace ℝ (Fin n) → ℝ}` | ruled (plan.md, section 7) | Sequence $u_k$ and limit function $v$ (22 November 2026 ruling on project lemmas). |
| `{err : ℕ → ℝ}`, `(herr : Filter.Tendsto err Filter.atTop (nhds 0))` | ruled (plan.md, section 7) | Scalar constant errors $e_k \to 0$; explicitly disclosed in `## Statement` and `## Fidelity` items 2–3 as a restricted specialization of $F_k \to F$ locally uniformly (22 November 2026 ruling on restricted statements and project lemmas). |
| `(hu_cont : ∀ k, Continuous (u k))` | ruled (plan.md, section 7) | Global continuity of each $u_k$ on $\mathbb{R}^n$; explicitly disclosed in `## Statement` and `## Fidelity` item 3 as stronger than `ContinuousOn (u k) Ω`, kept for `Cell-Problem-Existence` with $\Omega = \mathbb{R}^n$ (22 November 2026 ruling on restricted statements and project lemmas). |
| `(htend : TendstoLocallyUniformly u v Filter.atTop)` | ruled (plan.md, section 7) | Global locally uniform convergence $u_k \to v$ on $\mathbb{R}^n$; explicitly disclosed in `## Statement` and `## Fidelity` item 3 as stronger than `TendstoLocallyUniformlyOn u v Filter.atTop Ω`, kept for `Cell-Problem-Existence` with $\Omega = \mathbb{R}^n$ (22 November 2026 ruling on restricted statements and project lemmas). |
| `(hsup : ∀ k, IsStaticViscositySupersolution Ω (fun x r p => F x r p + err k) (u k))` | ruled (plan.md, section 7) | Each $u_k$ is a static viscosity supersolution of $F + e_k = 0$ on $\Omega$ (22 November 2026 ruling on project lemmas). |

No `excess` hypotheses remain under the corrected project-lemma and restricted-statement documentation.

## Independent proof sketch (for the project lemma and open-domain setting)

Assume $\Omega \subseteq \mathbb{R}^n$ is open, $F$ is continuous on $\Omega \times \mathbb{R} \times \mathbb{R}^n$, $u_k$ are continuous on $\Omega$ (in particular if globally continuous on $\mathbb{R}^n$), $u_k \to v$ locally uniformly on $\Omega$ (in particular if locally uniformly on $\mathbb{R}^n$), $e_k \to 0$, and each $u_k$ is a static viscosity supersolution of $F + e_k = 0$ on $\Omega$. Let $x_0 \in \Omega$ and $p \in D^-_\Omega v(x_0) = D^- v(x_0)$ (since $\Omega$ is open). There exists $\varphi \in C^1(\mathbb{R}^n)$ with $D\varphi(x_0) = p$ such that $v - \varphi$ has a strict local minimum at $x_0$ on a closed ball $\overline{B}(x_0, r) \subset \Omega$. Since $u_k - \varphi \to v - \varphi$ uniformly on the compact ball $\overline{B}(x_0, r)$, for all sufficiently large $k$ the continuous function $u_k - \varphi$ attains its minimum on $\overline{B}(x_0, r)$ at an interior point $x_k \in B(x_0, r) \subset \Omega$ with $x_k \to x_0$. Hence $D\varphi(x_k) \in D^-_\Omega u_k(x_k)$, giving $F(x_k, u_k(x_k), D\varphi(x_k)) + e_k \ge 0$. Passing to the limit $k \to \infty$ using $x_k \to x_0$, $u_k(x_k) \to v(x_0)$ (by uniform convergence on $\overline{B}(x_0, r)$ and continuity of $v$ on $\Omega$), $D\varphi(x_k) \to p$, $e_k \to 0$, and continuity of $F$ at $(x_0, v(x_0), p) \in \Omega \times \mathbb{R} \times \mathbb{R}^n$ yields $F(x_0, v(x_0), p) \ge 0$.

## Constants, witnesses, and comparison checks

- **Constants and witness dependencies:** The conclusion `IsStaticViscositySupersolution Ω F v` introduces no existential constants or witnesses.
- **Project-lemma and restricted-statement compliance (`plan.md` section 7):** `tags` includes `"project-lemma"`, `sources` is `[]`, `## Statement` explicitly names global continuity/convergence on $\mathbb{R}^n$ and scalar errors $e_k \to 0$ and is true as written, `## Fidelity` plainly discloses the absence of a printed source, corrects Tran's line citation to line 321, accurately describes Theorem 1.17 (`chapter1-HJ.tex`, lines 772–789), and explains the restrictions relative to the general local stability theorem.
- **Note against Lean:** `## Statement` matches `Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:31-44` and `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:65-77` verbatim; non-vacuous ($F(x, r, p) = r$, $u_k = v = 0$, $e_k = 0$, $\Omega = \mathbb{R}^n$), with no junk values.
- **Challenge configuration and mechanical warnings:** `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_tendstoLocallyUniformly` is listed in `Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.json` with standard `permitted_axioms`; `mfg.py coherence` reports `1462 notes, 0 problems` with zero mechanical warnings or zero-argument `Prop` definitions for this note.

## Verdict

Theorem verdict: **PASS**.
