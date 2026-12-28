# Claude audit: Torus-Second-Order-Quadratic-Gibbs-Exists

Auditor: claude (anthropic), worker claude-audit-a, 5 December 2026. Fingerprint
2cf847f49e6f24b5a2039c16146d5bab606eae2774bcdc14eb4963c5909b9957.

## Premises first (written from the source before reading the Lean or the challenge)

Source checked: Gomes, Pimentel and Voskanyan (2016), `literature/books/GomesPimentelVoskanyan2016.pdf`.

- Chapter 6, system (6.1), printed p. 61: the periodic stationary MFG
  $-\epsilon\Delta u + |Du|^2/2 + V(x) = F(m) + \overline H$, $-\epsilon\Delta m - \operatorname{div}(mDu) = 0$,
  unknowns $u, m : \mathbb T^d \to \mathbb R$, $m \ge 0$, $\int m = 1$, $\overline H \in \mathbb R$;
  $V \in C^\infty(\mathbb T^d)$; a classical solution has $u, m \in C^\infty$, $m > 0$. $\epsilon \ge 0$.
  The local coupling $F(m) = \sigma\ln m$ is one of the book's model cases.
- No printed theorem constructs, from an arbitrary smooth periodic $\psi$, a potential $V$ for which
  a Gibbs pair solves (6.1). The note declares itself a project lemma (tag `project-lemma`,
  "Project lemma: no source prints this theorem"), citing (6.1) as context, which I checked at the
  stated place; so the statement must be checked by my own proof sketch.

## Proof sketch (independent)

Let $\bar\psi = \int_{(0,1]^d}\psi$; the cell has Lebesgue measure 1 (also for $d = 0$, where
the space is a point of measure 1). $\psi$ is continuous and periodic, hence bounded, so all integrals
over the cell are of bounded measurable functions. $Z = \int e^{-\psi/\nu} > 0$ as the integrand is
positive and the cell has positive measure. $u = \psi - \bar\psi$, $m = Z^{-1}e^{-\psi/\nu}$ and
$V = \nu\Delta\psi - \tfrac12|\nabla\psi|^2 - (\sigma/\nu)\psi$ are $C^\infty$ and $\mathbb Z^d$-periodic
(derivatives of a periodic function are periodic). $\int u = \bar\psi - \bar\psi = 0$, $\int m = 1$,
$m > 0$. HJ: $\nabla u = \nabla\psi$, $\Delta u = \Delta\psi$, so the left side is
$-\nu\Delta\psi + \tfrac12|\nabla\psi|^2 + V = -(\sigma/\nu)\psi$, and the right side is
$\sigma(-\ln Z - \psi/\nu) + \sigma\ln Z = -(\sigma/\nu)\psi$. FP: $\nabla m = -(1/\nu)m\nabla\psi$, so
$\nu\nabla m + m\nabla u = 0$ and $-\nu\Delta m - \operatorname{div}(m\nabla u) = -\operatorname{div}(\nu\nabla m + m\nabla u) = 0$.
The statement is true; $\sigma > 0$ is not needed (it restricts to the monotone regime, which only
weakens the lemma), as the note says.

## Source against note

The note's system is (6.1) with $\epsilon = \nu > 0$, $F(m) = \sigma\ln m$, written on $\mathbb R^d$ for
$\mathbb Z^d$-periodic functions with integrals over the unit cell, which is the standard
identification with $\mathbb T^d$ ([[Smooth-Periodic-Function]], [[Torus-Measure]]). The extra
normalisation $\int u = 0$ is a convention that the source's system leaves free (u is determined up to
constants); it only adds content. The note is honest that it is a manufactured-potential construction
and not a printed theorem.

## Note against Lean

Lean statement and challenge `Challenges.MFG.LinearQuadratic.TorusQuadratic` agree verbatim; the
note's Statement matches them conjunct by conjunct. `IsPeriodic f` is `∀ k : Fin d → ℤ, ∀ x,
f (x + k) = f x` and `euclideanCell d` is $\{x \mid \forall i, x_i \in (0,1]\}$, both as the note says.
$\Delta$ and $\operatorname{div}$ are traces of `fderiv`, correct for $C^\infty$ functions (proved in the
statement).

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; dimension, $d = 0$ allowed and harmless |
| `ν σ : ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; viscosity $\epsilon$ and coupling strength of (6.1) |
| `hν : 0 < ν` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; needed for $\psi/\nu$ |
| `hσ : 0 < σ` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; unused, disclosed in the note, restricts to the monotone case |
| `ψ : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; the generating function |
| `hψ_smooth : ContDiff ℝ ∞ ψ` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; GPV's $C^\infty$ convention |
| `hψ_per : IsPeriodic ψ` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; functions on $\mathbb T^d$ |
| `u`, `Z`, `m`, `Hbar`, `V` (let-bound) | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; the explicit construction |
| conclusion (positivity, smoothness, periodicity, normalisations, HJ, FP) | source | classical solution of (6.1) in GPV's sense, plus $\int u = 0$ |

No binder is in excess.

**Constants and witnesses.** Everything is explicit. **Vacuity.** Hypotheses satisfiable (e.g.
$\psi(x) = \sum_i\cos 2\pi x_i$); for nonconstant $\psi$ the solution and $V$ are nontrivial.
**Junk values.** None: $Z > 0$ and $m > 0$ are conclusions, so $Z^{-1}$, $\ln Z$, $\ln m$ are genuine;
set integrals over the cell are of bounded continuous functions on a finite-measure set, hence
integrable; derivatives are of smooth functions. **Mechanical warnings.** `mfg.py coherence` prints
none for this statement.

Verdict: PASS
