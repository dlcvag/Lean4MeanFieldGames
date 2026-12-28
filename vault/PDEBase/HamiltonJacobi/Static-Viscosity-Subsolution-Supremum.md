---
type: "theorem"
title: "Maximum and supremum of static viscosity subsolutions"
summary: "The pointwise maximum of two static viscosity subsolutions, and the pointwise supremum of a family of continuous ones when it is finite and continuous, is again a static viscosity subsolution."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isStaticViscositySubsolution_max", "PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iSup", "PDEBase.HamiltonJacobi.isStaticViscositySubsolution_sSup", "PDEBase.HamiltonJacobi.isStaticViscositySubsolution_add_max", "PDEBase.HamiltonJacobi.isStaticViscositySubsolution_add_iSup"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticSupremum"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Throughout, $n \in \mathbb{N}$. A [[Static-Viscosity-Subsolution]] of $F(x, u, Du) = 0$ on a set $\Omega \subseteq \mathbb{R}^n$ is a function $u$ with $F(x, u(x), p) \le 0$ for every $x \in \Omega$ and every $p \in D^+_\Omega u(x)$, the Fréchet superdifferential of $u$ at $x$ relative to $\Omega$: for every $\varepsilon > 0$, $u(y) \le u(x) + p \cdot (y - x) + \varepsilon \|y - x\|$ for all $y \in \Omega$ close enough to $x$. When $\Omega$ is open, as in (2), (3), (4) and (5), this is the ordinary Fréchet superdifferential of $u$ at $x$, but for a general $\Omega$ it can be larger: for $\Omega = \{0\}$ it is all of $\mathbb{R}^n$.

1. (Maximum, general equation.) Let $\Omega \subseteq \mathbb{R}^n$ be any set and $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ any function. If $u_1$ and $u_2$ are static viscosity subsolutions of $F(x, u, Du) = 0$ on $\Omega$, so is $x \mapsto \max\{u_1(x), u_2(x)\}$. No continuity is assumed.
2. (Supremum of a family, general equation.) Let $\Omega$ be open, let $F$ be continuous on $\Omega \times \mathbb{R} \times \mathbb{R}^n$, and let $\{f_i\}_{i \in \iota}$ be a family indexed by a nonempty set, of functions that are continuous on $\Omega$ and static viscosity subsolutions of $F(x, u, Du) = 0$ on $\Omega$. Assume that for each $x \in \Omega$ the values $f_i(x)$ are bounded above, and that $u(x) = \sup_i f_i(x)$ is continuous on $\Omega$. Then $u$ is a static viscosity subsolution on $\Omega$.
3. (Supremum of a set of functions.) The same as (2) for a nonempty set $\mathcal{F}$ of functions in place of a family: if each $v \in \mathcal{F}$ is continuous on $\Omega$ and a static viscosity subsolution, the set $\{v(x) : v \in \mathcal{F}\}$ is bounded above for each $x \in \Omega$, and $u(x) = \sup\{v(x) : v \in \mathcal{F}\}$ is continuous on $\Omega$, then $u$ is a static viscosity subsolution on $\Omega$.
4. (Maximum for $u + H(x, Du) = 0$.) If $u_1, u_2$ are static viscosity subsolutions of $u + H(x, Du) = 0$ on $\mathbb{R}^n$ for an arbitrary $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, then so is $\max\{u_1, u_2\}$.
5. (Supremum for $u + H(x, Du) = 0$.) Let $H$ be continuous on $\mathbb{R}^n \times \mathbb{R}^n$, let $\{f_i\}_{i \in \iota}$ be a nonempty family of continuous static viscosity subsolutions of $u + H(x, Du) = 0$ on $\mathbb{R}^n$ with $\sup_i f_i(x)$ finite at every $x$ and continuous in $x$. Then $x \mapsto \sup_i f_i(x)$ is a static viscosity subsolution on $\mathbb{R}^n$.

## Why it matters

This is the closure property under suprema that Perron's method rests on: the supremum of an admissible family of subsolutions is again a subsolution, so one can look for the largest one ([[Perron-Cauchy-Viscosity-Solution]]). Its time-dependent analogue is [[Viscosity-Subsolution-Supremum]].

## Proof idea

For the maximum, at a point $x$ one of the two functions attains the maximum. A function below the maximum near $x$ along $\Omega$ and equal to it at $x$ inherits the superdifferential condition, so the superdifferential of the maximum at $x$ relative to $\Omega$ is contained in that of the attaining function and the inequality follows from that function being a subsolution. For the supremum, one reduces to $C^1$ test functions, perturbs the test function by $\|x - x_0\|^2$ to make the extremum strict, picks $f_{i_k}$ with $f_{i_k}(x_0)$ within $1/(k+1)$ of $u(x_0)$, maximizes $f_{i_k} - \psi$ over a compact ball inside $\Omega$ at a point $x_k$, shows $x_k \to x_0$ and $f_{i_k}(x_k) \to u(x_0)$ using continuity of $u$, and lets $k \to \infty$ in the subsolution inequality at $x_k$ using continuity of $F$. The set form is the family form applied to the set viewed as its own family; (4) and (5) are the special cases $F(x, r, p) = r + H(x, p)$ with $\Omega = \mathbb{R}^n$.

## Fidelity

1. Tran (2021), Lemma 1.29 (the supremum of subsolutions is a subsolution), `chapter1-HJ.tex`, lines 1458–1467, proof lines 1476–1499, and the remark about the maximum of two subsolutions at line 1456.
2. Differences from the book:
   - The book proves (5) only, for $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ and $\Omega = \mathbb{R}^n$. The Lean states it, and also (2) and (3), for a general open $\Omega$ and a general continuous $F(x, r, p)$; (4) is the book's remark and (1) its generalisation to any set $\Omega$ and any $F$.
   - The book says "finite and continuous" for the supremum; the Lean states finiteness as boundedness above of the values at each point of $\Omega$, which is what makes the supremum a genuine real number (see the vacuity check). The book notes that continuity of the supremum is not needed in principle (it could be dealt with by upper semicontinuous envelopes) but keeps it as a hypothesis; the Lean also keeps it.
   - The book's index set is called $I$ and is implicitly nonempty; the Lean assumes it nonempty.
   - The set form (3) is an additional restatement of (2) and has no counterpart in the book.
   - Continuity of each $f_i$ is assumed on $\Omega$ only. The viscosity notion is Definition 1.9 with superdifferentials relative to $\Omega$ (ruling R13 of 4 December 2026). The book takes $\Omega$ open, where these are the superdifferentials of the function on the whole space; only (1), stated for any set, uses the relative notion beyond the book's setting, and the proof above does not need $\Omega$ open.
3. Vacuity check: the hypotheses are satisfiable, for example $F(x, r, p) = r + \|p\|^2$ with $f_i$ the constants $-i$, $i \in \mathbb{N}$, which are subsolutions (their superdifferential is $\{0\}$ and $-i \le 0$), whose supremum $0$ is bounded and continuous. In (2), (3) and (5) the supremum is taken over a nonempty index set with a pointwise upper bound assumed on $\Omega$ (respectively $\mathbb{R}^n$), so the Lean value is the true supremum, never the junk value $0$ of an unbounded or empty set; outside $\Omega$ no hypothesis is made and the supremum may take a junk value, but the conclusion only concerns points of $\Omega$ and the open set $\Omega$ contains a neighbourhood of each such point. The superdifferential is a set defined by an inequality, so nothing is silently zero. (1) and (4) need no boundedness because a maximum of two reals is always a real.
4. Misprints: row 32 of `paper_registry/misprints/Tran2021.md` concerns the proof of Lemma 1.29: at line 1495 the subsolution test is printed with `H(x_n, φ(x_n))`, and the formal proof uses the gradient of the test function $\psi = \varphi + |x - x_0|^2$ at $x_n$, which tends to $D\varphi(x_0)$. The statement is unaffected.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticSupremum`

**Lean:** `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_max`, in `PDEBase.HamiltonJacobi.StaticSupremum`

```lean
PDEBase.HamiltonJacobi.isStaticViscositySubsolution_max {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu₁ : PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Ω F u₁)
  (hu₂ : PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Ω F u₂) :
  PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Ω F fun x => max (u₁ x) (u₂ x)
```

**Proof record:** [[Static-Viscosity-Subsolution-Supremum.proof]]

## Lean dependencies

- [[Static-Viscosity-Subsolution]]
<!-- generated:end -->
