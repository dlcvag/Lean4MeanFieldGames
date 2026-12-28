---
type: "theorem"
title: "Supremum of time-dependent viscosity subsolutions"
summary: "The pointwise supremum of a nonempty family of continuous viscosity subsolutions of a time-dependent Hamilton–Jacobi equation on I × ℝ^d is again a viscosity subsolution, provided it is finite."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isViscositySubsolution_iSup", "PDEBase.HamiltonJacobi.isViscositySubsolution_sSup"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscositySupremum"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $I \subseteq \mathbb{R}$ be open, and let $H(t, x, p)$, with $p \in (\mathbb{R}^d)^*$, be continuous on $I \times \mathbb{R}^d \times (\mathbb{R}^d)^*$. In both statements the equation is $\partial_t u + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$, and "[[Viscosity-Subsolution]]" is tested with $C^1$ functions on the whole space.

1. Let $\{f_i\}_{i \in \iota}$ be a family indexed by a nonempty set, of functions continuous on $I \times \mathbb{R}^d$ and viscosity subsolutions on $I \times \mathbb{R}^d$. Assume that for every $z \in I \times \mathbb{R}^d$ the values $f_i(z)$ are bounded above, and that $z \mapsto \sup_i f_i(z)$ is continuous on $I \times \mathbb{R}^d$. Then $z \mapsto \sup_i f_i(z)$ is a viscosity subsolution on $I \times \mathbb{R}^d$. (The continuity of the supremum is stated as a hypothesis but is not used in the proof.)
2. Let $\mathcal{F}$ be a nonempty set of functions on $\mathbb{R} \times \mathbb{R}^d$, each continuous on $I \times \mathbb{R}^d$ and a viscosity subsolution on $I \times \mathbb{R}^d$. Assume that for every $z \in I \times \mathbb{R}^d$ the set $\{v(z) : v \in \mathcal{F}\}$ is bounded above, and that $z \mapsto \sup\{v(z) : v \in \mathcal{F}\}$ is continuous on $I \times \mathbb{R}^d$. Then this supremum is a viscosity subsolution on $I \times \mathbb{R}^d$.

## Why it matters

This is the closure property used in Perron's method for the Cauchy problem ([[Perron-Cauchy-Viscosity-Solution]]): the supremum of all admissible subsolutions is itself a subsolution. The set form is the one applied to the Perron family.

## Proof idea

Take a $C^1$ test function $\varphi$ and a point $z_0 = (t_0, x_0)$ with $t_0 \in I$ at which $u - \varphi$ has a local maximum, where $u$ is the supremum. Replace $\varphi$ by $\psi = \varphi + (t - t_0)^2 + \|x - x_0\|^2$, which has the same derivative at $z_0$ and makes the maximum strict. Choose $i_k$ with $u(z_0) - f_{i_k}(z_0) < 1/(k+1)$ and maximize $f_{i_k} - \psi$ over a compact ball around $z_0$ inside $I \times \mathbb{R}^d$ at $z_k$. The strictness and the approximation show $z_k \to z_0$ and that $z_k$ is a local maximum in the open ball, so the subsolution test for $f_{i_k}$ applies at $z_k$; letting $k \to \infty$ and using the continuity of $H$ and of $D\psi$ gives the inequality for $u$ at $z_0$. The set form is the family form applied to the set indexed by itself.

## Fidelity

1. Tran (2021), Lemma 1.29, `chapter1-HJ.tex`, lines 1458–1467, proof lines 1476–1499. The book states and proves only the static form (see [[Static-Viscosity-Subsolution-Supremum]]); this is the time-dependent counterpart, which the book invokes without proof when it calls the subsolution property "clear" at the start of the proof of Theorem 1.34.
2. Differences from the book:
   - The book's lemma is for the static equation $u + H(x, Du) = 0$ on $\mathbb{R}^n$; the Lean works with $\partial_t u + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$, $I$ open, with $H$ continuous on $I \times \mathbb{R}^d \times (\mathbb{R}^d)^*$ (a more general Hamiltonian, including the autonomous one $H(x, p)$ of Theorem 1.34). The space-time statement is therefore a different statement from the book's, proved by the same method.
   - The hypotheses are as in the book (nonempty family, finite and continuous supremum), with finiteness stated as pointwise boundedness above on $I \times \mathbb{R}^d$. In the family form the continuity of the supremum is declared but unused; the statement is therefore slightly stronger than it appears and agrees with the book's remark that continuity is not really needed.
   - The family is of functions continuous on $I \times \mathbb{R}^d$ and arbitrary elsewhere.
3. Vacuity check: the hypotheses are satisfiable, for example $H = 0$, $\iota = \mathbb{N}$, $f_i = -i$, whose supremum $0$ is finite and continuous. The supremum is that of a nonempty set bounded above at every point of $I \times \mathbb{R}^d$ (nonempty by assumption, bounded by hypothesis), so it is a genuine real number and never Lean's junk value $0$ for unbounded or empty sets, on the region that matters. Outside $I \times \mathbb{R}^d$ the supremum may be junk, but the open set $I \times \mathbb{R}^d$ contains a neighbourhood of every test point $(t_0, x_0)$ with $t_0 \in I$, and the definition of subsolution looks only at such neighbourhoods. The derivative of a $C^1$ test function is a genuine Fréchet derivative.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Lemma 1.29.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscositySupremum`

**Lean:** `PDEBase.HamiltonJacobi.isViscositySubsolution_iSup`, in `PDEBase.HamiltonJacobi.ViscositySupremum`

```lean
PDEBase.HamiltonJacobi.isViscositySubsolution_iSup.{u_1} {d : ℕ} {ι : Type u_1} [Nonempty ι]
  {I : Set ℝ} (hI : IsOpen I)
  {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  (hH_cont : ContinuousOn (fun q => H q.1 q.2.1 q.2.2) (I ×ˢ Set.univ ×ˢ Set.univ))
  {f : ι → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hf_cont : ∀ (i : ι), ContinuousOn (f i) (I ×ˢ Set.univ))
  (hf_sub : ∀ (i : ι), PDEBase.HamiltonJacobi.IsViscositySubsolution I H (f i))
  (hbdd : ∀ z ∈ I ×ˢ Set.univ, BddAbove (Set.range fun i => f i z))
  (_hu_cont : ContinuousOn (fun z => ⨆ i, f i z) (I ×ˢ Set.univ)) :
  PDEBase.HamiltonJacobi.IsViscositySubsolution I H fun z => ⨆ i, f i z
```

**Proof record:** [[Viscosity-Subsolution-Supremum.proof]]

## Lean dependencies

- [[Viscosity-Subsolution]]
<!-- generated:end -->
