---
type: "theorem"
title: "The mass-coordinate dictionary on the circle"
summary: "In mass coordinates, the specific volume and the Lagrangian velocity are periodic, the density is the reciprocal of the specific volume, and integrals against the density become integrals in the mass variable."
tags: ["pde", "fokker-planck", "mass-coordinates", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.periodic_mass_coordinates_dictionary"]
challenge: "Challenges.PDEBase.FokkerPlanck.PeriodicMassCoordinates"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $I\subseteq\mathbb R$ be open and let $m,v,X:\mathbb R\times\mathbb R\to\mathbb R$ satisfy:

- $X$ is $C^\infty$ on $I\times\mathbb R$ and $m$ is continuous on $I\times\mathbb R$;
- for every $t\in I$, $m(t,\cdot)$ and $v(t,\cdot)$ are $1$-periodic;
- for all $t\in I$ and $a\in\mathbb R$: $X(t,a+1)=X(t,a)+1$, $\;m(t,X(t,a))\,\partial_aX(t,a)=1$ and $\partial_tX(t,a)=v(t,X(t,a))$.

Write $s=\partial_aX$ and $w(t,a)=v(t,X(t,a))$. Then, for every $t\in I$:

1. $s(t,\cdot)$ and $w(t,\cdot)$ are $1$-periodic;
2. $\partial_ts(t,a)=\partial_aw(t,a)$ for every $a$ (the derivative of $\tau\mapsto\partial_aX(\tau,a)$ at $\tau=t$ equals the derivative of $b\mapsto v(t,X(t,b))$ at $b=a$);
3. $m(t,X(t,a))=s(t,a)^{-1}$ for every $a$;
4. for every continuous $1$-periodic $\varphi:\mathbb R\to\mathbb R$, $\displaystyle\int_0^1\varphi(x)\,m(t,x)\,dx=\int_0^1\varphi(X(t,a))\,da$.

## Why it matters

These are the identities that translate quantities of the Eulerian pair $(m,v)$ into the Lagrangian pair $(s,w)$, where the continuity equation reads $\partial_ts=\partial_aw$. They are used with the lift of [[Periodic-Mass-Coordinates-Existence]].

## Proof idea

Differentiating $X(t,a+1)=X(t,a)+1$ in $a$ gives periodicity of $s$; periodicity of $w$ follows from the lift property and periodicity of $v$. Item 2 is the symmetry of mixed second derivatives of the $C^2$ function $X$ combined with $\partial_tX=v(t,X)$. Item 3 is the Jacobian relation. Item 4 is the change of variables $x=X(t,a)$ for the smooth lift, which carries $[0,1]$ onto a period, and $m(X)\,\partial_aX=1$.

## Fidelity

No printed source states it: this is a project lemma collecting the mass-coordinate dictionary of one-dimensional first-order mean-field games. Every hypothesis the proof uses is printed above. The continuity equation and the positivity and unit mass of $m$ are not assumed here because the Jacobian relation already encodes them; the result is therefore valid for any lift $X$ with the three listed properties. The hypotheses are satisfiable, for instance by $m\equiv1$, $v\equiv0$, $X(t,a)=a$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.PeriodicMassCoordinates`

**Lean:** `PDEBase.FokkerPlanck.periodic_mass_coordinates_dictionary`, in `PDEBase.FokkerPlanck.PeriodicMassCoordinates`

```lean
PDEBase.FokkerPlanck.periodic_mass_coordinates_dictionary {I : Set ℝ} (hI : IsOpen I)
  {m v X : ℝ → ℝ → ℝ} (hX : ContDiffOn ℝ (↑⊤) (Function.uncurry X) (I ×ˢ Set.univ))
  (hm_cont : ContinuousOn (Function.uncurry m) (I ×ˢ Set.univ))
  (hm_per : ∀ t ∈ I, Function.Periodic (m t) 1) (hv_per : ∀ t ∈ I, Function.Periodic (v t) 1)
  (hX_lift : ∀ t ∈ I, ∀ (a : ℝ), X t (a + 1) = X t a + 1)
  (hX_jac : ∀ t ∈ I, ∀ (a : ℝ), m t (X t a) * deriv (X t) a = 1)
  (hX_vel : ∀ t ∈ I, ∀ (a : ℝ), deriv (fun τ => X τ a) t = v t (X t a)) :
  (∀ t ∈ I, Function.Periodic (deriv (X t)) 1) ∧
    (∀ t ∈ I, Function.Periodic (fun a => v t (X t a)) 1) ∧
      (∀ t ∈ I, ∀ (a : ℝ), deriv (fun τ => deriv (X τ) a) t = deriv (fun b => v t (X t b)) a) ∧
        (∀ t ∈ I, ∀ (a : ℝ), m t (X t a) = (deriv (X t) a)⁻¹) ∧
          ∀ t ∈ I,
            ∀ (φ : ℝ → ℝ),
              Continuous φ →
                Function.Periodic φ 1 →
                  ∫ (x : ℝ) in 0..1, φ x * m t x = ∫ (a : ℝ) in 0..1, φ (X t a)
```

**Proof record:** [[Periodic-Mass-Coordinates-Dictionary.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
