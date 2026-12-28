---
type: "theorem"
title: "Existence of a weak solution on a box (Theorem thm:mainalt)"
summary: "Under the standing assumptions, positive data, an even Hamiltonian, the Hölder condition and the uniqueness exponent, the MFG system on a box has a weak solution."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.thm_mainalt_existence"]
challenge: "Challenges.Papers.GomesRicciardi2026.MainTheorems"
task: "GR-MAIN-EXISTENCE"
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

Let $a,b\in\mathbb{R}^N$, with the [[GR-Box-And-Cylinder|box and cylinder]] they define, $T\in\mathbb{R}$, a Hamiltonian $H$ with gradient $H_p$, a coupling $f$, data $m_0$, $j$, $u_T$ and numbers $q,r,C,C_d$. Assume:
- the [[GR-Standing-Assumptions|standing assumptions]] with exponents $q,r$ and constant $C$;
- the initial density and inflow are [[GR-Positive-Data|strictly positive and bounded]] with constant $C_d$;
- $H$ is [[GR-Even-Hamiltonian|even in each momentum coordinate]];
- $H$ satisfies the [[GR-Holder-Hamiltonian|Hölder condition]] with exponents $q,r$;
- $q,r$ satisfy the [[GR-Uniqueness-Exponent|uniqueness condition]].

Then there are functions $u,m$ on space-time, a vector field $g$, a finite signed measure $\tau$ and functions $u_0,u_T^{\rm tr},u_{\rm lat}$ such that $(u,m)$ is a [[GR-Weak-Solution|weak solution]] with these witnesses.

## Why it matters

It is the existence half of the paper's theorem for a rectangular domain. With [[GR-Theorem-Mainalt-Uniqueness]] it gives a unique density.

## Proof idea

As in the paper, by the variational method. The primal problem over $C^1$ subsolutions and the dual problem over pairs $(m,w)$ satisfying the transport equation are in duality by the Fenchel–Rockafellar theorem (`duality`); the relaxed problem over pairs $(v,\alpha)$ of a BV subsolution and a source has the same value, by regularizing subsolutions by reflection across the faces and convolution (`lem:regularization2`, `thm:duality`); it has a minimizer by compactness and the Hölder estimate in time (`pro:ex_relax`); and a minimizer together with the dual minimizer gives a weak solution (`teo:ex_mfg`). The terminal condition $u(T)=u_T$ is obtained by choosing the minimizer: the maximum of a minimizer with the barrier $u_T-K(T-t)$ is again a minimizer, and attains $u_T$, as in Cardaliaguet's work on weak solutions with local coupling. The departures from the printed argument, each accepted by the owner on 24 November 2026, are listed in `docs/proposals/GR-SUMMARY.md`, sections 4 and 5, and the findings in the paper's record.

## Fidelity

This is Theorem `thm:mainalt` (`final_version.tex`, l. 2410–2413), first sentence.

- **Hypotheses.** As printed: Assumptions `hp`, `hp3`, `hp4`, `hprect` and items `item6.5`, `item7` of `hp2`. The uniqueness condition is printed among the hypotheses and kept, although the proof of existence does not use it.
- **Solution space.** The theorem prints $(u,m)\in L^1(0,T;W^{1,1}(\Omega))\times L^1(Q_T)$ (l. 2413) and says "in the sense of Definition `defmfg`", whose space is $BV(Q_T)\times L^q(Q_T)$. The challenge uses Definition `defmfg`; the printed space is a misprint (row 5 of `paper_registry/misprints/GomesRicciardi2026.md`), as `thm:main` (l. 424–427) shows. The owner decided this on 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 5).
- **Non-vacuity.** The hypotheses can all hold at once: `Papers.GomesRicciardi2026.NonVacuity` proves them for $N=1$, $H(x,p)=p^2$, $f(t,x,m)=m$, $m_0=j=1$, $u_T=0$, $q=r=2$, and applies the theorem to that instance.
- **Witnesses.** The conclusion is an existential over the derivatives and traces of $u$, which are determined by $u$ up to null sets.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesRicciardi2026.MainTheorems`

**Lean:** `GomesRicciardiChallenge.thm_mainalt_existence`, in `Papers.GomesRicciardi2026.MainTheorems`

```lean
GomesRicciardiChallenge.thm_mainalt_existence {N : ℕ} (a b : GomesRicciardiChallenge.Point N)
  (T : ℝ) (H : GomesRicciardiChallenge.Point N → GomesRicciardiChallenge.Point N → ℝ)
  (Hp :
    GomesRicciardiChallenge.Point N →
      GomesRicciardiChallenge.Point N → GomesRicciardiChallenge.Point N)
  (f : ℝ → GomesRicciardiChallenge.Point N → ℝ → ℝ) (m0 : GomesRicciardiChallenge.Point N → ℝ)
  (j : GomesRicciardiChallenge.SpaceTime N → ℝ) (uT : GomesRicciardiChallenge.Point N → ℝ)
  (q r C Cd : ℝ) (hp : GomesRicciardiChallenge.Hypothesis a b T H Hp f m0 j uT q r C)
  (hpos : GomesRicciardiChallenge.HypothesisPositive a b T m0 j Cd)
  (heven : GomesRicciardiChallenge.HypothesisEven a b H)
  (hholder : GomesRicciardiChallenge.HypothesisHolder a b H q r)
  (huniq : GomesRicciardiChallenge.HypothesisUniqueness N q r) :
  ∃ u m g τ u0 uEnd uLat,
    GomesRicciardiChallenge.IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat
```

**Proof record:** [[GR-Theorem-Mainalt-Existence.proof]]

## Lean dependencies

- [[GR-Box-And-Cylinder]]
- [[GR-Even-Hamiltonian]]
- [[GR-Holder-Hamiltonian]]
- [[GR-Positive-Data]]
- [[GR-Standing-Assumptions]]
- [[GR-Uniqueness-Exponent]]
- [[GR-Weak-Solution]]
<!-- generated:end -->
