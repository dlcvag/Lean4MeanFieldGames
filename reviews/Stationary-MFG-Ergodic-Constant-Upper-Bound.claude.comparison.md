# Claude audit of Stationary-MFG-Ergodic-Constant-Upper-Bound

## Premises (source first)
Source: `GPV` (Gomes, Pimentel, Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`), Chapter 6, standing assumptions p. 61, Proposition 6.1, p. 62.

- Standing: system (6.1) on the torus T^d, `-ε Δu + |Du|^2/2 + V(x) = F(m) + H`, `-ε Δm - div(m Du) = 0`, unknowns u, m : T^d → R, m ≥ 0, ∫ m = 1, H ∈ R. V is C^∞. F is local (F : R^+ → R, C^∞ on m > 0) or nonlocal (F : P(T^d) → C^∞(T^d)). A classical solution has u, m C^∞ and m > 0. The estimates of 6.1–6.4 hold for every ε ≥ 0; d is arbitrary.
- Proposition 6.1: for u a classical solution of (6.1) and F ≥ 0, `H ≤ sup_{T^d} V`. Quantifiers: for all ε ≥ 0, V, F ≥ 0, and every classical solution (u, m, H).
- Proof: u attains a minimum at x0; Du(x0) = 0 and Δu(x0) ≥ 0, so V(x0) ≥ H + F(m(x0)) ≥ H.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | standing | dimension of T^d, any d (d = 0 included, harmless) |
| ε : ℝ | standing | viscosity |
| hε : 0 ≤ ε | standing | estimates of 6.1–6.4 are for ε ≥ 0 |
| Hbar : ℝ | source | the ergodic constant H |
| V : SmoothPeriodic d | standing | V ∈ C^∞(T^d), as a smooth Z^d-periodic lift |
| u : SmoothPeriodic d | standing | u C^∞ (classical solution) |
| m : SmoothPeriodic d | standing | m C^∞ (classical solution) |
| SmoothPeriodic field toFun | typing | the underlying function on EuclideanSpace ℝ (Fin d) |
| SmoothPeriodic field smooth (ContDiff ℝ ∞) | standing | all functions C^∞ |
| SmoothPeriodic field periodic (IsPeriodic, integer shifts) | standing | functions on T^d |
| F : ℝ → ℝ | ruled (plan.md section 7, "Restricted statements and project lemmas") | local coupling only; the nonlocal case of p. 61 is not covered, and the Fidelity section says so; values at s ≤ 0 are a totalization never used since m > 0 |
| hm_pos : ∀ x, 0 < m x | standing | classical solutions have m > 0 |
| hF_nonneg : ∀ s > 0, 0 ≤ F s | source | "Suppose that F ≥ 0", on the domain where F is used |
| hHJ (HJ equation at every x) | source | first equation of (6.1), Δu written as Σ ∂_i∂_i u |

The Fokker–Planck equation and ∫ m = 1 are dropped; that only weakens the hypotheses (the proof never uses them).

## Definitions used
- `partialDeriv i f x = fderiv ℝ f x (single i 1)`: the classical i-th partial derivative. Applied to smooth u and to the smooth `partialDeriv i u`, so no `fderiv` junk 0 occurs.
- `SmoothPeriodic d`: ContDiff ℝ ∞ plus invariance under integer translations; a faithful model of C^∞(T^d).
- `sSup (Set.range V)`: real sSup, which is 0 on an empty or unbounded-above set. Here the range is nonempty, and bounded above because V is continuous and periodic, hence equal to its image of the compact cube [0,1]^d. So `sSup` is the genuine sup V, no junk value.

## Constants and witnesses
No constants: the bound is sup V itself, as in the source.

## Note against Lean (and challenge)
The note's Statement, the Lean declaration and the target in `Challenges/MFG/StationaryExistence/FirstOrderEnergy.lean` agree: same binders and the same conclusion `Hbar ≤ sSup (Set.range V)`. The HJ equation matches (6.1) term by term (−εΔu + ½|Du|² + V = F(m) + H).

## Proof sketch check
u continuous and periodic attains a global minimum at x0; there each ∂_i u(x0) = 0 and ∂_i∂_i u(x0) ≥ 0 (one-variable second-derivative test on the C^2 function t ↦ u(x0 + t e_i)). With ε ≥ 0 and F(m(x0)) ≥ 0 (m(x0) > 0), the equation at x0 gives Hbar ≤ V(x0) ≤ sup V. True for d = 0 too (empty sums, Hbar ≤ V(0)).

## Vacuity and junk values
Satisfiable for every d and ε ≥ 0: u = 0, m = 1, V = c, F = 0, Hbar = c. No integrals. Derivatives genuine, sSup genuine (above).

## Coherence
`mfg.py coherence` printed no warning for this statement (its only failures are the out-of-date built book editions).

## Remark (not affecting the verdict)
The challenge's module docstring cites "Section 6.1, printed p. 62" for all three targets; Propositions 6.3 and Corollary 6.4 are in Section 6.2 (pp. 62–63). The note's Fidelity section has it right.

Verdict: PASS
