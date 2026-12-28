# Claude audit of Stationary-MFG-Ergodic-Constant-Bound

## Premises (source first)
Source: `GPV` (`literature/books/GomesPimentelVoskanyan2016.pdf`), Chapter 6, standing assumptions p. 61, Corollary 6.4, pp. 62–63.

- Standing assumptions as for Propositions 6.1 and 6.3: (6.1) on T^d, V C^∞, F local or nonlocal, classical solution u, m C^∞, m > 0, ∫ m = 1, ε ≥ 0; (6.4) `∫ F(m) ≤ C + ½ ∫ m F(m)` for the estimates that need it.
- Corollary 6.4: if (u, m, H) is a classical solution of (6.1) and F ≥ 0, there is a constant C, not depending on the particular solution, with |H| ≤ C. Proof: Prop. 6.3 gives |Du|^2 ∈ L^1, (6.4) gives F(m) ∈ L^1, and integrating the HJ equation bounds H (with Prop. 6.1 for the upper side).
- Constant dependence: C depends on the data (sup |V| and the constant of (6.4)), not on the solution.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | standing | dimension, any d |
| ε : ℝ | standing | viscosity |
| hε : 0 ≤ ε | standing | estimates of 6.1–6.4 are for ε ≥ 0 |
| Hbar : ℝ | source | ergodic constant H |
| CF : ℝ | source | the constant of (6.4) |
| MV : ℝ | standing | a bound for the smooth V |
| V, u, m : SmoothPeriodic d | standing | C^∞ functions on T^d |
| SmoothPeriodic field toFun | typing | underlying function |
| SmoothPeriodic field smooth | standing | C^∞ |
| SmoothPeriodic field periodic | standing | functions on T^d |
| F : ℝ → ℝ | ruled (plan.md section 7, "Restricted statements and project lemmas") | local coupling only, stated in the Fidelity section; totalized off (0, ∞) |
| hF_cont : ContinuousOn F (Ioi 0) | standing | weaker than C^∞ on m > 0 |
| hm_pos | standing | classical solution, m > 0 |
| hm_mass | standing | ∫ m = 1 |
| hF_nonneg : ∀ s > 0, 0 ≤ F s | source | "Suppose that F ≥ 0" |
| hHJ | source | first equation of (6.1) |
| hFP | source | second equation of (6.1) |
| hV_bdd | standing | sup norm of V, names the constant |
| hF_cond | source | (6.4) with C = CF, for this m only (weaker hypothesis) |

## Definitions used
As in the companion audits: `partialDeriv` is genuine on smooth functions; `euclideanCell d` is the unit cell of measure 1; no `sSup` in this statement.

## Constants and witnesses
The bound 2·CF + 3·MV depends only on the constant of (6.4) and the bound on V; not on u, m, ε, Hbar or d. Matches "C not depending on the particular solution".

## Proof sketch check
Lower side: integrate HJ over the cell; ∫ Δu = 0, so Hbar = ∫ ½|Du|^2 + ∫ V − ∫ F(m) ≥ −MV − ∫ F(m). By the energy bound, ½ ∫ m F(m) ≤ CF + 2MV (the |Du|^2(1+m) term is ≥ 0), so by (6.4) ∫ F(m) ≤ CF + (CF + 2MV) = 2CF + 2MV, giving Hbar ≥ −(2CF + 3MV). Upper side: Prop. 6.1 gives Hbar ≤ sup V ≤ MV, and MV ≤ 2CF + 3MV because 0 ≤ ∫ F(m) ≤ 2CF + 2MV (F ≥ 0 on m > 0). Hence |Hbar| ≤ 2CF + 3MV. The statement is true and is a faithful explicit form of the corollary.

## Note against Lean (and challenge)
Note Statement, Lean declaration and challenge target agree in every binder and the conclusion.

## Vacuity and junk values
Integrands continuous on the bounded cell, so every integral is genuine. Satisfiable: u = 0, m = 1, V = 0, F = 0, Hbar = 0, CF = MV = 0. CF and MV are not assumed nonnegative, but MV ≥ |V 0| ≥ 0 and CF + MV ≥ 0 are forced, so no case is lost or made vacuous.

## Coherence
`mfg.py coherence` printed no warning for this statement.

## Remark (not affecting the verdict)
The challenge docstring places Corollary 6.4 in "Section 6.1"; it is Section 6.2. The note is right.

Verdict: PASS
