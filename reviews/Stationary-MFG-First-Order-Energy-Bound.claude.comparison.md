# Claude audit of Stationary-MFG-First-Order-Energy-Bound

## Premises (source first)
Source: `GPV` (`literature/books/GomesPimentelVoskanyan2016.pdf`), Chapter 6, standing assumptions p. 61, Proposition 6.3, p. 62.

- Standing: system (6.1) on T^d, `-ε Δu + |Du|^2/2 + V(x) = F(m) + H`, `-ε Δm - div(m Du) = 0`, m ≥ 0, ∫ m = 1, H ∈ R. V C^∞. F local (C^∞ on m > 0) or nonlocal. Classical solution: u, m C^∞, m > 0. Estimates hold for every ε ≥ 0, any d.
- (6.4), required "for some of the estimates": `∫ F(m) ≤ C + ½ ∫ m F(m)`.
- Proposition 6.3: there is a constant C such that every classical solution (u, m, H) of (6.1) satisfies `∫ |Du|^2/2 (1+m) + ½ F(m) m dx ≤ C`. The proof uses (6.4) and the identity (6.6) `∫ |Du|^2/2 (1+m) + m F(m) = ∫ V(m−1) + F(m)`. Quantifiers: C depends on the data (V through its sup norm, and the constant of (6.4)), not on the solution.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | standing | dimension, any d |
| ε : ℝ | standing | viscosity; the hypothesis ε ≥ 0 is dropped, which only strengthens the result (the ε terms cancel by parts for any real ε) |
| Hbar : ℝ | source | ergodic constant H |
| CF : ℝ | source | the constant C of (6.4) |
| MV : ℝ | standing | a bound for the smooth V on T^d (the C of Prop. 6.3 depends on it) |
| V, u, m : SmoothPeriodic d | standing | C^∞ functions on T^d |
| SmoothPeriodic field toFun | typing | underlying function |
| SmoothPeriodic field smooth | standing | C^∞ |
| SmoothPeriodic field periodic | standing | functions on T^d |
| F : ℝ → ℝ | ruled (plan.md section 7, "Restricted statements and project lemmas") | local coupling only, as the Fidelity section says; totalized off (0, ∞) |
| hF_cont : ContinuousOn F (Ioi 0) | standing | weaker than the source's C^∞ on m > 0 |
| hm_pos : ∀ x, 0 < m x | standing | classical solution |
| hm_mass : ∫_cell m = 1 | standing | ∫ m = 1 |
| hHJ | source | first equation of (6.1) |
| hFP | source | second equation of (6.1), div(m Du) written as Σ ∂_i(m ∂_i u) |
| hV_bdd : ∀ x, abs (V x) ≤ MV | standing | sup norm of V; names the constant |
| hF_cond | source | (6.4) with C = CF, assumed only for this m, which is weaker than assuming it of F |

## Definitions used
`partialDeriv` is the classical partial derivative; applied only to smooth functions (u, m, ∂_i u, ∂_i m, m·∂_i u), so never the junk 0. `euclideanCell d = (0,1]^d` in Euclidean coordinates, a fundamental domain of Z^d with Lebesgue measure 1, so `∫ x in euclideanCell d` is the integral over T^d. `SmoothPeriodic` as in the upper-bound audit.

## Constants and witnesses
The conclusion's constant is CF + 2·MV: it depends only on the constant of (6.4) and the bound on V, not on u, m, Hbar, ε or d. That matches the source's "constant C" for all classical solutions, made explicit.

## Proof sketch check
Multiply HJ by (m−1), FP by −u, add, integrate over the cell. Periodic integration by parts: ∫ Δu = 0, ∫ (−εΔu) m + ε (Δm) u = 0, ∫ div(m Du) u = −∫ m |Du|^2. The sum gives −∫ |Du|^2/2 (1+m) + ∫ V(m−1) = ∫ m F(m) − ∫ F(m) − 0·Hbar (since ∫(m−1) = 0), i.e. (6.6). Then V(m−1) ≤ MV(m+1), integrating to 2 MV, and (6.4) gives ∫ F(m) ≤ CF + ½∫ mF(m), so ∫ |Du|^2/2 (1+m) + ½ ∫ m F(m) ≤ CF + 2MV. This is exactly the Lean conclusion, and needs no sign of ε and no F ≥ 0.

## Note against Lean (and challenge)
Note Statement, Lean declaration and challenge target agree in every binder and the conclusion; the integrand `(½ Σ (∂_i u)^2)(1+m) + ½ (m F(m))` is (6.5).

## Vacuity and junk values
All integrands are continuous on R^d (F∘m is continuous since m > 0 and F is continuous on (0, ∞)), hence bounded on the bounded cell and integrable: no Bochner junk 0. hF_cond cannot hold by a junk value either. Satisfiable: u = 0, m = 1, V = 0, F = 0, Hbar = 0, CF = MV = 0, any ε. d = 0 gives the non-vacuous ½ F(1) ≤ CF + 2MV.

## Coherence
`mfg.py coherence` printed no warning for this statement.

## Remark (not affecting the verdict)
The challenge docstring places Prop. 6.3 in "Section 6.1"; it is Section 6.2. The note is right.

Verdict: PASS
