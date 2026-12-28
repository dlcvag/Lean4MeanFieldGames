# Fidelity comparison: Numerical-Range-Convex

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

Brezis, Functional Analysis (local literature/books/foundations/Brezis2011.pdf), Section 11.4, Proposition 11.33, printed pp. 367–368, PDF pp. 382–383. Standing setting: H is a complex Hilbert space; T is any bounded linear operator H → H. W(T) consists of (Tu,u) for all unit u, with inner product linear in its first slot. The final clause asserts convexity over real coefficients of W(T). It is not convexity over complex coefficients, nor merely of its closure. The other clauses concern spectrum inclusion and a resolvent bound; this audit concerns the final clause alone.

This premises section was written before opening the target Lean or challenge. Only citation metadata and Fidelity text were consulted to locate sources. No other comparison was read.

Verdict: PASS — The final clause of Brezis Proposition 11.33 is preserved; dropping completeness is justified.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / provenance |
|---|---|---|
| H : Type* | typing | Carrier universe; no dimensional restriction. |
| [NormedAddCommGroup H] | standing | Additive normed structure of an inner product space. |
| [InnerProductSpace ℂ H] without CompleteSpace | ruled | plan.md §14: functional analysis in the inner-product setting actually needed; proof below needs only a two-dimensional span. |
| T : H →L[ℂ] H | source | Any bounded complex-linear operator. |
| u : H, ‖u‖=1 in numericalRange | source | Every unit vector, existentially witnessing a value. |
| z : ℂ in numericalRange | typing | Carrier of the set of numerical values. |
| z₀,z₁∈W(T); a,b≥0; a+b=1 in Convex ℝ | source | Usual real convex combinations, including endpoints. |

## Comparison and independent generalization proof

The note expressly restricts coverage to convexity, not the spectrum/resolvent clauses, and expressly records omission of completeness. The actual signature in `NumericalRangeConvex.lean` matches the note. `numericalRange` in `Spec/FunctionalAnalysis/NumericalRange.lean` uses ⟨u,Tu⟩ with conjugate-linear first slot, exactly Brezis's linear-first-slot (Tu,u), not its complex conjugate.

Independent proof without completeness: take two distinct numerical values z₀,z₁ with unit representatives f,g. Normalize T to S=(T−z₀I)/(z₁−z₀), so its values at f,g are 0,1. The vectors are linearly independent, since dependent unit vectors differ only by a phase and have the same numerical value. Choose a phase ω so the imaginary part of ⟨ωf,Sg⟩+⟨g,S(ωf)⟩ vanishes: it is a real sinusoid in the phase, hence has a zero. For 0≤s≤1 the vector (1−s)ωf+sg never vanishes. Its normalized numerical value is real and continuous, with endpoint values 0,1. The intermediate value theorem gives every t∈[0,1], and undoing the affine normalization gives the desired segment. Equal values are immediate. This uses no completion of H and serves the shared operator-theory result allowed by §14.

Definition checks: body PASS (unit-vector image); carrier PASS (subset of ℂ); representatives PASS (no quotient, phase invariance holds); characterization PASS (exact numerical range, not closed or convex hull); arbitrary choice PASS (existential representatives do not define a chosen set). The convex-combination representative may depend on T,f,g,t; no uniform or independent choice is asserted.

Non-vacuity: H=ℂ,T=identity yields W={1}. The zero space yields the genuinely empty, convex numerical range. No positive dimension, finite dimension, or compactness of W is assumed. There are no derivatives, integrals or divisions in the statement; proof normalization divides only when z₁≠z₀ and by norms of nonzero vectors. No L∞ duality, L¹ weak compactness or support trap is implicated. The target is the full convexity clause.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement and no nullary-Prop warning in these targets. It exited 1 because the built book edition is out of date; its five task-status warnings concern FGU/GPSM notes outside this batch, and it reported 388 unnoted upstream declarations globally. That global failure is not evidence of a fault in this theorem. No build, audit registration, approval, review command, or git write was performed. This comparison checks fidelity, not a new kernel replay.
