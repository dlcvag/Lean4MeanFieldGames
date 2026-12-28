# Fidelity comparison: Gronwall-Integral-Form

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source read: Brezis 2011, proof of uniqueness in Theorem 7.3, printed p. 185 (PDF p. 200). For two solutions, φ(t)=||u(t)−v(t)|| is continuous and nonnegative and satisfies φ(t)≤L∫₀ᵗφ(s)ds, where L≥0 is a Lipschitz constant; hence φ=0. A general compact-interval estimate with a real additive constant C is an unprinted project consequence. Independently, for continuous φ and L≥0, φ(t)≤C+L∫ₐᵗφ gives φ(t)≤Ce^{L(t−a)} even for signed C and φ, by applying the integrating factor to the cumulative integral.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| φ | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| a | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| b | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| C | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| L | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hL | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hφ | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hbound | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| t in hbound | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| t∈Icc a b in hbound | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| t in conclusion | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| t∈Icc a b in conclusion | ruled | Plan.md section 7: explicitly unprinted project lemma, proof below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| s in the interval integral | typing | Dummy integration variable, with orientation a..t. |

## Comparison and checks

Verdict: PASS

The note, production declaration and independent challenge agree. No project-defined structure or opaque predicate enters the statement. Coherence printed no warning or failure for this note. Fidelity correctly says Brezis supplies the zero-additive-constant uniqueness context, not this full statement. Independent proof: if a≤b, continuity makes I(t)=∫ₐᵗφ differentiable on the interval with I′=φ. Let H=C+LI. Then H′=Lφ≤LH since L≥0, so e^(−L(t−a))H(t)≤H(a)=C. Since φ≤H the claimed estimate follows for signed C and signed φ, without adding positivity hypotheses. If a>b both universally quantified interval claims are empty; if a=b the hypothesis directly gives φ(a)≤C. L=0 gives φ≤C. φ(t)=C exp(L(t−a)) on a nonempty interval is a sharp witness, including negative C. Every integral in the premise is integrable over its relevant compact subinterval. The displayed exponential depends only on the given L and t−a, exactly as stated.
