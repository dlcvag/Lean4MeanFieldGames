# Fidelity comparison — Heat-Duhamel-Formula

Auditor: codex. Date: 2026-11-30.

## Source premises (recorded before opening Lean or challenges)

Source: Evans2010.pdf, printed pp. 49–51, section 2.3.1(c), formula (13). Local sources were inspected directly; no other comparison was read.

For x∈Rⁿ, t>0, integrate Φ(x−y,t−s)f(y,s) over y∈Rⁿ and then s∈(0,t). Source proves the zero-initial-data forced heat equation under f∈C¹₂(Rⁿ×[0,∞)) with compact support. The kernel singularity at s=t must not be differentiated through without justification; integration ignores the endpoint. This formula alone is not the PDE solution theorem.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, including n=0; harmless Euclidean extension, plan.md section 14 | ruled |
| f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ | source |
| x : EuclideanSpace ℝ (Fin n) | source |
| t : ℝ; positive in source, totalized outside it as stated | typing |
| s : ℝ, outer integration variable from 0 to t | source |
| y : EuclideanSpace ℝ (Fin n), spatial integration variable | source |
| heatKernel n z τ: n | source |
| heatKernel n z τ: z | source |
| heatKernel n z τ: τ | typing |

## Comparison

Verdict: PASS

Source against note: the iterated integral agrees with Evans (13), including the order of integration, forcing f(y,s), time lag t−s, and zero initial data. The source formula is printed on p. 49, not p. 50 (the solution theorem begins on p. 50). The note's old implementation paths/no-kernel-note claim is also stale: the actual definition is `PDEBase/Spec/Parabolic/Heat.lean:78`. These are citation/documentation nits, not mathematical discrepancies.

Note against Lean: the outer operation is an oriented interval integral 0..t; for positive t it agrees with Lebesgue integration over (0,t), endpoints being null. The inner operation uses Euclidean volume. Curried f is the same as a function on the product. Expanding heatKernel gives the displayed Gaussian. No project structures or hidden hypotheses are used.

Definition checks:

- Body: PASS. Both integrations and both translated arguments are correct.
- Carrier/type: PASS as the totalized real-valued formula described in the Statement, not an unconditional solution operator on arbitrary forcing.
- Representatives: PASS. No quotient choices; a.e. equality in each relevant integration variable preserves the corresponding integral. Joint a.e. changes are covered by Fubini's null-section property.
- Characterization: PASS in the integrable positive-time regime of Evans. It does not replace the separately stated regularity/PDE/initial-data theorem.
- Arbitrary choice: PASS with the stated convention. Each nonintegrable integral returns zero. At t=0 the outer integral is zero. At negative times its orientation and the kernel's algebraic totalization are library conventions, not source claims.

Independent check for n=0 (plan.md section 14): the one-point spatial volume is one and the kernel is 1 for positive time lags, giving ∫₀ᵗ f(0,s)ds, the ordinary forced scalar evolution formula. For the source's compactly supported smooth forcing, boundedness gives |∫Φ f|≤‖f‖∞ for 0≤s<t; hence outer integrability on a finite interval, once measurability is noted. The s=t singular value is immaterial since a singleton is null. f=0 is a witness; f=1 gives t at t>0 in the broader integrable regime, so this is not identically zero.

A positive forcing such as f(y,s)=exp(y⁴) in one dimension yields nonintegrable spatial slices for every s<t; Lean's zero inner values are deliberate junk and are explicitly disclosed. The note does not infer a PDE solution for this example. The inspected implementation contains integrability lemmas for bounded shifted Gaussian products and Duhamel slices, consistent with its claim about downstream use. No compact-support-as-test-function substitution, vector target, L∞ dual identification or weak L¹ compactness assertion occurs. There are no output constants/witnesses.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 for stale built book/status editions. Its five task-status warnings concern other notes; it also reports 392 upstream declarations without notes in aggregate. No target-specific warning or zero-argument Prop warning was printed for this note. No generated files were rewritten. This audit checked source text, signatures and definition bodies; it did not rebuild Lean. No other comparison or seeded-test fixture was read.
