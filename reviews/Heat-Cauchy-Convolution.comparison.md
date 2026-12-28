# Fidelity comparison — Heat-Cauchy-Convolution

Auditor: codex. Date: 2026-11-30.

## Source premises (recorded before opening Lean or challenges)

Source: Evans2010.pdf, printed pp. 46–48, section 2.3.1(b), formula (9). Local sources were inspected directly; no other comparison was read.

For x∈Rⁿ and t>0, u(x,t)=∫Rⁿ Φ(x−y,t)g(y)dy. Φ(z,t)=(4πt)^(−n/2) exp(−|z|²/(4t)) for positive t, and zero for negative/nonpositive times under the displayed convention. The adjoining solution theorem assumes g continuous and bounded. n is a positive integer in the PDE setting. No claim that arbitrary divergent integrals give classical solutions.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, including n=0; harmless Euclidean extension, plan.md section 14 | ruled |
| g : EuclideanSpace ℝ (Fin n) → ℝ | source |
| x : EuclideanSpace ℝ (Fin n) | source |
| t : ℝ; positive in source, totalized outside it as stated | typing |
| y : EuclideanSpace ℝ (Fin n), integration variable | source |
| heatKernel n z t: n | source |
| heatKernel n z t: z | source |
| heatKernel n z t: t | typing |

## Comparison

Verdict: PASS

Source against note: the convolution formula agrees, and the Statement expressly separates its integrable positive-time meaning from totalized values. Continuity and boundedness of g belong to Evans's solution theorem, not an extra hidden assertion here that arbitrary g solves the PDE. The note points to a separate solution result. Two citation/documentation corrections are advisable: the displayed formula on printed p. 47 is (9), not (5); and the Fidelity paragraph's old file locations/no-Heat-Kernel-note claim is stale. The actual definition is in `PDEBase/Spec/Parabolic/Heat.lean:54`. These do not change its mathematical meaning.

Note against Lean: the integral is with canonical Euclidean Lebesgue volume, scalar multiplication is ordinary multiplication, the spatial argument is x−y, and the time is t. Expanding heatKernel gives exactly the displayed real-power Gaussian. There are no project bundles or hidden hypotheses. Its auxiliary binders are included in the table.

Definition checks:

- Body: PASS. It is the specified spatial convolution.
- Carrier/type: PASS as an explicitly totalized real function; not an extended nonnegative integral or a claim of convergence for all g.
- Representatives: PASS. There are no quotient representatives; for fixed x,t, a.e.-equal integrands have identical integrals, including the nonintegrability convention.
- Characterization: PASS wherever the source formula is defined, in particular bounded continuous g and t>0. The full total extension is accurately disclosed.
- Arbitrary choice: PASS with caveat already in Statement. Nonintegrability returns zero and nonpositive times use real-power/division conventions. These values carry no classical-solution claim.

Independent check for the n=0 extension (plan.md section 14): the Euclidean space is one point, volume has mass one, the positive-time kernel is 1 and convolution is g at that point. Thus the same formula remains meaningful, with no geometric theorem generalized beyond the permitted Euclidean setting. For n≥1 and bounded continuous g, the Gaussian mass is one and |Φg|≤‖g‖∞Φ proves integrability. g=1 gives u=1 at positive times, and g=0 gives zero, so the useful regime is non-vacuous.

Junk test: in dimension one, g(y)=exp(y²), x=0,t=1 gives a positive divergent Gaussian-weighted integral. Lean returns zero; the Statement expressly says so instead of asserting a classical convolution exists. At t=0 the formula is not an initial-value theorem. Real powers, not natural exponents, implement −n/2 correctly. The standard known traps about compact support, vector-valued duality and weak L¹ compactness do not occur. No constants or witnesses are output; no weak PDE target is being substituted for a theorem.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 for stale built book/status editions. Its five task-status warnings concern other notes; it also reports 392 upstream declarations without notes in aggregate. No target-specific warning or zero-argument Prop warning was printed for this note. No generated files were rewritten. This audit checked source text, signatures and definition bodies; it did not rebuild Lean. No other comparison or seeded-test fixture was read.
