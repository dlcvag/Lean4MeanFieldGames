# Fidelity comparison: Density-Power-Lq-Holder-Interpolation

Auditor: codex. Date: 2026-11-24.

## Source reconstruction (premises first)

Source premises recorded before opening the note statement, Lean, or challenge. Source: literature/books/GomesPimentelVoskanyan2016.pdf, printed p. 42, Lemma 4.14, equations (4.21)-(4.25), and Proposition 4.10. On the normalized unit torus in dimension d>2, choose beta_0>1, theta>1, beta_n=theta^n beta_0, and 1<q<d/(d-2). For every smooth nonnegative density m with integral m=1, the L^q norm of m^beta_(n+1) is bounded by C (integral m^beta_n)^(theta kappa) (1+integral |D(m^(beta_(n+1)/2))|^2)^(1-kappa), with kappa=(d+2q-dq)/(q((theta-1)d+2)), and 2*=2d/(d-2). The proof first obtains (4.24), the Holder interpolation bound using the higher moment, without a constant or the mass assumption, and then uses the Sobolev bound (4.25). The constant is uniform in m; its allowed inputs are the fixed dimension and exponents. Every n and each fixed time slice are admissible. Smoothness and compactness ensure meaningful finite integrals; mass one supplies the lower-order Sobolev term.

## Binder and hypothesis classification

The shared rows apply separately to each of the two declarations. All binders are universal, including C_S and G in the second declaration. No project-defined bundle occurs. `s` and `κ` are locally defined expressions, not chosen constants.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe bookkeeping. |
| `α : Type u_1` | ruled | plan.md section 14 allows general-measure Lp estimates; independent proof below. |
| `[MeasurableSpace α]` | typing | Sigma algebra required for integration. |
| `μ : Measure α` | ruled | plan.md section 14: general measures include the intended periodic-cell applications. |
| `d : ℝ` | ruled | plan.md section 14: only its algebraic critical exponent is used; proof below. |
| `θ : ℝ` | source | Multiplier (4.21). |
| `β : ℝ` | ruled | plan.md section 14: arbitrary positive exponent in place of beta_n. |
| `q : ℝ` | source | Lq exponent in (4.22). |
| `hd : 2 < d` | standing | Regime of the critical Sobolev exponent used on p.42. |
| `hθ : 1 < θ` | source | Choice preceding (4.21). |
| `hβ : 0 < β` | ruled | plan.md section 14: Holder needs only positive beta; proof below. |
| `hq1 : 1 < q` | source | Lower bound in (4.22). |
| `hqd : q < d/(d-2)` | source | Upper bound in (4.22). |
| `m : α → ℝ` | ruled | plan.md section 14: general scalar measure-space interpolation. |
| `hm_nonneg : 0 ≤ᵐ[μ] m` | ruled | plan.md section 14: a.e. nonnegativity is enough for integral estimates. |
| `hm_β : Integrable (m^β) μ` | ruled | plan.md section 14: actual lower-moment requirement in place of compact smoothness. |
| `hm_sob : Integrable (m^(s θ β/2)) μ` | ruled | plan.md section 14: actual upper-moment requirement. |
| `s := 2d/(d-2)` in the first result | standing | Source critical-exponent convention. |
| `κ := (d+2q-dq)/(q((θ-1)d+2))` in both results | source | Equation (4.23). |
| `C_S : ℝ` in the second result | ruled | plan.md section 14: explicit bound parameter generalizing the source's Sobolev constant. |
| `G : ℝ` in the second result | ruled | plan.md section 14: abstract nonnegative energy parameter; the proof below only needs its bound. |
| `hCS : 0 < C_S` | source | The Sobolev bound uses a positive constant. |
| `hG : 0 ≤ G` | ruled | plan.md section 14: source squared-gradient energy is nonnegative; abstract substitution keeps that property. |
| `hsob : (integral m^(s θ β/2))^(2/s) ≤ C_S(1+G)` | ruled | plan.md section 14: explicit conditional general-measure version of the Sobolev input to (4.25); independent substitution proof below. |

## Source against note; note against Lean

The first result is the printed intermediate equation (4.24), correctly identified in the note. The second is the advertised conditional substitution of a Sobolev estimate, followed by concavity. The title and Statement name interpolation; the Fidelity explicitly says that the torus Sobolev step is abstracted as `hsob`. These results do not independently establish the torus Sobolev estimate or mass-one consequence of Proposition 4.10, and must not be counted as a proof of that analytic input. With this expressly limited scope, removing smoothness, torus geometry, and mass one is appropriate: those facts enter only the source's proof of the supplied bound. The displayed extra factor `1+G^(1-kappa)` is a weaker but valid explicit form of `(1+G)^(1-kappa)`, as its proof idea explains.

Both declarations at `lean/AnalysisBase/Lp/RegularityInequalities.lean:544` and `:561` were inspected, including the second one omitted by the note's generated single-signature display. Their signatures match the two bullets of the Statement and both targets in `Challenges/AnalysisBase/Lp/RegularityInequalities.lean:59` and `:72`. Neither assumes its own interpolation conclusion. The challenge imports Mathlib only.

## Independent general-measure proof and constant dependence

Set a=q theta kappa and b=2q(1-kappa)/s. The given range implies a,b>0, a+b=1, and a beta+b(s theta beta/2)=q theta beta. Holder applied to (m^beta)^a (m^(s theta beta/2))^b gives integrability and, after taking the 1/q power, the first estimate. The endpoint moment assumptions give measurable representatives; arbitrary behavior on a null set is harmless. This argument establishes the real-dimension, arbitrary-positive-beta, arbitrary-measure generalization under plan.md section 14.

For the second inequality, raise `hsob` to r=1-kappa, with 0<r<1, multiply by the nonnegative lower moment, and use `(1+G)^r <= 1+G^r`. This proves the stated conditional generalization without differential or geometric assumptions. C_S is an input, not an existential witness chosen after m; the output coefficient is exactly C_S^r. A uniform application must separately supply C_S uniformly in m. The note makes no independent assertion that such a uniform bound exists on every measure space.

## Vacuity, junk values, definitions, and endpoints

Take m=1 on a probability space, d=3, theta=2, beta=1, q=2. Both moments are 1; the second result is nonvacuous with C_S=1 and G=0. Also m=0 works on every measure space. Endpoint integrability is assumed and target integrability is concluded, so no zero fallback integral is involved. The denominators d-2, q, s, and q((theta-1)d+2) are positive. Powers use nonnegative bases and positive relevant exponents. No derivative, arbitrary quotient representative, or Classical.choose occurs.

The q=1 endpoint is covered by the separately requested iterated-interpolation note. The source deliberately uses q<s/2; at q=s/2 the interpolation degenerates to the higher-moment identity (kappa=0), rather than supplying an omitted L-infinity estimate. No claim about q=infinity is hidden here. The scalar measure-space language is readable and serves the periodic/cylinder iteration use. None of the four known compact-support, duality, vector-space, or L1-compactness traps applies.

Verdict: PASS

The two advertised interpolation statements are sound and match their Lean and challenge signatures. The source's Sobolev input remains an explicitly disclosed hypothesis, and the generalization has the independent Holder/substitution proof required by section 14.

## Mechanical warnings and verification scope

`python3 tools/mfg.py coherence` completed on 2026-11-24 with no warning for this note or its declarations. It returned two global problems: the built book edition and built status edition are out of date. Its three open-task warnings concern GPSM15/GPSM16 parameter results, and it reports 388 upstream declarations without notes. No nullary `Prop` warning was printed for this statement. These are cached-export checks, not a new compilation or kernel replay. The actual source signatures were inspected; no audit/approval record was created.
