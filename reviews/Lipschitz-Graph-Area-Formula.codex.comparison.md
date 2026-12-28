# Fidelity comparison (codex, 6 December 2026)

## Source reconstruction, written before reading the note body or Lean

Source files checked in `literature/books/foundations/`: `Evans2010.pdf` and `EvansGariepy2015.pdf`. Bibliography keys and editions match. Only citation-bearing lines of the notes were extracted to locate these passages; the statements and Lean were not opened before this reconstruction. No other comparison was read.

Evans–Gariepy §3.3.4.B, p. 124, takes an integer n≥1, an arbitrary globally Lipschitz g:R^n→R, and every open U⊆R^n. Its graph G has H^n(G)=integral_U sqrt(1+|Dg|²). §3.3.3 Theorem 3.9 is on printed p. 122 (not p. 120): for Lipschitz f:R^n→R^m, n≤m, and every Lebesgue-summable scalar g, the weighted area formula counts preimages. Its nonnegative proof uses monotone convergence and extends to nonnegative measurable weights, allowing infinite integrals. For the injective graph map each fiber has one point. Derivatives exist a.e. by Rademacher. §4.3 p. 157 describes local boundary charts by rigid coordinate changes and Lipschitz epigraphs. A ball contained in such a chart permits the same formula restricted to its boundary portion. H^n has the Euclidean normalization of §2.1–2.2. The n=0 graph case, if needed, is independently counting measure on a singleton, not an appeal to the printed n≥1 assumption.

## Source → note → Lean

Verdict: PASS

The weighted formula is the injective graph specialization of EG Theorem 3.9, extended to nonnegative Borel weights by monotone convergence. The note explicitly discloses the rigid motion, height-first convention, full graph domain, and n=0 endpoint. Taking weights supported on a graph portion gives the printed open-U version, so full-space parametrization does not lose the intended local formula. There is one bibliographic correction: Theorem 3.9 is printed on p. 122 (PDF p. 138), not p. 120 as the note says. The numbered theorem and §3.3.4.B citation unambiguously identify the correct results; this page error does not change the mathematical verdict.

The declarations at lines 224 and 256 of `lean/AnalysisBase/Domains/LipschitzArea.lean` exactly match their challenge signatures. The chart theorem uses an arbitrary set Ω but assumes equality with an epigraph inside an open ball. That local equality already identifies the frontier inside the ball; no global openness or boundedness is needed. The note says the same. The indicator on the right restricts graph points, rather than merely restricting their tangential coordinates to an unrelated ball.

## Binder and bundle inventory

| Binder or hypothesis | Classification | Reason / expanded content |
|---|---|---|
| `n : ℕ` | ruled (plan.md section 14, The setting) | Euclidean dimensions; n=0 extension is proved independently below. |
| `e` | source | Arbitrary rigid motion; Hausdorff measure is invariant under it (EG Theorem 2.2(v)). |
| `γ` | source | Globally defined real-valued graph function. |
| `K : ℝ≥0` | source | Finite nonnegative Lipschitz constant. |
| `hγ` | source | γ is K-Lipschitz. |
| `g` in the full-graph theorem | ruled (plan.md section 14, The setting) | Nonnegative extended-real weight, extending the printed summable-weight formula by monotone convergence. |
| `hg` in the full-graph theorem | source | Borel measurability, the explicit measurable-weight version under audit. |
| `Ω : Set (Ambient (n+1))` in the chart theorem | source | Set described locally by the chart; arbitrary behavior outside the ball is irrelevant. |
| `c : LipschitzChart n` | source | Local graph parametrization. |
| `x₀` | source | Center of the chart ball. |
| `h : c.Fits Ω x₀` | source | Local epigraph equality. |
| `g` in the chart theorem | ruled (plan.md section 14, The setting) | Same nonnegative extended-real weight extension. |
| `hg` in the chart theorem | source | Borel measurable weight. |
| Graph parameter `y` in ranges and integrals | source | All of R^n, with weight/indicator selecting the desired portion. |
| Surface integration variable `x` | typing | Dummy variable on R^(n+1). |
| `surfaceHausdorff`: dimension `n` | standing | Normalized H^n, including counting measure in dimension zero. |
| `boundaryMeasure`: dimension `n`, set `Ω` | standing | Restriction of that measure to frontier Ω. |
| `LipschitzChart.motion` | source | Rigid coordinate change; the inverse, affine and isometry laws encode that change. |
| `LipschitzChart.graph` | source | Real graph function on the tangential Euclidean space. |
| `LipschitzChart.lip` | source | A finite nonnegative Lipschitz constant; no bound uniform over all domains is imposed. |
| `LipschitzChart.radius` | source | Radius of the local coordinate neighborhood. |
| `LipschitzChart.lipschitz` | source | The graph satisfies the Lipschitz inequality with that constant. |
| `LipschitzChart.radius_pos` | source | The coordinate neighborhood has strictly positive radius. |
| `Fits`: chart `c`, set `Ω`, center `x₀` | source | Local equality of Ω with the strict epigraph inside the open chart ball, after the motion. |
| `graphRegion`: carrier `E` | typing | In these statements instantiated to Euclidean tangential space. |
| `graphRegion`: function `φ` and point `x` | source | Membership means φ(x.snd) < x.fst; the strict sign makes Ω lie above the graph. |
| `Ambient n`, `ChartSpace n`: dimension parameter | typing | EuclideanSpace with Fin coordinates and WithLp 2 give the Euclidean, not maximum, norm. |

## Independent proof sketch of the extensions

For n≥1 the injective Lipschitz map F(y)=(γ(y),y) has derivative h↦(Dγ(y)h,h) at a.e. y. Its Gram determinant is det(I+∇γ⊗∇γ)=1+|∇γ|², so its n-Jacobian is the displayed positive square root. Apply the printed weighted area formula first to bounded nonnegative weights restricted to bounded measurable pieces of parameter space; then exhaust R^n and increase truncated weights. Monotone convergence gives arbitrary Borel weights with values in [0,∞], including divergent integrals. Applying an affine isometry preserves H^n and the Jacobian. The exceptional nondifferentiability set has Lebesgue measure zero and its graph image has H^n measure zero, since F is Lipschitz. For n=0, R^0 is a singleton with volume one, its gradient is zero, F has singleton image with H^0 mass one, and both integrals equal g(F(0)); this proves the endpoint separately. These are the generalizations licensed by section 14, with concrete Euclidean geometry and an identified use in boundary integration.

For the local formula, every point strictly inside the chart ball has a neighborhood on which Ω is the epigraph under a homeomorphism. Consequently frontier Ω inside this ball equals the graph there. Substitute the Borel weight 1_B g in the full formula. No assertion about the sphere forming the edge of the chart is needed because B is open.

## Junk values, nonvacuity, definitions and strength

`lintegral` is the nonnegative integral; ∞ is an allowed mathematical answer, not the Bochner integral's zero fallback. `ENNReal.ofReal` truncates no values here because sqrt(1+|∇γ|²)≥1 and is finite. At differentiability points Mathlib's gradient is the Riesz vector of the Frechet derivative; at the other points it is zero, precisely as the note discloses. For n=0 it is the unique zero vector. `ChartSpace` uses the 2-norm, not the default product sup norm. The inverse affine map places points, which is correct here (unlike vector transport, where only its linear part must be used).

Take γ=0 and the standard coordinate split: the formula becomes integration on a flat hyperplane. Its compactly supported nonzero weights give finite positive values; weight 1 gives ∞ when n≥1, and mass one when n=0. For a fitting half-space chart, the local formula computes a genuinely nonzero patch. These show satisfiability and nontriviality. All parameters are universal; there is no existential constant or witness, and K is only an input certificate of Lipschitz continuity, not an extra multiplicative factor in the answer.

The target is the actual weighted area equality and its local boundary consequence. Nonnegative integration avoids hidden integrability assumptions. There is no Sobolev-density, scalar-duality, L¹-compactness or Banach-target trap in these scalar ENNReal statements.

## Mechanical check and scope

Ran `python3 'tools/mfg.py' coherence` in this worktree: 1069 notes, 0 problems. It printed five unrelated proved-note/open-task warnings (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters), and an aggregate notice of 426 upstream declarations without notes. It printed no warning for this statement or its closure, in particular no argument-free Prop warning. Inspection of the relevant local definitions found no fixed unproved claim disguised as a hypothesis. This is a fidelity audit of source and statement text, not a new build or kernel replay. No other system's comparison or seeded-test fixture was read.
