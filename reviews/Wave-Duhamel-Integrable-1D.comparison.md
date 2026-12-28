# Fidelity comparison: Wave-Duhamel-Integrable-1D

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before opening Lean or challenges

Evans2010.pdf §2.4.2, printed pp. 80–81, formula (41), Example (i) and formula (43): all integrations in the one-dimensional formula are over finite intervals. For continuous f on the closed upper half-plane, every x and t>=0 and every s in [0,t] give a continuous, hence integrable spatial section on [x-t+s,x+t-s]; its integral depends continuously on s in [0,t] and is integrable there. This is the integrability implicit in the formula, not a separately printed source theorem. No support or growth assumption is required.

Sources checked locally under `literature/books/foundations/`; bibliography keys were checked in `bibliography/mfgv10_nn.bib`. This section was written before reading the formal declarations. Other reviewers' comparisons were not read.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| f : ℝ → ℝ → ℝ (project certificate; plan.md §7 project lemmas) | ruled |
| hf : ContinuousOn (uncurried f) (univ ×ˢ Ici 0) (same project-lemma ruling) (plan.md §7, project lemmas) | ruled |
| x : ℝ (same project-lemma ruling) (plan.md §7, project lemmas) | ruled |
| t : ℝ (same project-lemma ruling) (plan.md §7, project lemmas) | ruled |
| ht : 0≤t (same project-lemma ruling) (plan.md §7, project lemmas) | ruled |
| conclusion s : ℝ (same project-lemma ruling) (plan.md §7, project lemmas) | ruled |
| s∈Icc 0 t (same project-lemma ruling) (plan.md §7, project lemmas) | ruled |
| y in the inner-integrand lambda | typing |
| s in the outer-integrand lambda | typing |

The ruling is **plan.md §7, “Restricted statements and project lemmas”**. It permits an auxiliary certificate not printed as a source theorem, provided that status is explicitly disclosed and tagged. The table inventories the intended certificate; the missing tag below prevents an overall pass under that ruling. There are no project-defined bundles or definitions in the signature.

## Mathematical comparison and independent proof

The note, production theorem at `lean/PDEBase/Hyperbolic/WaveDuhamel.lean:531`, and challenge have exactly the same quantifiers, endpoints, conjunction and Lebesgue measure. The inner integrability is asserted for every s∈[0,t], and the outer integrability separately for its actual integral-valued integrand on [0,t]. There is no assumption of either conclusion.

For 0<=s<=t the composition y↦f(y,s) is continuous on R, hence integrable on the finite spatial interval. Put P(a,s)=∫₀ᵃ f(y,s)dy. On compact neighborhoods inside the upper half-plane, continuity of f implies continuity of P jointly in (a,s), by uniform continuity and finite-interval integration. The moving-endpoint integral is P(x+t-s,s)−P(x-t+s,s), hence continuous on [0,t] and interval-integrable. This proves the stated certificate from the weaker continuity assumption, without needing C1.

At t=0 all integrals have identical endpoints; their zero values are legitimate empty-interval integrals, not nonintegrability defaults. For t>0, the compact continuity argument eliminates the junk integral trap outright. For f=1, the inner value is 2(t-s) and the outer integral is t²; both are genuinely integrable and nonzero except at endpoints. There is no choice, division, derivative, quotient representative, or existential constant. The target is exactly the advertised integrability certificate and has a direct mathematical reading. Upstream `IntervalIntegrable` integrates over the unoriented finite interval; ht and s∈Icc ensure the intended orientation anyway.

## Source disclosure

Evans's p. 81 displays the formula and its PDE and initial-data assertions. It does not print this separate theorem with merely ContinuousOn f and a conjunction of inner and outer interval-integrability conclusions. The note accurately describes it as an implicit certificate accompanying that formula, but lacks the `project-lemma` tag required by plan.md §7 and does not expressly say that no source prints this result. The formula is a valid motivation, not a printed theorem with this signature.

Verdict: FAIL

The mathematics and Lean/challenge correspondence pass. This is a **project-lemma metadata/disclosure failure** under the explicit §7 rule. The source counterexample is its actual Theorem 4: n>=2, C^{floor(n/2)+1} forcing, and C2/PDE/initial-limit conclusions, rather than this continuous-forcing integrability certificate. There is no mathematical counterexample to the certificate; the proof above establishes it. Tag the note `project-lemma` and explicitly distinguish its independently proved auxiliary assertion from the printed result. No change to the true Lean statement is indicated.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` returned exit 1 solely for an outdated generated book. It printed no statement-specific or zero-argument Prop warning for this batch; the five task-status warnings concern unrelated FGU/GPSM notes. Nothing was regenerated. This was source and declaration inspection, not a new build or kernel replay. No other comparison was read. None of the compact-support-on-restricted-measure, L-infinity-dual, vector-target or weak-compactness-of-L1 traps occurs here.
