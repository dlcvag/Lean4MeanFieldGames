# Ito-Diffusion-Resolvent

## Premises from the source

Øksendal, *Stochastic Differential Equations*, sixth corrected printing, `literature/books/foundations/Oksendal2003.pdf` (MR2001996). I use the book’s complete probability spaces (pp. 8–9), continuous Brownian version (p. 15) and continuous versions of Itô integrals (p. 33).

Definition 7.1.1, pp. 116–117, with Theorem 5.2.1, p. 70, takes deterministic start (s,x), an m-dimensional Brownian motion B and autonomous globally Lipschitz b and σ on ℝⁿ with values in ℝⁿ and n×m matrices. The continuous adapted solution satisfies dX=b(X)dt+σ(X)dB for t≥s, X_s=x. Growth and finite-horizon second moments follow. The chapter then uses s=0, B starting at zero, law Qˣ and expectation Eˣ for each x.

Definition 8.1.2, p. 143, takes every α>0, g bounded continuous real on ℝⁿ and x∈ℝⁿ. Rαg(x)=Eˣ∫₀^∞exp(−αt)g(X_t)dt. The proof of Lemma 8.1.3 interchanges expectation and time.

## Binders and fields

Identical binders shared by several declarations are listed once. Constructor rows also cover the corresponding structure fields.

| Binder or hypothesis | Classification |
|---|---|
| Ω, sample space | standing |
| mΩ, ambient σ-algebra | standing |
| P, underlying measure | standing |
| E, state carrier | ruled (plan.md section 14) |
| X, family of processes indexed by the start | ruled (plan.md section 14) |
| α, discount | source |
| g, payoff | source |
| x, initial point | source |
| P probability on the stated domain | standing |
| Xʸ starts at y | standing |
| Xʸ jointly measurable for each y on the stated domain | ruled (owner decision ST9, docs/STOCHASTIC_PLAN.md) |
| α positive on the stated domain | source |
| g bounded on the stated domain | source |
| g measurable in place of continuous on the stated domain | ruled (plan.md section 14) |

## Comparison

Verdict: PASS

**Body — pass.** `lean/AnalysisBase/Spec/Stochastic/DiffusionResolvent.lean:22` nests time inside expectation as in (8.1.7). The real time set is (0,∞), omitting one null endpoint. On it `toNNReal` is the identity. Both the minus sign and the initial index x are correct.

**Carrier — pass.** Lean returns a real for each x and takes an unrestricted E because only the scalar composite is integrated. The note supplies the probability and measurability conditions externally as ST9 permits. For each fixed x, joint measurability and the integrable majorant M exp(−αt) give absolute integrability in product measure, Fubini, and the bound M/α on every such space. No measurability in the starting point or Feller property follows in that generality.

**Representatives — pass.** Jointly measurable modifications equal a.s. at each time give the same answer by Fubini. The payoff itself is pointwise data, and equality only Lebesgue-a.e. in state space would not suffice for a trapped process.

**Characterization — pass.** Specializing to the diffusion family and bounded continuous g recovers the source for every positive α. A constant family of paths Xʸ_t=y gives g(x)/α. This is the discounted expectation definition, with the generator inverse theorem separate. The illustrative translation equation in Behaviour needs continuous g for a classical pointwise derivative. For g the indicator of {0} the integral vanishes everywhere and the equation fails at zero. With merely bounded measurable g the equation holds a.e. This caveat affects the illustration only.

**Choice — pass.** The two Bochner integrals never take a failure value under the Statement’s conditions. The note discloses totalization outside that domain. No choice of a version or arbitrary discount at zero enters the definition.

## Mechanical and scope checks

This is a definition audit with no challenge. `mfg.py coherence` gave no warning for this note. The ledger is stale across the checkout. No argument-free proposition warning concerns this statement. The support, L∞ duality and weak L¹ compactness traps of section 7 do not enter. Only real-valued integrands are used, even for an abstract state space.
