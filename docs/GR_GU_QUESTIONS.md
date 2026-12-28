# Questions for the owner before landing Gomes–Ricciardi and Gomes–Üçer

Written 24 November 2026, for Stage 0 of [GR_GU_LANDING_PLAN.md](GR_GU_LANDING_PLAN.md). Sources are
the branch's own records on `feat/gr-paper`: `docs/proposals/GR-SUMMARY.md` (sections 4, 5, 7),
`docs/drafts/GomesRicciardi2026/DESIGN.md` (section 5) and `docs/proposals/GU-SUMMARY.md`
(sections 4–8). Line numbers refer to `GomesRicciardi2026/final_version.tex` and
`GomesUcer2026/main.tex`.

Already decided, and not asked again: D1 and D2 (Simon in `lem81` and the maximum `max(u,v)`:
"redo the paper's way", 16 November, done); the terminal condition stays `u(T) = u_T` (17 November,
now proved); the nine smooth-domain questions (18 November).

Each question gives a recommendation. Answering "as recommended" to a whole group is fine.

**Decision, 24 November 2026: the owner accepted all 33 recommendations.** In particular, question
27 means: redo `acPart_of_fourBounds` the paper's way in Stage 1 if that is short, otherwise keep it
and note it; question 22 means the proposed split of misprints and findings is accepted, with no
finding held back for the coauthors.

## A. Gomes–Ricciardi: what the challenge states

These fix what "proved" means, so they come first. Changing any of them later means a logged change
to the challenge and to `Spec/`.

1. **Carrier and norm (R-Q2).** Space is `Fin N → ℝ` with boxes `Set.pi`, the sup norm, and a bridge to
   `EuclideanSpace` where the Euclidean norm matters. *Recommended: accept.*
2. **BV with witnesses (R-Q3).** `IsAnisoBV` carries its measures and traces as witnesses, with a
   proved equivalence to the library's `HasBoxBV`. *Recommended: accept.*
3. **Closure of the data (R-Q4) and the vacuum value of `f` (R-Q5).** `f` is right-continuous at
   `m = 0` (field `f_vacuum`), and `HypothesisPositive` supplies `m₀ ∈ L^∞`. *Recommended: accept.*
4. **The pairing `⟨m(T), u_T⟩` and the slices `m(t)` (R-Q6, departure D6).** Defined by the paper's
   formula `defmt` (974–996) rather than through normal traces. It is weaker (continuous only in the
   Lipschitz norm) and also stronger (it proves the identification with `∫ m(t,x)φ(x)dx` for a.e. `t`,
   which the paper states without proof). *Recommended: accept.*
5. **Solution space (R-Q12, finding F13).** `thm:mainalt` prints `L¹(0,T;W^{1,1}) × L¹` (2413), but
   the proofs and `thm:main` use Definition `defmfg`, `BV × L^q` with `m ≥ 0`. The challenge uses
   `defmfg` for both halves. *Recommended: accept, and record F13 as a misprint.*
6. **Test class in the transport identity (R-Q17).** `W^{1,∞}` tests as printed; the branch also
   proves that `C¹` tests suffice. *Recommended: accept.*
7. **Hypotheses of the two theorems (finding F8).** Existence uses `HypothesisPositive`
   (`m₀ ≥ 1/C`, `j ≤ C`) where the duality section is printed with `hp` only; the tacit
   `m₀ ∈ L¹` and `j` bounded are covered by it. `HypothesisUniqueness` is in the existence signature,
   as in the paper, but unused. *Recommended: accept the challenge's hypotheses as the paper's
   theorem, and record F8 as a finding.*
8. **`perspective` and `erealIntegral` (R-Q16).** Two new library definitions (the perspective
   function, and the integral of an extended-real function). *Recommended: approve.*

## B. Gomes–Ricciardi: departures from the printed proofs

Under the rule to follow the paper's proof, each needs your acceptance or a "redo it the paper's way".

9. **The terminal trace (finding F0, 2028–2036).** The printed passage to the limit assumes the time
   derivatives don't concentrate at `t = T`. The branch proves `u(T) = u_T` differently: a minimizer
   attaining `u_T`, built with the barrier `u_T − K(T − t)` and the maximum of two subsolutions, as in
   Cardaliaguet's periodic paper (Proposition 3.4). Only "some minimizer" attains it, which is all
   the theorem needs. *Recommended: accept, and record F0 as a finding.*
10. **Interfaces of the reflection (D3, 2384).** The paper extends `H` by reflection and says nothing
    about the hyperplanes between copies. The branch extends `H(·,p)` continuously to the closed box
    (`Hext`), using the uniform continuity of item 6.5; no new hypothesis. *Recommended: accept.*
11. **Hölder estimates up to the boundary (D4, findings F5).** `lem:holder` is printed as an interior
    estimate and used up to the boundary at 1765, 1886–1890 and 1965–1968. The branch applies it to
    the even reflection across the faces, which the records attribute to the authors, and chooses a
    good time by averaging. *Recommended: confirm this is the authors' intended argument.*
12. **Relaxation theorem's recovery (D7, F6).** Fatou has no integrable lower bound (about
    1750–1757). The branch uses a Nemytskii estimate instead, which gives convergence, not only
    `limsup`. *Recommended: accept, record F6.*
13. **Terminal patch (D8, 1631–1636).** The printed source `α̃ + C₁·1_{(T−ε,T]}` is a step function,
    not `C^∞` as the lemma says. Repaired with a smooth cut-off; same inequality and constant.
    *Recommended: accept, record as a misprint.*
14. **Duality (D9, F7, F9).** (i) The paper shows no finite-action pair, which Fenchel–Rockafellar
    needs; the branch builds one. (ii) `C¹` against `W^{1,∞}` tests, by extension and mollification.
    (iii) "The perspective is strictly convex" (1281–1285) is false; the proof closes through `F` and
    `L`. *Recommended: accept, record F7 and F9.*
15. **Packaging of `reverse` and `uniq_var3` (D10, F12).** `uniq_var3` claims `α = β` globally (2276);
    the argument gives it on `{m > 0}`, and that is what the branch states and the theorem needs.
    *Recommended: accept, record F12.*
16. **`teo:ex_mfg` (D11).** Takes only the `liminf` of the initial terms, clips the source on the
    datum, and proves the time Green formula the paper uses silently. *Recommended: accept.*
17. **Strict convexity of `F*` (R-Q9, F1).** Printed as strictly convex (633, 637), but `F* = 0` on a
    half-line (653–655), so both can't hold. The branch proves the half-line statements.
    *Recommended: accept, record F1.*
18. **Finite-action form of `cor:dual` (R-Q8, F14), exponents in `lem81` (R-Q11, F4).** Stated for
    finite-action pairs; the exponent `rN/(N−r)` is handled for `r ≥ N` too. Neither affects the main
    theorems. *Recommended: accept.*
19. **Library routes that differ from the plan, not the paper (D12).** Density by Brezis's dilation,
    direct weak derivatives of the fold, time traces by Lebesgue differentiation, Rellich and Simon
    for `C¹` functions only. *Recommended: accept.*

## C. Gomes–Ricciardi: scope and records

20. **Scope (R-Q1, R-Q15).** Land the rectangle theorem `thm:mainalt` now, with one challenge of two
    theorems; the smooth-domain `thm:main` and a separate challenge for `duality` later.
    *Recommended: accept.*
21. **The paper's example (R-Q10, F3, F16).** The example at 770–774 has two errors (growth `m^q`, not
    `m^{q−1}`; `H` not differentiable at `0` for `1 < r ≤ 2`), and nothing proves that `Hypothesis`
    can be satisfied. The project treats vacuous statements as bugs. *Recommended: write a corrected
    instance of `Hypothesis` in Stage 4 (a non-vacuity check), not the printed example.*
22. **Findings and misprints.** Proposed split: misprints (no change of meaning) F3, F11, F13 and D8;
    findings (the printed argument has a gap or a false claim) F0, F1, F4, F5, F6, F7, F8, F9, F12,
    F14; F2, F10 and F15 are remarks for the notes only. *Recommended: accept the split.* Say if any
    should go to your coauthor before they enter the record.

## D. Gomes–Üçer: departures and repairs

The four theorems pass `check_challenge` against the challenge on `main`. What remains is your
acceptance of how they are proved.

23. **Cylinder model.** Everything is proved on `ℝ × 𝕋ᵈ` with the Euclidean norm and translated to the
    challenge's cube `[0,1)^d` with the sup norm by a bridge of 20 files. *Recommended: accept.*
24. **Departures 2–11 of `GU-SUMMARY.md` §5.** Monotonicity of the regularizer pointwise (1517–1519),
    coercivity with two exponents (1534–1546), one Young inequality for three terms, domination in
    the initial traces, indicator tests in the variational inequality, `λ(t) = 1/2 + arctan(t)/π`
    instead of `(t+1)/(T+1)`, an enlarged constant, uniqueness up to a.e. equality, the half-open
    cell. *Recommended: accept as a group.*
25. **Repairs of gaps (§6).** The quantifier order in Assumptions 4, 5 and 6, and an a priori bound for
    subsolutions that the paper lacks (`upper_bound_of_subsolution`). *Recommended: accept, and
    record the Assumption 4 and 6 quantifier issues as findings.*
26. **Tacit hypotheses (§7).** `1 ≤ C`, `m ≥ 0`, bounds on `u_T` and `Du_T`, and `Alternative D`, which
    is already the challenge's `hlow`. *Recommended: accept.*
27. **A shortcut.** `acPart_of_fourBounds` gets `u_t^s ≥ 0` without the paper's derivation from the
    variational inequality. *Recommended: redo it the paper's way in Stage 1 if it is short;
    otherwise accept and note it.* Say which.

## E. Both papers: library and form

28. **New definitions.** About 150 library and 140 package definitions for Gomes–Ricciardi, and the
    list in `GU-SUMMARY.md` §3 for Gomes–Üçer. *Recommended: no separate approval now; each gets a
    vault note in Stage 2 and goes through the usual audits.*
29. **Global instances.** 13 library and 12 package instances (Gomes–Ricciardi), 5 (Gomes–Üçer), mostly
    `IsFiniteMeasure` for named measures. *Recommended: accept, but make the package ones `local`
    where they are used in one file.*
30. **Duplicates.** `holderKappa` and `holderVarpi` are defined in both the library and the package,
    and `boxBV_ae_nonpos_of_smooth_tests_measure` copies another lemma. *Recommended: keep the library
    copy only and have the package import it.*
31. **One raised heartbeat limit** (`mDu_shift_of_step2`, 4,000,000). *Recommended: split the proof in
    Stage 1 rather than land it.*
32. **Codex's `SectionalBridge.lean`** (1,125 lines, over the limit) and `Sectional.lean`. *Recommended:
    keep, split into two files.*
33. **Order of landing.** Library first, then Gomes–Üçer, then Gomes–Ricciardi, as in the plan, each
    with its own `land`. *Recommended: accept.*
