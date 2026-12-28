# Fidelity audit: L1-Weak-AE-Strong

Auditor: codex (OpenAI); 2026-11-27. Independent comparison; no other auditor comparison consulted.

## Source premises recorded before reading Lean

Source inspected: `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies the 2011 book (ISBN 978-0-387-70914-7); the key suffix is not the publication year. Chapter 4, pp. 89–90, fixes a sigma-finite measure space, real scalar functions, and identification modulo equality almost everywhere.

Problem 23, p. 466, explicitly fixes a sigma-finite measure space. Part C1, p. 468, quantifies over every sequence fn in L1 and its weak limit f in L1, with weak convergence against every L-infinity test and almost-everywhere convergence to that SAME f. Conclusion: integral |fn-f| tends to zero. The weak assumption is convergence, not mere norm boundedness.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| α : Type* | standing | Arbitrary underlying measure space |
| MeasurableSpace α | standing | Source sigma-algebra |
| μ : Measure α | standing | Source measure |
| [SigmaFinite μ] | source | Explicit at beginning of Problem 23 |
| f : ℕ → α → ℝ | source | Real-valued sequence |
| g : α → ℝ | source | Common limit |
| hf : ∀ n, Integrable (f n) μ | source | Each fn in L1 |
| n : ℕ in hf and convergence sequences | source | Sequence index |
| hg : Integrable g μ | source | Weak limit in L1 |
| hweak | source | Weak convergence to the same g |
| h : α → ℝ in hweak | source | Every L-infinity test representative |
| MemLp h ∞ μ in hweak | source | Measurability and essential boundedness of the test |
| hae : ∀ᵐ x, Tendsto (f n x) atTop (𝓝 (g x)) | source | A.e. convergence to g |
| x : α in a.e. statement and integrals | typing | Point/integration variable |
| Tendsto (∫ abs (f n - g)) atTop (𝓝 0) | source | Strong L1 conclusion |

## Source → note → Lean

Verdict: PASS

Problem 23 C1 is exactly the result stated in the note, and the signature at `lean/AnalysisBase/Lp/DunfordPettis.lean:523` agrees with the challenge. I also visually inspected printed p. 468: the finite-total-measure assumption belongs to part D below C, and is not inherited by C1. Sigma-finiteness is the assumption at the start of Problem 23. Both weak and pointwise limits in Lean are g, with the full universal L-infinity test quantifier. No positivity of fn or g and no extra uniform-integrability hypothesis has slipped in.

For every test h, hf and `MemLp h ∞ μ` make fn*h integrable; hg gives the same for g*h. Each |fn-g| is integrable by the triangle inequality. Thus none of the three integrals is Lean's zero value for a nonintegrable integrand. At infinity `MemLp` means a.e. strong measurability and finite essential supremum, not membership in the dual of L-infinity. For real functions a.e. strong measurability is the appropriate representative-level version of source measurability. A.e. changes of any representative preserve the statement; the countable intersection of exceptional sets handles the whole sequence. No project-defined bundle or hidden proposition is used.

Independent proof check: weak convergence makes {fn} together with g relatively weakly compact. Dunford–Pettis on a sigma-finite space gives uniform absolute continuity of the integrals and uniform tightness outside finite-measure sets. Restrict to one such set, apply Egorov to the a.e. convergence, and split its integral into the uniformly small exceptional set and its complement, where convergence is uniform. The exterior part is uniformly small by tightness for fn and integrability of g. Hence ||fn-g||1 tends to zero. There is no inference from boundedness alone; n times the indicator of (0,1/n) demonstrates why that would fail.

The zero sequence and any constant sequence fn=g in L1 satisfy the premises. No positive measure, nonempty carrier, or nonzero norm is required; zero measure is valid. The conclusion has no existential constant or witness and concerns the entire sequence. There is no compact-support convention, derivative fallback or division. It is the actual p=1 theorem, not a reflexive p>1 replacement.

## Mechanical and scope checks

`python3 tools/mfg.py coherence` completed: no warning names this statement or a nullary Prop in its closure. The only warnings concern three unrelated open paper tasks; the sole failure is the already stale built book edition. No files were regenerated. This is a fidelity audit by source and definition inspection, not a new kernel/build certification. The production and challenge signatures agree; no additional section hypotheses were found. Other comparison files and the seeded-test expectations were not read.

