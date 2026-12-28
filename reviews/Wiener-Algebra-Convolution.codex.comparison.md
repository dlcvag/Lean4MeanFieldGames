# Fidelity comparison: Wiener-Algebra-Convolution

## Premises recorded before opening Lean or challenge

The source metadata is `sources: []`. The note identifies a project lemma or project definition adapted from an unspecified private formalization, not a printed result. No bibliography key or passage in `literature/` is cited; this checkout has no `literature/` directory. Accordingly no independent printed-source premises can be reconstructed. The following is an independent mathematical contract reconstructed from the project statement, before inspecting its Lean, under the project-lemma provision of `plan.md` section 7. It does not purport to verify the unavailable private original.

For arbitrary complex sequences a,b on the integers and every integer k, convolution sums a(j)b(k-j). The unit is the sequence supported at zero with value one. For every natural n, powers start at that unit and recur by left convolution with c. The exponential at each k sums powers divided by n factorial. All infinite sums are explicitly totalized to zero when nonsummable; these are definitions on sequences, not assertions of convergence or an algebra structure on all sequences.

## Binder and hypothesis inventory

There is no printed-source attribution for these rows. `ruled` means the expressly declared project contract allowed by section 7, justified by the independent verification below; it does not claim an external source states these assumptions. There are no project-defined structures, bundles, hidden fields, or typeclass assumptions. Repeated binders are listed separately for each declaration.

| Binder or hypothesis | Classification |
| --- | --- |
| `convFourier`: `a : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `convFourier`: `b : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `convFourier`: `k : ℤ` (output mode) | ruled (plan.md section 7, project-lemma provision) |
| `convFourier`: `j : ℤ` (summation mode) | ruled (plan.md section 7, project-lemma provision) |
| `delta0`: `k : ℤ` (argument of the returned function) | ruled (plan.md section 7, project-lemma provision) |
| `convPow`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `convPow`: `n : ℕ` (recursion argument) | ruled (plan.md section 7, project-lemma provision) |
| `convPow`: `k : ℤ` (argument of the returned sequence) | ruled (plan.md section 7, project-lemma provision) |
| `expWiener`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `expWiener`: `k : ℤ` (output mode) | ruled (plan.md section 7, project-lemma provision) |
| `expWiener`: `n : ℕ` (summation index) | ruled (plan.md section 7, project-lemma provision) |

## Comparison and independent verification

Verdict: PASS

The bodies at `lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean:33`, `:43`, `:45`, and `:49` agree with all four formulas in the note. No challenge is attached or needed for these definitions. The source comparison is to the declared project contract, not the unavailable private formalization.

| Definition | Body | Carrier/type | Representatives | Characterization | Arbitrary choice |
| --- | --- | --- | --- | --- | --- |
| `convFourier` | PASS: sum of `a j * b (k-j)` with no reversed sign or normalization | PASS: two complex sequences give a complex sequence | PASS: actual functions, so extensional equality suffices | PASS: the discrete Cauchy product where summable, with the explicitly stated totalization elsewhere | PASS: unique sum or declared zero |
| `delta0` | PASS: one exactly at integer zero, zero elsewhere | PASS: integer-indexed complex sequence | PASS: no quotient | PASS: exactly the Kronecker convolution unit | PASS: a decidable conditional, no choice |
| `convPow` | PASS: zeroth power is `delta0`, successor is left convolution by `c` | PASS: natural number powers of complex sequences | PASS: recursion respects equality of its input | PASS: exactly the recursive powers claimed, including power zero | PASS: deterministic recursion with the declared convolution totalization |
| `expWiener` | PASS: sum of inverse complex factorial times the convolution power | PASS: complex sequence, natural summation index | PASS: no representative selection | PASS: coefficientwise convolution exponential wherever summable; otherwise the stated totalization | PASS: unique convergent sum or declared zero, not an undisclosed selected solution |

The operation is well defined on every input as a totalized sequence operation. This does not assert associativity on all nonsummable sequences. A Wiener algebra uses the summability domain proved closed in the companion results. `n!` is a strictly positive integer even at `n=0`, so its cast into ℂ is nonzero; the inverse never exploits division by zero.

Independent checks: convolution with `delta0` on either side has just one possibly nonzero term and equals the original sequence, without convergence hypotheses. `convPow c 0=delta0`, `convPow c 1=c`; for `c=0`, all positive powers vanish, and `expWiener 0=delta0`. For `c=z delta0`, induction gives `c^{*n}=z^n delta0`, and the exponential is `exp(z) delta0`. For constant sequences `a=b=1`, each convolution family diverges and the returned coefficient is zero, exactly as disclosed.

The sums are Mathlib's unconditional sums (over finite subsets), not a symmetric principal value or a conditionally ordered Fourier sum. On the intended Wiener domains absolute convergence removes that distinction. The note's explicit Lean infinite-sum convention supplies the intended extension outside those domains; no classical convolution claim about divergent sums is being approved. Classical choice inside `tsum` cannot change a convergent value in Hausdorff ℂ. No quotient, integral, or derivative fallback is involved; the four listed unrelated known traps do not arise. These are concrete, readable operations, not predicates concealing conclusions.

## Mechanical checks and audit scope

`mfg.py coherence` reported no argument-free `Prop` or disguised-theorem warnings. It exited with a stale `docs/ledger.csv` error; its other general notice was that 380 upstream declarations lack notes. These are record/coverage issues, not additional mathematical premises. The declaration bodies inspected here introduce no hidden fixed proposition. No records were regenerated.

This is a fidelity audit of the current source text and challenge signatures, not a new compilation or kernel replay. No other system's comparison or seeded-test fixture was consulted. No audit, approval, review, or committing command was run. The requested comparison form was checked with `mfg.py audit-form`.
