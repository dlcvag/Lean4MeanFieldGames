# Fidelity audit: Coercivity-Filter-Eventually-Iff

## Premises and quantifiers

All nine requested notes have empty sources lists and the project-lemma tag. No printed theorem is attributed to this result; plan.md section 7 permits an independent proof sketch. 

For every normed additive space X, every subset D (possibly empty or bounded), and every pointwise predicate P, eventual truth outside bounded sets restricted to D is equivalent to existence of a real radius R such that every v in D with norm(v)>=R satisfies P. There is no nonemptiness, convexity or unboundedness assumption. No printed source is claimed; this is the elementary filter-basis identity.

Audit order disclosure: the initial note read also displayed its generated Lean signature. These premises were written before opening the implementation or challenge, but not before seeing that embedded signature. No other auditor comparison was read.

## Binder and hypothesis inventory

For these source-free auxiliary statements, `ruled` identifies the project-lemma rule, not an invented printed source. Nested quantifiers are included.

| Binder or hypothesis | Classification |
|---|---|
| X : Type* | typing |
| NormedAddCommGroup X | ruled (plan.md section 14, functional-analysis setting) |
| D : Set X | ruled (plan.md section 7, project lemmas) |
| P : X → Prop | ruled (plan.md section 7, project lemmas) |
| Left-hand v : X under the restricted cobounded filter | ruled (plan.md section 7, project lemmas) |
| R : ℝ, existential on the right | ruled (plan.md section 7, project lemmas) |
| Right-hand v : X, universal after R | ruled (plan.md section 7, project lemmas) |
| v ∈ D | ruled (plan.md section 7, project lemmas) |
| R ≤ norm(v) | ruled (plan.md section 7, project lemmas) |

## Comparison and independent check

There is no printed source to verify for this elementary filter identity. The normed-group setting, slightly more general than a normed vector space in the note, is justified by plan.md section 14: the proof uses only the norm metric. Every bounded set is contained in a ball. Hence the cobounded filter has the basis of exteriors {v : R≤norm(v)}; using strict exteriors instead gives the same filter by increasing R. Intersecting each basis member with D proves both implications, with no completeness or scalar structure. This proves the statement independently and explains its use in converting coercivity limits to numerical bounds.

The note matches lean/AnalysisBase/Monotone/CoerciveBound.lean:38 and Challenges/AnalysisBase/Monotone/CoerciveBound.lean:23. R may depend on D and P but not the subsequent v. There are no project structures or hidden bundle fields. P is a predicate with an argument, not an assumed fixed theorem.

Vacuity is correctly handled: for empty or bounded D, the left filter is bottom and the right side holds by taking a ball containing D, even for P=False. For unbounded D and P=False both sides are false; for P=True both hold. No division, integral, derivative or quotient representative occurs. All definitions are standard filter/set constructions. This is a readable equivalence, not a weaker one-way target. The listed Lp and compact-support traps are inapplicable.

## Mechanical checks

The current export was confirmed before running the read-only `mfg.py coherence` check. No statement-specific warning was emitted. No nullary project Prop warning was emitted for this statement. The run also reported unrelated book mismatches, a stale ledger, and a global upstream-note coverage count; these do not establish or refute this theorem. No build, audit recording, or record repair was performed. Implementation and challenge signatures were compared as text.

Verdict: PASS
