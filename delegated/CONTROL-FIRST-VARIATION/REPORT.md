# Report: CONTROL-FIRST-VARIATION

Status: done. `lean/PDEBase/Control/FirstVariation.lean` (1011 lines), commit 498b1b1b; no `sorry`,
standard axioms only. First variation, Lipschitz momentum, superdifferential inclusion and speed
bound. `value_time_lipschitz_of_speed` gives the time-Lipschitz estimate without the speed
hypothesis, with constant `max (B+M) ((K+T(A+Ac))·Mv + b + M)`.

Changes from TASK.md: the smoothness hypotheses are bundled as `IsSmooth L c` (`L` of class `C²`
on `E × E`, `c(·,s)` of class `C¹` with continuous gradient). The file is slightly over 1,000
lines. The detailed list of statement changes was not recorded when the file was written and is
to be completed on review.
