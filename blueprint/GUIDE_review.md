# Guide for independent referees
You did not write what you review. Find problems before the statements are frozen. For every declaration check: (1) truth as written in Lean (junk values: Bochner integral of a non-integrable function is 0, `eLpNorm` of a non-measurable
function is `∞`, `tsum` of a non-summable family is 0, `x/0`, `∞ * 0`, `essSup`, `n = 0`, empty sets, `M < 0`, `p = ∞`); try to build counterexamples; (2) faithfulness to the printed paper (`literature/2019JFA.pdf` is authoritative, `literature/*.tex` for searching);
(3) minimal hypotheses, no hypothesis that makes the statement empty; (4) completeness and correctness of the proof in `blueprint/` for a literal implementer (find the wrong step, if there is one); (5) the interfaces between modules agree and are enough.
Do not change Lean files. Write `reviews/rvN_*.md`: verdict per module; numbered findings (declaration, blocker/major/minor, reason, exact proposed fix). No Lean build is needed for reading; if you check something with Lean use only `scripts/lbuild --file scratch/x.lean`.
Final message: verdicts, blockers and majors, one line each.
