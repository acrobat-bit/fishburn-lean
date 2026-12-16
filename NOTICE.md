# Sources and changes

The files in `RareDistances/` come from Dwij Mehta's
[erdos-132](https://github.com/dwijm12/erdos-132/tree/83ad87b6d1ca47cb606b9518ca75f7042833d17f/part-2/lean/RareDistances)
at Git commit `83ad87b6d1ca47cb606b9518ca75f7042833d17f`.
These are the 31 source modules transitively imported for the geometric
and counting lemmas. The original repository describes the role of AI
assistance in its [project overview](https://github.com/dwijm12/erdos-132/blob/83ad87b6d1ca47cb606b9518ca75f7042833d17f/part-2/lean/README.md).
Its Apache License 2.0 is included in [RareDistances/LICENSE](RareDistances/LICENSE).
The challenge file and its placeholder proofs are not imported or included.

[Fishburn/Radial.lean](Fishburn/Radial.lean) adapts the proofs in
`CircleAuxCommon.lean` and `CircleAuxMain.lean` from that project, under
the same license. It generalizes the hypothesis to an upper bound on
the total number of distances and changes the conclusion to concentration
on a circle, allowing the center. The first lemma in [Fishburn/Lower.lean](Fishburn/Lower.lean)
further adapts that common-distance proof to a uniform linear bound.
[Fishburn/Incidence.lean](Fishburn/Incidence.lean) reuses the constant-16
argument of `ENRElem.lean` and the division into convex pieces from
`CircleAuxCommon.lean` under Apache 2.0. Its numerical bound keeps the
two layer sizes together while estimating the fractional power.
Other Fishburn modules call supporting
lemmas from the same library. The argument using whole cross-distance
tables, the finite quotient set argument and the Fishburn statement are
separate contributions of this project.

The original project uses Lean 4.35.0. This project uses Lean 4.36.0,
Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the
dependent revisions listed in the Lake manifest. The mathlib and Lean
distributions are separate dependencies and are not bundled here.
