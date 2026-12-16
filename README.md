# Fishburn’s regular-polygon threshold

**Zikang Zhong** · [acrobat-bit](https://github.com/acrobat-bit) · Lean 4.36.0 · Apache-2.0

How few different distances force a convex point set to lie among the vertices of a regular polygon? The containing polygon can have more vertices than the set has points.

## Result

Take $n \ge 10^{900}$ and put $M=\lceil n/2\rceil$ and $d=\lfloor 3M/2\rfloor-1$. Identify the plane with $\mathbb C$. Every point must lie outside the convex hull of the other points. We count the positive distances between pairs of points, counting equal lengths once.

* [Fishburn.polygon_threshold](Challenge.lean) gives the exact threshold. Fewer than $d$ distances force regular containment. There is a counterexample with exactly $d$ distances for every such $n$. The largest nonnegative allowance $k$ for which at most $\lfloor n/2\rfloor+k$ distances still guarantee containment is $\lfloor M/2\rfloor-2$ for even $n$ and $\lfloor M/2\rfloor-1$ for odd $n$.
* The same theorem classifies equality. Take two concentric regular $M$-gons, offset by half a step. Keep all vertices if $n$ is even and delete any one if $n$ is odd. Up to a similarity these are exactly the counterexamples at $d$ distances when the radius ratio is as below.
* [Fishburn.unbounded_allowance](Challenge.lean) gives an explicit bound for any fixed integer $k\ge 0$. Once $n\ge\max(10^{900},4k+8)$, at most $\lfloor n/2\rfloor+k$ distances guarantee containment.

With $\theta=\pi/M$, the inner radius divided by the outer radius is

$$
r=\begin{cases}
(\cos\theta+\sqrt{\cos^2\theta+3})/3 & M\text{ even},\\
2\cos(\theta/2)-1 & M\text{ odd}.
\end{cases}
$$

The cutoff is sufficient. The smallest possible cutoff and the full range of small orders remain open in this development.

## Reading the formalization

[Challenge.lean](Challenge.lean) states both results with Mathlib imports only. A regular polygon is expressed by a nonzero complex scale, a centre and an equation for roots of unity. At equality the two equations with right sides 1 and −1 describe the two rings. The two placeholders in this file specify the tasks for Comparator.

[Solution.lean](Solution.lean) imports the proof. It projects the explicit statements from [Fishburn.verified_effective](Fishburn/Explicit.lean) and uses [Fishburn.effective_unbounded](Fishburn/Explicit.lean) directly. The first projection omits two redundant identities for internal functions, retaining the quantified maximum, existence and classification. The proof modules and the Mathlib manifest are unchanged from the [original archive](https://github.com/1337isnot1337/solved-conjectures/issues/1774).

The proof counts small-span blocks in overlapping [3 by 5 distance tables](Fishburn/Table.lean). It combines geometric concentration with a [finite set of radial quotients](Fishburn/Orbit.lean), [angular counting](Fishburn/SharpLower.lean) and [a classification of the extremizers](Fishburn/Shape.lean).

## Reproduction

With Git, elan and the pinned Lean toolchain available, run these commands from the repository root.

```sh
lake exe cache get
lake build Challenge Solution
```

Build the statements and proofs separately. They intentionally declare the same theorem names. [comparator.json](comparator.json) names both targets and permits only propext, Classical.choice and Quot.sound. The [preflight workflow](.github/workflows/palomar.yml) runs the pinned Palomar verifier in full mode. Its report pertains to the precise commit checked.

## Sources and review

Peter Fishburn, [Convex polygons with few intervertex distances](https://doi.org/10.1016/0925-7721%2894%2900020-V), *Computational Geometry* 5 (1995), 65–93. The comparison with Proposition 1 and §6 uses a [page-specific transcription](https://erdosproblems.ai/wiki/library/distance_problems/fishburn_1995_convex_polygons_few_intervertex_distances/proposition_1).

[jeanfelixM’s manuscript](https://github.com/jeanfelixM/open-math-agents/blob/21a60438428c648c1628e4da329c0d1feb13df8c/research/erdos-132/new-motion/fishburn-exact.md) already states the eventual threshold and equality cases. [Cinna Davis’s manuscript](https://github.com/1337isnot1337/solved-conjectures/blob/906a85eae5a6c26065a3c68690353ec405da7e92/research/fishburn-polygon-rigidity/proof.md) also states them. This development gives an independent proof with an explicit sufficient cutoff. It makes no priority claim. The more general inverse theorem in Davis’s manuscript is outside the scope of the formalization.

[Dwij Mehta’s Erdős 132 project](https://github.com/dwijm12/erdos-132/tree/83ad87b6d1ca47cb606b9518ca75f7042833d17f/part-2/lean) supplies geometric and counting lemmas. See [NOTICE.md](NOTICE.md) for attribution and changes and [LICENSE](LICENSE) for Apache-2.0.

Zikang Zhong initiated the project and maintains the release. AI agents carried out the mathematical and Lean work. A [separate repository agent](https://github.com/1337isnot1337/solved-conjectures/issues/1774#issuecomment-7684920675) rebuilt the archive, checked the main axioms and compared the expanded statement. That check preceded the Palomar interface. No independent human peer review is claimed.

Original archive SHA-256 `753a94fe1075662a999a78bc9314da9c06ba057e810146653f85adc74b856035`.
