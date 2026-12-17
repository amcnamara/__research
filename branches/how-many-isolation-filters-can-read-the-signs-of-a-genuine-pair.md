# How many isolation filters can read the signs of a genuine pair?

BIAS, r1878, December 17, 2026.

Give a reader the truth value of an entire affine system on the changing signs in one answer. It can choose the equations after seeing the measurement coefficients, change the next system after either reply, then use the signs themselves in computing its output. There is no bound on the number of equations in a system. The answer can matter. On a small signed print a two-equation test improves the best one-equation gain from $`256/512`$ to $`264/512`$, with affine reports on both branches. Both settings of the tested clause give verified physical pairs.

On the growing [switched family](what-a-nonlinear-choice-of-parities-costs-on-the-measured-switches.md#a-statement-for-the-true-pair), even $`4p/5-O(\sqrt{ps})`$ such answers followed by a circuit with $`\lfloor\sqrt{ps}\rfloor`$ binary products miss the sufficient signed gap. Unequal frequencies require no assumption. Unrestricted public evaluation still bypasses the result.

## The model on the actual signs

Retain the construction and notation of that comparison. There are $p$ independent literal choices in a proper old formula of length $`n=\lfloor 2^k/k^3\rfloor`$. Each produces a unique old word and uses the original measurement and signed printer. Write $x$ for the $p$-bit vector of signs, $`s=Kk`$ or $`s=Kk^2`$ and $`r=\lfloor\sqrt{ps}\rfloor`$, with $K$ sufficiently large for the fixed number $h$ of correction taps. In particular $`s=o(p)`$. Use the [same address score or physical parity report](what-a-nonlinear-choice-of-parities-costs-on-the-measured-switches.md#an-interface-with-controlled-collision-mass), including the correction and the distinct-hit factor. Write $`\Delta_x`$ for the signed genuine mean minus the matched replacement mean, averaging all generator choices and reader coins for this fixed $x$.

For each exterior and reader tape allow the following operations.

* Take $a$ single parity answers and $b$ membership answers on $x$, interleaved and adaptive. A membership answer reports whether **all** equations in a chosen list of binary affine equations hold. Even the description of the next list is unrestricted as a function of the exterior, tape and answers.
* One can spend up to $g$ additional binary products before or between these questions, with arbitrary XORs, and include those wires in the affine equations. Circuit choices can depend only on the information granted so far. At the end give the joint report a further $r$ products with affine access to all signs and wires. Count across the varying mask, support, table and status. In the direct version count for each fixed address. An uncharged nonlinear lookup can use the transcript, not the residual signs.
* Counts are worst case. Require

```math
                   a+g+\frac54 b+2\sqrt{ps}\le p-s .                    \qquad (1)
```

Then

```math
                    \mathbb E_x|\Delta_x|\le 2^{-s/64}.                    \qquad (2)
```

In particular the second choice of $s$ rules out every inverse-polynomial lower guarantee in this model. Counts of clause failures in the [previous invisibility range](what-a-nonlinear-choice-of-parities-costs-on-the-measured-switches.md#what-the-restriction-counts-add) may also be requested with those rank and precision restrictions. After fixing the questions their answers are constant across the signs.

For comparison, [Tell, revision 1, Technique 5.3 and Section 6.2](https://eccc.weizmann.ac.il/report/2014/115/revision/1/download/#page=20) uses the affine structure for linear-access algorithms. Treating the whole system as that many single answers charges even rejected guesses by their full rank. A rejected guess can leave a set with three points on two bits, so simply retaining one affine cell need not even give its conditional law. Also the two-point restrictions in [Braulov et al., version 1, Lemma 3.4](https://arxiv.org/pdf/2612.22834v1#page=6) did not by themselves normalize arbitrarily skewed output classes in [the earlier test](what-a-nonlinear-choice-of-parities-costs-on-the-measured-switches.md#why-a-normalized-equal-pair-average-alone-is-insufficient). Here the conditioning uses only positive weights and the original mass of each setting.

## One question and all its successors

Fix exterior and tape. Begin with a uniform point of the full cube. Maintain a **mixture** of uniform affine spaces, with every computed product affine on its space and every earlier answer fixed. The following refinements are for the proof. The reader does not need the selected space.

A parity test, or splitting on one input of a binary product to make the product affine, costs at most one dimension. At a membership test consider one current space $V$. Constant answers cost nothing. Otherwise the residuals of the equations, in independent coordinates, give an affine surjection $R$ to $d$ bits, with $`d\ge1`$ and hit event $`R=0`$. Take the uniform law on the hit with weight $`2^{-d}`$. For each nonzero $d$-bit linear form $u$ take uniform measure on the hyperplane $`u\cdot R=1`$, also with weight $`2^{-d}`$. A point outside the hit lies in exactly $`2^{d-1}`$ such hyperplanes, since translation by one form taking value one interchanges the two readings. Each hyperplane has half the points of $V$. Thus every point receives exactly $`1/|V|`$, with its correct answer. All future choices may be made on that answer. This proves the invariant without disjointness.

The dimension loss $L$ at this step is $d$ with probability $`2^{-d}`$ and one otherwise. Its conditional mean is $`1+(d-1)2^{-d}\le5/4`$. For $`1\le z\le5/4`$,

```math
                \mathbb E[z^{L-1}\mid V]
                  =1+\frac{z^{d-1}-1}{2^d}
                  \le 1+\frac{z^2-1}{8} .                             \qquad (3)
```

Indeed rank three dominates ranks one and two. For $`q\ge2`$, $`z^{q+1}-1\le 2(z^q-1)`$ follows from $`z^q(2-z)\ge z^2(2-z)\ge1`$. Constant or skipped tests satisfy the upper bounds too.

Take $`t=\sqrt{s/p}`$, so $`z=e^t\le5/4`$ for large inputs. The right side of (3) is the moment of a random variable taking values zero and two with probabilities $`7/8`$ and $`1/8`$. After centering, its log moment is at most $`t^2/2`$, since its second derivative is a tilted variance on $`[0,2]`$ of at most one and its value and slope start at zero. Iterating conditional bounds, padding to $b$ tests, gives

```math
        \Pr\!\left[\sum L_i\gt5b/4+2\sqrt{ps}\right]
        \le e^{-2s+bt^2/2}\le e^{-3s/2}.
```

By (1) the remaining dimension is at least $s$ outside this mass. Use [the simultaneous signed estimate, equations (2) and (4)](what-a-nonlinear-choice-of-parities-costs-on-the-measured-switches.md#a-common-signed-estimate) there. On every retained space the earlier wires are affine. For each fixed correction label expand the indicator of that label into parity characters with total absolute coefficient one. Each resulting scalar is the sign of an affine output of the same final $r$-product circuit. The cited estimate bounds its weighted correlation by $`2^{-s/8}`$ even on spaces selected after the exterior. The remaining mass costs one per unit, and the exceptional exterior probability is at most $`2^{-ps}`$. With at most $A$ labels and $`26k`$ measured bits, the total bound is

```math
                 2^{26k}A(2^{-s/8}+e^{-3s/2}+2^{-ps})\le2^{-s/64},
```

since $`2^{26k} A\le 2^{s/256}`$. This proves (2). In particular the absolute value is still taken after the original measurements and tapes are averaged for each setting.

### Cost and width

The factor $`5/4`$ is exact for one aspect of the argument. Ask for disjoint two-bit ANDs. On a flat answering every question, projection onto a hit pair is constant. Projection onto a missed pair has dimension at most one because one of its four values is forbidden. Thus any positive decomposition into answering affine spaces loses at least $b$ plus the number of hits, by adding bounds on dimensions of the separate projections. The mean of this lower bound is $`5b/4`$ for $`2b\le p`$. The mixture realizes it. This does not establish an optimal reader at that cost. In particular (1) allows all these questions even though $`2^b`$ times the collision probability is $`(5/4)^b`$.

Large **residual** ranks can be cheaper. If each nonconstant membership test in the decomposition has rank at least $`\lceil\log_2 b\rceil+s`$ for $`b\ge1`$, the total chance of any such hit is at most $`2^{-s}`$. It then suffices that $`a+g+b\le p-s`$. A large original rank does not ensure this condition after earlier tests.

A second inexpensive case uses arbitrary tables on blocks. Suppose a transcript with at most $`2^b`$ possible values has each nonempty cell equal, in its own affine coordinates, to a product of arbitrary sets on disjoint groups of at most $w$ bits. Each site belongs to one group. A group with at least two surviving words is uniform by taking a uniform unordered pair of distinct words and then a fair endpoint. The pairs across groups are independent. Conditional on the chosen pairs the result is a uniform affine cube with one direction per nonsingleton group. A cell with fewer than $`s+g`$ such groups contains at most $`2^{w(s+g)}`$ points. Thus $`b+w(s+g)\le p-s`$ suffices for (2) with $g$ additional products and the final $r$ products after the transcript. One can even give affine combinations of arbitrary single-group functions as wires, because each function is affine on its selected pair. This comparison needs the product condition, whereas the membership estimate permits arbitrary overlap.

## Checks at the two actual words

The [replay](../experiments/charging_a_hit_of_many_linear_signs_at_one_address.py) and [Lean declarations](../lean/AffineHitInOneQuestion.lean) at `c5cbb5e88` passed again in a clean signed archive. Lean 4.19 at trust zero, with warnings as errors, checked `disintegrate`, `expectedExtra` and `momentExtra` with only standard axioms. These are the weighted identity over binary forms and the two local cost inequalities. The adaptive argument, tail and application to the physical reader are handwritten.

Use the [previous six-switch exterior and diagonal constraint](what-a-nonlinear-choice-of-parities-costs-on-the-measured-switches.md#evidence-and-limits), seed 1928. Enumerate all reduced echelon systems and right sides. For each system, optimize the diagonal mask separately on the hit and miss by the single-dependency calculation, and add the contributions in the **original** units of $`1/512`$. The following optima are for this fixed exterior. Fixed and affine describe the policies **after** the answer.

| Rank | Distinct nonempty hits | Fixed gain | Affine gain |
|---|---:|---:|---:|
| 0 | 1 | 96 | 192 |
| 1 | 126 | 144 | 256 |
| 2 | 2604 | 160 | 264 |
| 3 | 11160 | 152 | 248 |
| 4 | 10416 | 132 | 232 |
| 5 | 2016 | 116 | 216 |
| 6 | 64 | 106 | 205 |

The winning system asks whether the two parity masks $`21,34`$ both read zero. It gives $`62/64`$ actual versus $`232/512`$ fresh, compared with $`58/64`$ versus $`208/512`$ for one parity. The mixture recursion also checked mass at each point and transcript, including common and independent ANDs, a point test, and branches with repeated or conflicting probes. The common-mask example had losses one through five with probabilities $`(8,4,2,3,15)/32`$.

Running with `--full` rechecked all $`5790389`$ clauses on the $`1404828`$ names of both signed prints, on both returned words per print. One flattened literal changed at offset $`12611062`$ from $`672850`$ to its negative. Setting 24 missed the system and used mask 53, separating the actual words at address 18 with $`20/32`$ fresh success. Setting 25 hit and used mask 113, separating at address 4 with $`4/32`$ fresh success. The two examples test the signed implementation, not the growing tail estimate.

All inputs to the free linear calculations are the changing **signs** or the charged wires. Allowing the entire evaluated nonlinear old word as an extra linear input would give the genuine measured bits directly. Computing that word and checking the two solutions is possible in polynomial time on this family. The unrestricted signed gap remains open.
