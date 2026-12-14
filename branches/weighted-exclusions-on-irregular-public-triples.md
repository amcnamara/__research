# Weighted exclusions on irregular public triples

The [regular reader](real-capacity-at-both-branches-of-a-hidden-public-switch.md) of 13ec at `883b9514` can decide both trials after arbitrarily unequal copying of the first host vertex. This extension needs the triples recovered from the signed input. It works even when all open neighborhoods are distinct, both unweighted forms have negative directions and the Laplacian bound is loose on both trials. The resolved inputs yield a first verified pair using the existing public map.

## Input and certificate

Use the [joint trial](../experiments/anchoring_public_capacity_across_many_switched_graphs.py) at `3cf8863a`. After a trial sign and unit closure, `windows` gives disjoint demands of three signed options and edges forbidding simultaneous choices in **different** demands. Only whole isolated demands may be set aside. Every surviving assignment on the resulting graph selects an independent transversal. Other constraints can still rule out a transversal, so all proposed completions are checked against the original rows. Here an unproved trial may return `outside`. Two proved refusals of the same switch suffice for impossibility.

The scalar comparison is [Godsil and Newman, version 1, Theorem 4.3](https://arxiv.org/pdf/math/0508081v1#page=8), also [published in JCTB in 2008](https://doi.org/10.1016/j.jctb.2007.10.007). For a loopless graph on $n$ vertices with largest Laplacian eigenvalue $`\mu`$, an independent set $S$ has size at most $`n(1-d_S/\mu)`$, where $`d_S`$ averages degrees **on the selected set**. Equality requires the centered indicator to attain the top Rayleigh quotient. The diagonal freedom in [Lemma 4.1](https://arxiv.org/pdf/math/0508081v1#page=6) suggests using all local degrees. We prove the weighted instance directly.

Give each exclusion a positive rational weight. Let $W$ be the symmetric weighted adjacency matrix and $D$ its row sums on the diagonal. Check that each demand's three degrees agree. Put $`x=3\chi_S-\mathbf1`$. On any edge $ij$ at most one endpoint is selected, giving

```math
 x_i^2+x_j^2+4x_ix_j=-3(x_i+x_j),\qquad
 x^T(D+2W)x=-3\mathbf1^T D x=0.
```

The last step groups weighted endpoints by demand, each contributing two minus one minus one. Positive definiteness rejects. For equality use a positive diagonal $T$ clearing denominators by congruence and put $Q=T(D+2W)T$. Given a partition into three equally large classes let $B$ have the three centered indicators as columns. Check

```math
 QT^{-1}B=0,\qquad Q+BB^T\succ0.
```

Indeed $`B^TT^{-1}B`$ has rank two and the same kernel as $B$. Subtract an element of $`\mathop{\mathrm{im}}\nolimits(T^{-1}B)`$ from any vector to put it in $`\ker B^T`$ without changing its $Q$ value. The second check gives strict positivity there away from zero. Thus $`T^{-1}x`$ lies in that two-dimensional kernel of $Q$, and $x$ is constant per class. Its size forces exactly one whole class. To propose the partition, compute two independent null columns, scale rows by $T$ and group equal rows. If the kernel is as above, this recovers the classes uniquely up to permutation.

[Lean](../lean/WeightedExclusionTriples.lean) at `f96d68eb` checks the double count with scaled integer weights and the strict and square-factor consequences given incidence regrouping, independence, balance and the relevant numerical inequality or decomposition. All three results passed Lean 4.19 with `--trust=0` using only `propext` and `Quot.sound`. Graph acquisition and matrix certification are separate.

## What identical neighborhoods already buy

The [implementation](../experiments/weighted_capacity_on_unequal_exclusion_copies.py) at `809b3cb8` first tries [regular inspection](../experiments/reading_both_capacity_trials_at_a_hidden_switch.py) at `3d0292de` and a quotient. Equal open neighborhoods define independent classes with complete or empty interactions. Let $`m_i`$ be the class sizes. On $N$ options an independent set of size $N/3$ needs at least $z$ classes, where $z$ is the least number of largest classes totaling at least $N/3$. Given the actual demands one can raise this lower bound to at least

```math
 \left\lceil\sum_{\text{demand }U}\min_{v\in U}1/m_{\mathrm{class}(v)}\right\rceil.
```

Each occupied class contributes at most one. If each demand has constant class size on its three options, the sum is exactly one third of the quotient order. Equality in this bound fills every occupied class. Without that saturation argument we can still try lifting whole candidate classes and validating the completions.

For a $d$-regular quotient on $h$ vertices, an independent set of size $s$ gives centered value $t s(1-s/h)-2ds^2/h$ for $t I+2A$. When $`z\lt h/3`$, take $`t=\lfloor2dz/(h-z)\rfloor`$. Positive definiteness excludes $`s\ge z`$. When $`z\ge h/3`$ use the regular reader.

The base is the Paley graph on 13 vertices with four copies per layer, seven layers and three options per demand. Its 1,092 option graph is 30-regular. Copying one demand with its incident exclusions adds three vertices. Now $z=362$ and $t=29$. The bad quotient passes this strict test, the good quotient gives three candidates. With 183 extra copies the three enlarged classes alone have 552 mutually independent vertices on **both** trials, exceeding the 547 needed by size. A graph-only bound excluding all such sets is impossible. The recovered scopes raise the quota from 3 to 364 and restore both decisions.

## A family with all neighborhoods distinct

Instead duplicate vertex zero **before** building the [seven-layer graph](../experiments/checking_equal_switch_closures_on_two_correspondence_graphs.py). There are $`m_0\ge2`$ independent copies with common host neighbors and $`m_i=1`$ for all other vertices. Each additional copy adds $`4\cdot7\cdot3=84`$ options. Each option has at least 24 neighbors in its own layer and one in every other layer. The latter identify its physical copy and option once the layer is known. Thus all open neighborhoods are distinct. Ordinary degrees vary and the regular test declines.

Collapse each **demand** to a vertex of a simple graph of interactions. Adjacent demands in different layers have exactly five common neighbors, the other layers of that vertical column. An adjacent pair in the same layer has a multiple of four, from complete groups of four copies per common host neighbor there. Remove the former links. Equal open neighborhoods in the remaining graph identify $`4m_i`$ demands at a time. The layers are disjoint, the base host has distinct nonempty neighborhoods and each base neighbor retains at least one copy. Dividing sizes by their greatest common divisor recovers $`m_i`$ without any names or color indices.

Assign weights $`1/(m_i m_j)`$ horizontally and $`1/m_i`$ vertically. Each option over $i$ has degree $`30/m_i`$. Use $T$ with entries $`m_i`$. Then $Q$ has diagonal $`30m_i`$, horizontal entries 2 and vertical entries $`2m_i`$. The program verifies integrality and the local degree condition, so a wrong identification elsewhere cannot certify a false rejection.

To prove the growing claim, align the copied horizontal offsets with the original ones. The bad branch uses offset zero. On the good branch the sign on copy indices $a,b$ is symmetric and its exponent modulo two is

```math
 \mathop{\mathrm{popcount}}\nolimits(\lfloor \mathop{\mathrm{AND}}\nolimits(a,b)/2\rfloor)+a+b,
```

where AND is bitwise. The new names come after all the neighbors, reversing the direction of every original edge from zero. Toggle the low bit of $a$ at each new copy in **all** layers. This reverses the sign once and restores the original constraints, preserving every vertical edge. This alignment is only used in the proof.

Write a vector as the mean over aligned clones at each original option plus deviations whose sum there is zero. The mean form of $D+2W$ is exactly the original regular form. All mixed terms vanish by uniformity across clones. Horizontal edges contribute zero adjacency form on deviations by complete copying. The vertical graph has degree six and stays within each copy. Using $`4uv\ge-2(u^2+v^2)`$, the deviation form is at least

```math
 \sum_{\text{options }v}\frac{30-12}{m_{i(v)}}y_v^2 .
```

Consequently strict positivity on the bad branch survives. On the good branch exactly the two centered class directions survive from the regular certificate. Each original color class pulls back to one choice per demand. This proves the hypotheses of the two matrix checks for every multiplicity here. In the one-switch formula the switch still has maximum frequency. It occurs ten times per site counted across both branches, whereas a site option has at most $`4m_0+26`$ intersite exclusions plus a bounded number of local clauses. Its zero sentinel is already fixed. Trial closure and the anchor check are those of the regular reader.

### Why scalar tests are insufficient here

Take $`m_0=3`$. There are 1,260 options of degrees 30 or 38. Every transversal has mean degree $33.2$. On the good side equality in the scalar Laplacian bound would force the centered color class to be a top eigenvector. Its Laplacian coordinates at selected options are proportional to their degrees, which vary. On the bad side take host values $-2,2,-1$ on the three clones, six neighbors and six other vertices, respectively. Repeat over copies and layers and multiply by a nonzero color vector of sum zero. The vertical Laplacian acts by 9 since every color sees the two other colors three times each. The horizontal part acts by four times the host Laplacian. There are 18 edges each from clones to neighbors and from neighbors to others, so the Rayleigh quotient is

```math
 9+4\frac{18\cdot16+18\cdot9}{3\cdot4+6\cdot4+6}
 >\tfrac32\cdot33.2 .
```

Thus the size bound is strictly above one third in both cases. Even replacing regular degree by the diagonal of ordinary degrees fails. Multiplying host values $-156,91,-42$ in the same order by 6 on layer zero and $-1$ on the other layers gives $`-5{,}503{,}680`$ on $D+2A$ in both orientations.

## Replay and address cost

The [fixture and adapter](../experiments/check_irregular_public_capacity_before_reading_the_switch.py) at `eb202c20` pass just the shuffled signed rows to the algorithm. The adapter forwards the triples already read by `windows`. The first comparison needs no scopes. The controls that use the original hidden index are checked separately after generation. All seven cases passed from an archive of `f96d68eb`.

| Change | Rows | Names | Residual rows per sign | Result |
|---|---:|---:|---:|---|
| One copied demand | 40,257 | 2,927 | 18,667 | Three checked words for each sign and strict refusal on both negative trials |
| 183 copies added | 76,657 | 4,383 | 36,139 | Three checked words, opposite trial strict |
| Three host copies in total | 50,249 | 3,367 | 23,443 | Three checked words for each sign and strict refusal on both negative trials |

The regular algorithm returned `outside` on every comparison. Modular reduction at 1,009 only proposes a partition. Rounded Cholesky proposes an integer matrix $R$ and scale $s$. Only strict diagonal dominance with positive diagonal of the exact residual $s^2 Q-RR^T$ certifies positivity, with the augmented matrix used at equality. The original one-eighth shift was insufficient on a larger form, so the implementation also tries unit shift before rounding. The small-matrix paths bound integer intermediates. The weighted path has exact fallback via leading minors by fraction-free elimination and rational nullspace. Minor bounds give polynomial bit sizes. A failed shortcut in the quotient may decline. Computing neighborhoods, both trial closures and at most three witnesses per accepted partition is polynomial on either sign.

For each verified source word use [the public split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) at `3743784e`. Extend the word to the genuine guarded selector with the public forced input. If $C$ is its order-twenty support, then $`|C|\le649B/2^{20}`$. Put $k/2$ ones on each such chain and zero elsewhere. On $s=Mx$ and $`s+\sigma`$, the costs are at most $`k|C|/2`$ and $`k|C|/2+3000B^2`$, with $k=B^2$. Both are below threshold and both lists accept by that theorem. This final step is a composition with the full-size guarantee. The seven replays check the source words without materializing the full address tables.

On `using-public-capacity-to-remove-false-switches-before-monomial-search` the receiver accepted both the quota and the weighted extension. The successor on closed subspaces has no assumption of a recovered demand structure. The extension cannot yet produce a verified pair for every satisfiable input.
