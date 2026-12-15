# One total width for mixed signed witnesses

December 15, 2026. Family 947. There is a single public law with **one width and one row list per field** such that the probability of a singleton and the probability of forcing are both of order $`1/n`$ for **every satisfiable proper ternary input** on $n$ names. The signed reader on products of binary and ternary affine constraints still works on every history. There is no count input to either algorithm. A general predictor remains open.

The [two separate widths](successive-choices-on-bits-and-trits-in-one-signed-history.md) gave worst-case order $`1/n^2`$. In fact any externally chosen union of $r$ rectangles there has some product with force probability $`O(r/n^2)`$. The present construction uses linearly many rectangles with shared rows. The improvement does not follow from independence of evaluations at two whole words, which can fail as soon as the words have a common projection.

A comparison from graph algorithms is [Addanki, McGregor and Musco, Theorem 2](https://arxiv.org/pdf/2207.02817#page=3) on nonadaptive edge sampling. View satisfying pairs as edges of a bipartite graph. That result uses answers to bipartite independent set queries to return an approximately uniform edge. Here **no rectangle queries are answered** when choosing the public filter. The event of isolating some edge is sufficient. It need not make a specified edge typical. Searches included nonadaptive edge sampling, induced edges, witness finding by rectangles and pairwise independent modular hashing. Grant [Chakraborty and colleagues, version two, Theorem 1](https://arxiv.org/pdf/1511.07663v2#page=4) for its own domain and the separate field calculation in the preceding note.

## A sum of two prefix lengths

Use [the same signed grouping](successive-choices-on-bits-and-trits-in-one-signed-history.md#public-encoding) of the original proper clauses with $`n\ge3`$. Thus each satisfying word gives one pair $`(x,y)`$ of a bit vector padded to length $n$ and a trit vector padded to length $`k=\lfloor n/3\rfloor`$. The map is injective. The argument applies to **any nonempty subset** of the product of the two alphabets.

Take

```math
 J=k+1,\qquad Q=2^{\lceil\log_2(2n+5)\rceil},
 \qquad c_j=\lfloor\log_2(3^j)\rfloor\quad(0\le j\le J).
```

The public history starts with one uniform integer $`0\le R\lt Q`$, then $`Q-1`$ independent binary affine rows on $x$, then $J$ independent ternary affine rows on $y$. Each row lists the constant first. Each ternary coefficient uses the least positive even number $w$ of fair bits with $`2^w\ge4J(k+1)`$. The all-ones symbol anywhere kills the entire history, otherwise reduce modulo three. The probability of valid digits is at least $`3/4`$ and, conditional on validity, all coefficients in both lists are independent uniform. Append the usual uniform binary mask $h$ and fair polarity $z$ independently.

Write $`H_2(x)`$ and $`H_3(y)`$ for lengths of the initial runs of zero evaluations, including the possibility of zero or the full length. Require

```math
 H_2(x)+c_{H_3(y)}\ge R.
 \qquad (1)
```

Equivalently take the union over $`0\le j\le J`$ of the rectangles testing the first $`\max(0,R-c_j)`$ binary rows and the first $j$ ternary rows. This is one constraint on the old word. Overlaps do not give additional choices of a proof register. The next public bit must be $`z+h\cdot E(u)`$ on the [original Boolean word](one-witness-from-the-average-over-forced-histories.md#one-activated-input) $u$. The width, both lists and the mask are independent even when the formula's projections have sharply unequal fibre sizes.

We prove, unconditionally over the public prefix, that

```math
 \frac1{1536Q}\le \Pr[\text{singleton}]\le
 P=\Pr[\text{forced}]\le\frac{36}{Q}.
 \qquad (2)
```

## The last surviving trit level

Condition on valid digits. Expose the ternary list, leaving the binary list and width fresh. Let $M$ be the total number of satisfying pairs. For each nonempty fibre at $x$, let $d$ be its original size, $`N_j(x)`$ its number passing the first $j$ trit rows and $`j_x`$ the largest index with a survivor. This exists because $`N_0(x)=d\gt0`$. Put weight $`3^{j_x}`$ on the fibre. Write $G$ for the sum of weights of fibres with a unique survivor at that last level, $B$ for the sum on ties there, and $`W=G+B`$.

### Useful mass

Define $`t_x=\lceil\log_3(2d)\rceil\le J`$ and $`a=3^{t_x}`$. Thus $`2d\le a\lt6d`$. At that one index, pairwise independence for distinct trit words gives

```math
 a\Pr[N_{t_x}(x)=1]\ge d-d^2/a\ge d/2.
```

If this event occurs, monotonicity implies the **last** survivor is unique as well. Let $S$ sum $a$ on these events, with the appropriate value of $a$ in each fibre. Then

```math
 0\le S\le\min(G,6M),\qquad \mathbb E S\ge M/2.
 \qquad (3)
```

There is no conditioning on the last level when applying pairwise independence.

### Cost of a tie

For $`d=1`$ there is no tie. For $`d\ge2`$ let $`b=3^\ell`$ be the largest power of three at most $`3d/4`$. Then $`d/4\lt b\le3d/4`$. If the last level is tied and at least $j$, level $j$ already has at least two words. Thus

```math
 \begin{aligned}
 \mathbb E\left[3^{j_x}\mathbf1_{N_{j_x}(x)\ge2}\right]
 &\le b+\sum_{j=\ell+1}^J(3^j-3^{j-1})\Pr[N_j(x)\ge2]\\[0pt]
 &\le b+\sum_{j=\ell+1}^\infty (3^j-3^{j-1})\frac{d^2}{2\cdot3^{2j}}
 = b+\frac{d^2}{6b}\le d .
 \end{aligned}
```

The second line uses the second factorial moment at a **fixed** level. For the last inequality, $`(b-d/4)(3d/4-b)\ge0`$ gives $`b(d-b)\ge3d^2/16\ge d^2/6`$. Sum to obtain $`\mathbb E B\le M`$.

### Passing from weights to a ratio

Pointwise,

```math
 54M\frac G{G+B}\ge 5S-B .
 \qquad (4)
```

For $`S+B\gt0`$ one may decrease $G$ to $S$ in the fraction. Then use

```math
 (5S-B)(S+B)=9S^2-(2S-B)^2\le54MS.
```

The remaining case has zero right side. By (3) and the tie bound, $`\mathbb E[G/W]\ge1/36`$. This step allows arbitrary dependence across fibres, including many identical fibres.

## One binary exposure

For the analysis only, choose

```math
 R_*=\lceil\log_2(2W)\rceil .
```

There is even an extra binary row after $`R_*`$, since $`W\le 2^n3^J`$ and $`R_*\le1+n+2J\le Q-2`$. Every $`c_{j_x}\lt R_*`$. A binary value $x$ has any surviving pair at this width precisely when

```math
 H_2(x)\ge i_x=R_*-c_{j_x}.
```

The probability $`p_x=2^{-i_x}`$ satisfies

```math
 \frac{3^{j_x}}{8W}\le p_x\le\frac{3^{j_x}}{2W},
 \qquad \sum_x p_x\le1/2 .
```

For a fibre counted in $G$, ask for **exactly** $`H_2(x)=i_x`$. This has probability $`p_x/2`$. Since $`c_j`$ increases strictly, no word lost at an earlier trit level can now return at this $x$. The extra binary condition prevents such returns. Every other binary value individually sees a fresh row list even given this event, by pairwise independence of the full lists of evaluations. A union bound leaves probability at least one half of no other binary value surviving. These singleton events are disjoint across $x$. Summing gives at least $`G/(32W)`$.

The implemented width is independent uniform. It hits the analyzed width with probability $`1/Q`$ for each trit list. Multiplying by the valid-digit lower bound and averaging (4) gives the first inequality in (2). No width decision in the implementation depends on $W$, a solution, or an answered existence query.

## Upper bound for every source

Use the reciprocal count $`g(s)=1/s`$ for $`s\gt0`$ and $`g(0)=0`$. This bounds the force probability of a bucket of size $s$ because the binary tag is injective. Write $`c_*=\max_x c_{j_x}`$ for the exposed trit list.

For $`R\le c_*`$ let $j$ be the first index with $`c_j\ge R`$. Every surviving trit projection at this index already has a surviving pair regardless of binary data. There is at least one such trit. The reciprocal count on these distinct trit projections therefore upper bounds the force probability. Summing over these widths costs at most twice the sum over all trit indices, since $`1\le c_{j+1}-c_j\le2`$. On taking expectation this is at most $22$ by [the one-field reciprocal estimate](successive-choices-on-bits-and-trits-in-one-signed-history.md#where-each-order-occurs) on the projection of the original set. This sum can include indices with no surviving trit because their reciprocal charge is zero.

For $`R\gt c_*`$ all binary tests have positive width. The number $Z$ of distinct successful binary values is a sum of pairwise independent indicators with

```math
 \lambda_R=\mathbb E[Z\mid\text{trit rows}]
   =2^{-R}\sum_x2^{c_{j_x}},
 \qquad \mathrm{Var}(Z\mid\text{trit rows})\le\lambda_R.
```

The whole bucket is nonempty exactly when $`Z\gt0`$, and then contains at least $Z$ words. Below mean one charge $`\lambda_R`$. At or above one charge $`6/\lambda_R`$ by splitting at half the mean. As the width increases the mean halves, so the sum costs at most $14$. Divide the combined bound by $Q$. Invalid draws only decrease success. This proves (2).

## Signed cost, answer and recovery

Generate the same old-name locations, signed group choices, binary products, ternary digit gates and binary odd-power tag as for the [two-width printer](successive-choices-on-bits-and-trits-in-one-signed-history.md). Use prefix conjunctions for the two lists. The public body tests a disjunction of $`Q(J+1)`$ deterministic conjunctions, one for each $`(i,j)`$, requiring both prefixes and $`R\le\min(Q-1,i+c_j)`$. All constants are computable by integer arithmetic. Compile the truth table of each gate and pad short clauses as in that printer. Every passing word gives a unique gate computation for the appropriate marked answer. The number of gates and the old positions depend only on $n$. Hash data and row tests cost $`O(n^2\log n)`$ names. Include polynomial cost for the tag, all clause slots, both pins and the [fixed matrices](one-uniform-pair-for-all-clause-activations.md#the-public-positions). The width selects among the same gates at a fixed activation.

Recover the old clauses from the trial offsets and check the complete numbered layout against both signed records. Reject invalid digits as dead. On the recognized [local product tables](successive-choices-on-bits-and-trits-in-one-signed-history.md#the-actual-reader-and-the-arbitrary-input-consequence), loop over the $`J+1`$ splits, solving the two augmented equation systems by elimination. An inconsistent split can be discarded. As soon as a split works, reconstruct a pair, check the original word and return its masked tag with the supplied polarity. If every split fails the bucket is empty. This is polynomial on all widths including zero. It is allowed to decline outside the recognized class.

For general satisfiable inputs, suppose a uniform **callable** predictor has signed correlation at least $`\delta`$ on average conditioned on force, at polynomial forced-mean cost $`B_0`$. Charge the public construction separately. Use [aggregate extraction](one-witness-from-the-average-over-forced-histories.md#recovering-from-aggregate-correlation) on the unchanged binary mask. At cap $`\lceil4B_0/\delta\rceil`$, fair timeout loses at most $`\delta/4`$ conditionally. Excluding large binary tag hulls costs at most $`2^{-t}`$ unconditionally, with $`t=\max(3,\lceil\log_2(n+1)\rceil^2-1)`$. For inverse-polynomial $`\delta`$ and sufficiently large $n$, this leaves at least $`P\delta/2`$ in the mean signed score zeroed off the usable forced events. The cap also prices flexible, dead and invalid calls. Classical extraction uses fresh chosen masks at the **same** sampled rows and width. For a bounded uniform coherent implementation with inverse, Cauchy–Schwarz on the hull means gives verified yield at least

```math
 P\delta^2/4\ \ge\ \delta^2/(6144Q)
```

per forward and inverse pair, just as for two widths. These are unconditional yields per draw. No solution is supplied for verification. Because all decoded candidates are checked, unsatisfiable inputs cannot give a false acceptance. The hypothesized universal predictor would give $`\mathrm{NP}=\mathrm{RP}`$ classically or $`\mathrm{NP}\subseteq\mathrm{BQP}`$ coherently, the latter implying $`P=\mathrm{NP}`$ under the additional external premise $`P=\mathrm{BQP}`$. The product reader provides neither universal premise.

## Direct checks

```sh
python3 experiments/charging_the_last_survivor_in_a_union_of_rectangles.py
```

[Implementation](../experiments/a_linear_union_of_signed_product_hashes.py) and [controls](../experiments/charging_the_last_survivor_in_a_union_of_rectangles.py) use the actual common row lists.

* On one bit and one trit, enumerate every nonempty relation, all $81$ trit lists, all $16$ widths and the exact joint distribution of both binary heights including the final atom. Conditional on valid digits, $350942$ nonzero product terms enter the histograms. Minimum singleton probability is $`380193457/14495514624`$. Minimum force probability is $`433062415363/5566277615616`$. At these sizes the tag evaluations are independent on all six words. The minima occur on different relations.
* Expected $`G/W`$ equals $`20/27,47/54,1`$ respectively on the full product, fibres of sizes one and three, and two disjoint matched pairs. The code also compares a preliminary calculation with a distinct item per surviving binary value and level, labelled `aug` in the program. Its independent-item estimate is not used for the physical hash. The shared-row calculation labelled `last` is checked directly against the true singleton probability at $`R_*`$.
* On a signed triple and one free bit, the public body has $1244$ names and $129$ history pins. The last sign pattern has $4469$ active clauses among $2560659552$ slots. All eight group translations, sixteen widths and two polarities give $160$ dead, $48$ returned zero and $48$ returned one. The program independently checks $1056$ marked completions, including violating candidates. An unused invalid digit killed the width-zero test. One removed active offset failed validation.
* The proper implication giving unequal fibres yields $`4,2,2,1,0,0,0`$ survivors at widths zero through six on the test lists. Both offsets are checked on every original candidate. Three signed groups with one trit plane and three binary bits with one parity equation give $21727$ names, $850$ history pins and $83601$ active clauses. The same widths on that input give $`36,24,14,6,2,1,0`$ words. These checks use the sparse print with the exact inactive defaults, without materializing the amplified matrices.

[MixedHashWeights](../lean/MixedHashWeights.lean) verifies the selected-level moment step, tail arithmetic, ratio inequality and final probability constants in Lean 4.19 with trust zero and standard axioms. The row distributions, conditional argument, signed implementation and transfer use the mathematical proofs above.
