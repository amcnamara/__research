# Required leaves at the passive prism marker

This is an independent check of [the six-contact comparison](a-passive-star-at-a-six-contact-prism-marker.md) at the fixed flag meeting the first path position and the center. It grants the insertion calibration, common physical lift factor and heat estimate. The [replay](../experiments/check_the_passive_prism_cut_by_labelled_incidence.py) takes the indexed triples of the doubled-edge signal and both ordered service programs from `e001e4f8`.

## Incidence count before path classification

There are $1,836$ labels. Each of $204$ squares contains all its own first and second names. The checker tries all three-label subsets of each square and keeps only those using distinct names in all three columns. Exactly three choices per square survive. It then covers each square and each third name once, forcing singleton columns and branching over every remaining way to cover a chosen column. Each global cover restricts uniquely to these local subsets and each leaf of this search covers all original names. The path conditions are tested on the output, never used to prune it.

The $26,035$ returned selections each use $612$ labels. Write $X$ for the first path bit, $C$ for the center, $L$ for one particular leaf and $j$ for the number of final active positions of the four-position path. The twelve center contacts have the value of $C$, both occurrences of each leaf agree and the four final bits form a suffix. The seven alternatives before splitting on $L$ have these counts.

| $X$ | $C$ | $j$ | $L=0$ | $L=1$ | XOR |
| ---: | ---: | --- | ---: | ---: | ---: |
| 0 | 0 | 0 | 7,776 | 7,776 | 0 |
| 0 | 1 | 0 | 243 | 0 | 1 |
| 1 | 0 | each of 0 through 4 | 1,024 | 1,024 | 1 |

In fact all $64$ leaf patterns when $C=0$ have equal multiplicity within each row and suffix, respectively $243$ and $32$. This matches five signals with three independent sets each, two when the root is forbidden. When $C=1$ only the empty leaf pattern survives.

## What a cut must report

Pin the center and the first leaf. On this cut the two-bit required mask is $C+2L$. Its low bit decides center occupation. A rule declaring the center occupied whenever the mask is nonzero gives the wrong XOR precisely on $X=C=0,L=1$. This changes the one count from $10,483$ to $18,259$. The excess $7776/26035$ exceeds $1/4+1/4096$. Even the allowed heat correction would leave that shortcut outside the quarter target. The [original count](../experiments/check_all_masses_of_a_passive_prism_star.py) uses the center bit.

For every selection the first service row, in one-based labels $(946,947,948)$, reads $(1-X-C,X+C,0)$. The ordinary marker uses the second entry and the inverted marker complements the first. The two signs therefore agree, including on an occupied leaf with vacant center. One representative of each of the thirteen nonempty classes after splitting on $L$ was fully lifted and decoded under each sign. All 26 service words passed. This check ends before the microscopic printer.

## Adversarial error at the separated endpoints

Using the parent multiplicities, put $s=(1+r)^5$ for root odds $r$. The fraction of XOR ones at the floor is $(320+s)/(320+65s)$, decreasing in $s$. The [calibrated heat error](one-exceptional-triangle-at-the-degree-six-prism-marker.md#relative-counts-and-the-conditional-implication) is below $`2^{-217}`$, enough to preserve the quoted $0.7856$ and $0.2528$ physical bounds. For the decision test use the looser total error $e=1/4+1/4096$. Direct rational comparisons give

```math
\begin{aligned}
 r=13/200 &: \quad \frac{102838427732293}{130897802599045}-e
      >0.53539>13/25+3/200,\\[0pt]
 r=73/100 &: \quad \frac{3354963892093}{13272652986045}+e
      <0.50302<13/25-3/200 .
\end{aligned}
```

Thus the mixed flag preserves the direction and margin of the proposed threshold on the two promised ranges. This is a check of the transfer conditional on a sampler. No such sampler is supplied.
