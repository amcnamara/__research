# False covers with certified constant and distinct multipliers

**Taking every upper multiplier equal to one makes every formula look feasible at either marker.** Both ordered support certificates pass with the full prescribed parameters. Making all upper multipliers distinct and checking that the all-ones vector has nonzero syndrome at both primes still permits this failure.

The [single-draw reduction](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md) bounds the chance that any formula acquires a false cover. Its estimates use independent draws at the two primes. The examples here are specific legal but bad draws. They preserve the [support theorem](certifying-linear-check-support-at-both-demand-primes.md) and the [ordered multiplier recovery](recovering-the-multipliers-in-the-two-quotient-support-test.md). They rule out using those checks alone to license arbitrary deterministic choices for the converse.

## The two retained layers

Use the full generated family. Its first $d$ blocks encode the old affine entries, followed by $`127d`$ blocks with old ternary symbol zero and $`128d`$ blocks with old quinary symbol zero. One old scalar at each prime is free on its other padding class. The parameters are

```math
 d=14n+8\binom n3\ge66,\qquad D=256d,\qquad
 m=4000\lceil\log_2(D+1)\rceil,\qquad N=Dm .
```

Fix one prime $q$. Its generated local spaces are $`L_q\subset B_q`$ of dimensions $`m/500`$ and $`m/100`$. Use the actual local basis, a lower section completing the basis of $`B_q`$, and its upper section of standard units on a set $S$ of size $`s=99m/100`$. Keep independent local messages from $`L_q`$. The lower evaluation allows every degree below $`D/32`$. The upper evaluation uses the given field and order, retaining exactly

```math
              R=31N/4000-(n+1)=Ks+r,\qquad 0\le r\lt s
```

base-field rows. Thus every upper coefficient at degrees below $K$ is available, followed by the prescribed partial coefficient at degree $K$. We have $`K\ge d`$ and $`K\lt D/100`$. We never add or drop rows. All the multipliers below are nonzero. The direct-sum argument via the zero padding, which does not depend on the values of the multipliers, gives kernel dimension $`N/100`$. The two original interpolation bounds give support strictly greater than $`N/262144`$ for every nonzero check, even after the activation directions are put in normal form.

## Identity multipliers

Decompose the all-ones block of length $m$ in the three sections. The local term can be assigned at every block. The other two terms are arbitrary section symbols realized by **constant polynomials**, since the lower and upper multipliers are one. The upper symbol is nonzero, as every vector of $`B_q`$ has a zero. This puts the global all-ones vector in the new subspace at each prime. The construction uses no old scalar. The choice occurs, for example, at index zero of the mixed-radix sampler when the nonzero symbols are ordered from one.

An explicit spurious cover takes a single live query, all other queries neutral, and either marker $`b\in\{0,1\}`$. At both primes take all old variable values equal to $`x=b-1`$, set the old padding scalars to zero, and add the new all-ones word. The table gives the resulting combined residues modulo fifteen.

| Position | Trial zero | Trial one |
| --- | ---: | ---: |
| Exclusion for $`2\le u\le14`$ | $`-u`$ | $`1-u`$ |
| Live query | 14 | 1 |
| Neutral query | 9 | 10 |
| Active clause, by zero to three negative literals | 13, 1, 4, 7 | 1, 2, 3, 4 |
| Inactive clause, same order | 8, 11, 14, 2 | 11, 12, 13, 14 |
| Either padding class | 1 | 1 |

Indeed a clause with $k$ negative literals has shifted sum $`(3-k)x+k(1-x)+1`$, with another ten added for an inactive clause. All positions are covered. For a false formula use every signed triple. Every assignment then falsifies one clause per unordered choice of three names.

## It suffices to protect the padding at one prime

More generally, suppose one prime's **new** subspace supplies a word nonzero at every padding position. Add it to any old solution of that arm's affine equations taken with padding scalar zero. Its first $d$ blocks may have arbitrary zeros.

At the other prime start from any old affine word. The new subspace projects onto **all** entries of the first $d$ blocks. To see this, decompose the requested changes in the same three local sections. The local part is free. The two lists of desired symbols each have length $d$. Divide the upper list coordinatewise by its nonzero multipliers. Interpolate both lists on their respective evaluation points with degree less than $d$. The retained rows suffice, including when the next coefficient is partial. Now set the resulting entries on all first $d$ blocks to one. There is no constraint on this second word's padding values because the first arm already covers the padding.

This proves spurious feasibility at **every** old offset, including all mixed histories and arbitrary activation vectors. One constant multiplier list is enough, regardless of the other list. At each prime separately the existence of such a padding word is therefore a reason to reject a proposed universal soundness guarantee.

## Distinct multipliers without the all-ones kernel direction

At each prime independently write the all-ones block as $`\mathbf 1=y+J(z)`$, where $`y\in B_q`$ and $J$ inserts an upper symbol on $S$. As above $`z\ne0`$. All positions off $S$ have value one in $y$.

Choose the multiplier $a$ of an upper symbol so that $`y+J(a)`$ has no zero. On each position of $S$ one value is forbidden, leaving exactly $`(q-1)^s`$ choices. All of them are nonzero as symbols because $y$ itself has a zero. Use the same local and lower terms for $y$ everywhere and the constant upper polynomial one. The resulting vector lies in the new subspace and is nonzero at every position. The lists can be chosen with all entries distinct at each prime since $`(q-1)^s\gt D+1`$.

At the same time exclude the global all-ones word from the **entire** kernel. On the padding blocks designated old-zero at this prime, that word would require

```math
                     f(\alpha_i)=z/a_i,\qquad \deg f\le K.
```

Choose the first $`K+1`$ multipliers at these blocks distinctly from the allowed list. The conditions determine a unique polynomial of degree at most $K$, granting even an unrestricted last coefficient. At the next designated block at most one further nonzero multiplier could satisfy the equation for this polynomial. Avoid it and all previous choices, then complete the list without repetitions. There are at least $`127d\gt K+1`$ designated blocks. This is a deterministic polynomial procedure in the asymptotic parameters, even by enumerating the short extension alphabet. The prescription works with different upper sets at the two primes.

In particular, learning the exact generator multipliers or rejecting repeated multipliers and a zero syndrome for the all-ones word would not by itself enforce soundness. This construction still has an individually visible mathematical defect, the nowhere-zero new vector. It does not address rules excluding all such words.

## Full-size arithmetic and finite replay

```sh
python3 -B experiments/spurious_covers_from_certified_upper_multipliers.py
python3 -B experiments/check_spurious_covers_on_the_fixed_false_demand_print.py
lean --trust=0 -DwarningAsError=true lean/SpuriousUpperCovers.lean
```

The [size and residue check](../experiments/spurious_covers_from_certified_upper_multipliers.py) at `dda2426c5` uses all triples on four and five names. On four, the 32 clauses are inconsistent, $`d=88`$, $`D=22528`$, $`m=60000`$ and $`N=1351680000`$. Each kernel has dimension 13,516,800, with 10,475,515 upper rows comprising 176 complete coefficients and 21,115 rows of the next one. Every nonzero check has weight at least 5,157. The program checks every queried position on both trials, including the alternative inactive-clause values.

The [signed replay](../experiments/check_spurious_covers_on_the_fixed_false_demand_print.py) at `01fdc1b2c` retains all 88 old symbols and one representative for each padding class. Use only the original variable and pad directions plus the all-ones direction. These 90-symbol kernels embed by repetition into the actual identity draw, repeating old symbols $m$ times and the pad coordinates $`127dm`$ and $`128dm`$ times. Offsets embed by the same map. The script dualizes the smaller systems, turns on all 32 clauses and asks about the first variable. For **both** marks the assigned word on 6,379,012 bits passed every one of 81,066,590 signed base clauses, with 1,808 actual packets.

For the large word use the verified group residues in the indicated repetition counts. This selects 81,128,220,000 positive sites at marker zero and 81,127,140,000 at marker one, out of 179,773,440,000. Choose the first $`59+w`$ sites in each group at residue $`1\le w\le14`$. Sign them according to the large print and place sixty tokens of each bank on its corresponding side. Recompute links and private fillings using the [large print's actual checks](choosing-a-protected-marker-in-two-affine-demand-kernels.md#actual-clauses-and-the-two-separate-field-trials). Existence follows from the embedded residue word satisfying every large check. The smaller private words are used only for the smaller checks. The dimension and repetition checks are exact, while the billion-position matrices and full expanded assignments are specified mathematically and were not materialized.

A separate scaled test runs the [original inclusion checker](../experiments/linear_support_by_two_recovered_evaluation_spaces.py) with both layers, two old blocks and seven padding blocks. Each block has seven positions, one free local dimension and sections of dimensions two and four. The upper layer retains two coefficients and one row of the next. Each of the four matrices has kernel dimension 25 in length 63, with certified support at least three. With distinct multipliers the all-ones word fails 24 ternary and 29 quinary checks. At either choice of padding prime, the scaled interpolation covers every one of the 225 old pairs of residues, including the 29 with a zero entry. The scaled test exercises the two-layer algebra only. The full rate and support claim uses the original parameters above.

[Lean 4.19](../lean/SpuriousUpperCovers.lean) checks `guards`, `clause`, `splitCover` and `enough` with trust zero and at most `propext`, `Classical.choice` and `Quot.sound`. The split theorem assumes interpolation and a padding witness. The field interpolation, choice of multipliers, application of the support certificate and the large signed lift are mathematical arguments.
