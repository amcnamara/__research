# Finding the shared demand support after the numbered labels are shuffled

**Two lists computed from binary tables suffice.** On the [thirteen free sites](thirteen-shared-demands-survive-every-single-record.md) and the [growing token family](an-adaptive-record-reader-can-keep-missing-the-common-integer.md), one of those lists contains exactly one copy of every demand and no other coordinates. The order and individual signs can be arbitrary. A chosen coordinate can even be a *clause record*. The [two-field and real test](one-bounded-integer-from-the-numbered-cubic-syndrome.md) then decides the protected bit for both signings. At fourteen unguarded sites the same support is found, but both marker values extend.

The permutation here is any common relabeling of the $L$ diagonal coordinates, including both literal labels and all seven records of each clause, used consistently on the three tensor axes. The numbered scalar encoder and repetition layout are still available to the [written-input entrance](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#a-testable-projection-from-the-written-checks). This does not address arbitrary scrambling of the physical check columns, unrestricted rewrites of the source gadgets, or finding an initial protected address from a public formula.

## Actual inputs and two proposals

The [entry](../experiments/shuffled_diagonal_supports_of_shared_demands.py) takes the matrix rows $M$, syndrome $s$, marked coordinate $p$ and budget $N/8$. Grant the checked layouts and short-word implication of [8fa4a090](one-bounded-integer-from-the-numbered-cubic-syndrome.md#what-the-input-determines). Simultaneous permutation of the axes before encoding preserves block sums, conflicts, rank-one diagonals and the marker relation. The rank and distance tests depend only on the scalar code. Short witnesses in the true layout still come from the same satisfying assignments under the relabeling. On any admitted layout every short solution survives the necessary tests. Thus the reader can stop at a layout with a unique surviving bit on the promised reachable inputs.

For each trial $`\beta`$ use the [one-, two- and three-label tests](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#deriving-the-local-tables) on $`a_i=T_{iii}`$ with permanent singleton propagation. Only the support finder uses just the resulting *pair* tables. Take both columns live when each takes both values. Use the mask with bit $2a+b$ for allowed setting $(a,b)$.

1. Join live pairs with mask $9$ by equality and mask $6$ by opposition. Split each connected component into the two lists of positive events obtained by following these signs from its smallest numbered label. Decline to propose if an inconsistency appears.
2. Mark a label if its positive event forces any other live positive event. In an ordered pair the masks marking the first are $9,11$ and those marking the second are $9,13$.
3. The first proposal selects the smallest label from each component with **one label on each side and neither marked**. The second selects the smallest label from each component with **at least sixteen labels on each side**. Omit empty lists.

The additional work takes a scan of at most $`\binom L2`$ masks, a graph traversal and sorting numbered labels. No demand count or variable prefix enters the rule. At most two tuples go to the full field and real tests. The claim concerns polynomial cost in the written length, including the [existing](one-bounded-integer-from-the-numbered-cubic-syndrome.md#cost) potentially very large field elimination and Gram calculation.

## Why extra binary consequences are safe

The success proof needs both forced relations and witnesses against accidental identifications. On the true projected tensor each variable has two opposite labels. Each clause has the seven labels of its satisfying records. The binary block sum on diagonals is one. A tested record set to one zeros every incompatible literal label and so forces each of its three assigned literal labels. Testing a literal set to one zeros every incompatible record. If only one record remains after the fixed bits and this literal, that record and the literal are equal in their pair table. These statements follow by the slice equations and conflicts even if additional equations are present. The seven padding exclusions fix the three padding bits, the marker gives $`b=\beta`$ and one padded clause fixes $`\kappa`$.

For the other direction consider the following consistent *local* laws on the actual labels. For the fixed case use independent fair demand bits. For $k$ tokens per sign and $n=2k+13$ sites, choose uniformly an injection of the $2k$ distinct tokens into the $n$ sites, set each hit site to the token's sign and use independent fair bits on the rest. Use independent fair free-segment bits. Thus each demand is fair. Any two distinct sites admit all four pairs of signs. Evaluate the OR chains, links and exclusions faithfully.

Conditional on these bits, in each torus balance the excess at a spare vertex in the large component after deleting the observed owners. Use independent uniform affine flows at the two primes. A real color has one owner, a shift is read at its source, and a vertex record is read at its vertex. All other labels are functions of the fixed bits, token choices and free segments. The [moving-defect argument](thirteen-shared-demands-survive-every-single-record.md#a-common-local-law-after-conditioning) applies separately even when both totals are wrong. Deleting up to six owners on a torus of side $`h\ge10`$ leaves the union of the untouched row and column cycles in one component of size at least $`2(h^2-6^2)>h^2`$. Moving a defect in that component translates the flows without changing any observed incidence. The larger reading restricts to the smaller law.

Any full reading at one owner satisfying its conservation, or at two distinct owners agreeing also on any shared edge, extends to this law. Indeed deleting up to two vertices leaves the torus connected. Each row or column cycle with at most one deleted vertex remains connected and meets an untouched perpendicular cycle. A surviving vertex lies on such a cycle unless both deletions were in its own cell, in which case that cell has no survivor. Solve in the remaining component by a spanning tree. All extendible readings have equal numbers of completions. At a single owner, after the prescribed shifts the three incident colors are uniform on a signed plane with any two independent and uniform.

Every pattern of up to three labels in this support survives the actual binary trials. Freeze the control bits, injection and free bits first, then complete the observed patterns to incident colors at at most three owners in each torus. The further cubics require at most three additional owners. The conditioned flow denominators are odd, so reduction modulo two gives the [cubic witnesses and linear lifts](thirteen-shared-demands-survive-every-single-record.md#a-common-local-law-after-conditioning). No reduction modulo two of a fair-bit average is needed. A permanently inferred bit is deterministic on the support by induction, so its full slice equations hold in every subsequent such witness. This accounts for all rounds. No global Boolean solution of the wrong trial is being assumed.

Consequently every component used by the rule with both sides present represents an event and its complement on these local laws. Equality along paths follows by induction using consistent **triples** of the start, current and next labels. Positive events of probability one have already been fixed, since only forced bits and records on all-fixed variables can have this property. Hence a semantically empty label cannot supply one side of a component with a live opposite.

## Fixed controls

Fix either setting of a free demand. No other live positive label is forced. The other inputs can still vary, each local edge color is still uniform, and every nonconstant record involving this bit in a shift also specifies a color indicator. There is no other record involving the bit. Thus neither polarity has a second equivalent positive label or a nontrivial positive implication. The two labels form exactly one isolated pair.

Conversely a nonconstant record forces some live constituent literal. Every nonfixed color indicator has a positive implication from the padded pair exclusion with a different indicator. Every proper prefix has one from the next padded OR implication or from the final complement pair. A free-segment bit in either orientation selects a unique padded record. Thus none of those components contributes an unmarked pair. This proves the first rule for both thirteen and fourteen sites.

## Growing controls

For each polarity $`x_i=s`$ and each token of the *opposite* sign, the padded link from that token's leaf at $i$ has exactly one compatible record when $`x_i=s`$. The leaf must be zero. Each such record is therefore equal to that literal. This supplies $`k+1\ge16`$ positive labels on each side of the component. Distinct sites cannot merge since all four sign patterns are possible.

To exclude false components count **positive labels** for the more probable event of a complementary pair. Its probability is at least one half in the local laws. It suffices to bound the number of labels giving the very same event, using equality of the two indicators with probability one. The law of any two needed observations, and its triple consistency, suffice. No independence between overlapping records is presumed.

### Colors

A nontrivial predicate of one real edge has a fixed proportion of colors for each setting of the controls. The same holds on its shifted copy. Events of different edges cannot agree. At a common vertex any two colors are independent. At different owners they can be set arbitrarily by choosing compatible readings on both stars. For adjacent owners, fix the joining color and use the remaining freedom on each star, or choose the joining color itself when it is prescribed. Different tori are independent for fixed controls. Nor can these color events coincide with a predicate only of the controls, tokens and free segments.

At three colors the only high events internal to the alphabet are the three complemented literals, once each. At five colors number bits of the subset mask from zero. For each of the fifteen masks with at least three set bits the number of copies in one alphabet is

```math
                    1+5[m=7]+5[m=28]+3[m=15].
```

Indeed count the two polarities of five indicators and the three proper prefixes of sizes two, three and four. Each pair exclusion gives its two singleton events and their joint absence. At the OR step adding indicator $j$ to $`[0,j)`$ each of the four clauses distinguishes the earlier prefix, the new singleton and the suffix after it. Finally count two padded complement clauses. The [Lean check](../lean/ShuffledDemandLabels.lean) proves the histogram and bound by six for this list.

When the shift bit is fixed, a second alphabet can double that bound. Of the two shift clauses per indicator one compares equal colors and one compares distinct neighboring colors. The additional high masks omit either one color or a pair of consecutive colors, with no repeated mask at either orientation. The five-color maximum is thus at most thirteen, also checked in Lean. At three colors only the matched omission can be high. For a free shift, a record fixes one fair bit and a nonconstant indicator, so its probability is strictly less than one half. This accounts for both fixed and variable shifts, even if the two alphabet lists are treated as aligned whenever this increases the bound.

The remaining color records are the forbidden-triple tests at a vertex. Any positive hit on one indicator has probability at most $1/q$. When all three tested indicators miss, the probability is $1-3/q+3/q^2$ by the affine plane and the forbidden triple. Only the five-color case is high. Two different forbidden triples at that owner give different events. Set one color where they differ to hit the first and avoid the second, then avoid two excluded choices along the remaining five-point line. The all-miss event varies even at any fixed nonexcluded value of one incident color, so it is no one-edge predicate. Nor can two owners share it. Even at neighboring owners the joining edge can avoid both excluded values, and the remaining choices at the stars can vary separately.

### Tokens and controls

A proper event of one token's destination cannot equal a proper event of another. Distinct destinations can be specified for both, and the off-diagonal pairs of positions connect the two alphabets. The same holds for independent pools. For one token, high labels in the OR chain are prefix or suffix events or complements of singleton leaves. A high prefix or suffix occurs among the four rows at most at a single cut. It can also be a literal. At the last position the final prefix and the complemented last leaf agree and occur also in the two last clauses. Thus the bound is five. Interior singleton complements apart from these cuts occur only as literals.

A collision clause between two tokens has just one high record, avoiding that destination with both tokens. It depends on both destinations. The avoided site and the unordered token pair are determined by this event. To separate two tests, place one required token at the forbidden position of just one test, avoiding the other test. There are enough unused choices to finish the injection. A link clause has three masses $1/n$, $1/2-1/n$, and $1/2$. The last is exactly the site polarity already counted. No one- or two-token event can equal a site bit because the site can be left unused and its sign varied. Free-segment polarities have just their own label and one record each. This exhausts the high events. In particular each site class has exactly $k+1$ members per side and every other class fails the two-sided threshold.

The support argument also applies pool by pool with equal positive and negative token counts at least fifteen and distinct private chains, allowing a pool to be exactly filled. Use a uniform injection separately on each pool and arbitrary orders within chains. Even when full, after fixing up to two token destinations away from a site there are unused tokens of both signs to exchange there. Arbitrary site polarity changes and separate charge components with the same local freedoms preserve this argument. The number of field equations after such changes is a separate question.

## Transporting the chosen coordinates

In the full pair tables every selected record copy is directly equal to a literal, as shown by the link test, and a chosen false literal is complementary to the true one. Their affine identities hold in each field and on the diagonals of the real matrix by the table equations. This is an exact identity before any spectral tolerance is charged. Thus one can use the old quadratic token directions on the original literals without paying for an extra copy. The [real proof](two-real-capacities-for-one-numbered-demand.md) bounds the loss at $`n(k+2)/(2(L+1)^2)<1`$ per side.

In the original families the [one-relation proof](one-bounded-integer-from-the-numbered-cubic-syndrome.md#finding-the-expression-without-being-told-it) applies on the chosen representatives at each prime. For an interior admissible weight, swaps among all assignments of that weight force the signed direction. The affine substitutions only permute coordinates and replace $a$ by $1-a$. Normalize the first coefficient to one, compare *all* signs across both primes, and add the number of negative coefficients to the right side in each field when complementing them. The sum $V$ then has the orientation of either the old count $W$ or $n-W$, the same at both primes. Its residues are respectively

```math
         -\beta-\kappa \quad\text{or}\quad n+\beta+\kappa
                          \pmod q,\qquad q=3,5.
```

The common real interval is invariant under this reversal. With $k=0$ or $`15\mid k`$ and $n=2k+13$, no wrong trial has an integer with both residues in $`[k,k+13]`$. The honest count is $`k+13\kappa`$ in the original orientation. At fourteen sites and $k=0$ the wrong count fourteen is attainable.

A proposed list is never evidence of infeasibility on its own. The [full entry](../experiments/shared_integer_from_numbered_cubic_tables.py) skips a tuple with a missing, nonunique or incompatible signed projection. It can exclude a bit by a tuple only after eliminating all integers for that tuple by necessary tests on the actual tables. Every short solution supplies its own common integer, field evaluations and positive semidefinite real witness on **any** tuple. This argument covers incorrect layouts, nuisance components, and superfluous proposals.

## What was executed

The large numerical inputs are **sparse necessary consequences**, not expansions of the regular matrices. The permutation is applied to every label before selection. Packing indices into thirty bits is only a storage convention of the finite generator. The unrestricted reader uses integer indices.

* [Binary comparison](../experiments/check_shuffled_diagonal_supports_of_shared_demands.py), `5d0bfdfd`. Start from variable opposition and individual record-to-assignment implications, promoting to equality when that assignment leaves a unique record given the fixed controls. The generator withholds all roles, all positive-literal indices and the permutation. It shuffles the masks and independently reverses ordered pairs. At seed 276373 the thirteen-, fourteen- and forty-three-site streams have 576,930, 577,506 and 1,980,324 masks. The full proof above allows additional consequences missing from these sparse lists.
* [Joined test](../experiments/check_shared_demand_supports_without_a_literal_chart.py), `53f29de5`. The selector sees only those binary masks. **For the field comparison only**, the fast replay supplies the clause exclusions on the permuted true-label coordinates plus the marker singleton. This is extra information relative to the binary mask stream. It runs the [independent signed Latin reader](one-numbered-demand-support-in-two-independent-eliminations.md) on those exclusions, adds the recovered copy equations to each field and calls `Space.signed` on the chosen IDs. It feeds the two computed, normalized signs directly to [the interval reader](../experiments/numbered_token_components_across_distinct_demand_sites.py), then compares with the token-only orientation of `4eaf9b53`. It opens the original indexing for verification only after these calls. A stride-two interval cannot select even one copy of each site on any of these shuffled streams. The full numbered reader does not receive the extra exclusions and uses the moment equations instead of the fast Latin reader.
* The same joined test exercised the complete matrix entry on eight miniature 1,130,296-row inputs at budget 141,287 and declined three malformed cases. The opposite bits already failed the binary tests. These eight inputs check the entrance only. The five-color multiplicity lemmas at `8917888d` passed Lean 4.19 with mathlib `c44e0c8e`, `--trust=0 -DwarningAsError=true` and axiom reports limited to `propext` and `Quot.sound`. The correspondence with the printed clauses and local laws is a mathematical argument.

All fourteen sparse trials use seed 276373. Here $`\kappa`$ is the fixed sign, $`\beta`$ the marker trial and $V$ the count oriented to the first recovered label. The number in parentheses is how many representatives were clause records.

| Sites | Labels | $`\kappa`$ | $`\beta`$ | Both residues before capacity | After capacity |
|---|---:|---|---|---|---|
| 13 (0) | 239,985 | 0 or 1 | same | 13 or 0 respectively | unchanged |
| 13 (0) | 239,985 | either | opposite | none | none |
| 14 (0) | 240,317 | 0 or 1 | same | 14 or 1 respectively | unchanged |
| 14 (0) | 240,317 | either | opposite | 0 | 0 |
| 43 (41) | 886,405 | 0 | 0 | 13, 28, 43 | 28 |
| 43 (41) | 886,405 | 1 | 1 | 0, 15, 30 | 15 |
| 43 (41) | 886,405 | either | opposite | 14, 29 | none |
| 73 (71) | 2,733,607 | 0 | 0 | 0, 15, 30, 45, 60 | 30 |
| 73 (71) | 2,733,607 | 0 | 1 | 14, 29, 44, 59 | none |

At thirteen the separate wrong counts are 2,730 and 1,430. At fourteen the one joint wrong word in the original controls is all ones. Redirecting ten signed shift clauses of the five-color graph from site 6 to a free-segment bit retains the thirteen-site proposal, but its order-five projection lacks the all-site row. The comparison declines this support as required.

At forty-three the first labels are 1075, 2277 and 2823. The first represents old variable 18 at zero, so $V=43-W$. The fields independently reverse nineteen terms. The honest zero signing gives residues 1 and 3, testing the orientation which the symmetric wrong pair 14 and 29 alone could not detect. Across 2,623 candidates the interval calculation finds 1,290 incident labels and 27,090 conflicts, giving $`[15,28]`$. At seventy-three the first label 568 represents variable 69 at one. There are thirty-six reversals, 4,380 incident labels and 157,680 conflicts, giving $`[30,43]`$. These results concern a prescribed syndrome. They leave general public pair production and both complexity-class objectives open.
