# What survives every address on unique planted letters

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [mixed-field construction](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md) has a visible weakness. With the layout given, turn every switch off and every associated bit has a known value. Can a consistency score distinguish the real address if **the old source itself is a unique planted constraint system** and each physical letter may have its own planted value?

The following family still gives a negligible signed difference. There are no old switches or released filler bits. Every physical letter occurs in the constraints that isolate the planted word. A test may inspect a growing number of old bits and private measurement prefixes. It may pin them jointly or apply arbitrary equations on them. Some such trials already contradict the old input. For each trial we determine exactly when the combined proof test rejects, on **all** proposals at once.

This uses the [genuine signed pair](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $c=1$, including the case with the outer guard fixed to zero. The same proof works with the private contradiction deleted and the markers fixed to zero. The response is a refutation decision in the specified system. It is not the result of arbitrary computation on the clauses.

## Sizes and scope

Use $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$, $`R=26k(s+2)`$ raw chains and $`W=2R`$. Put
```math
 N=\left\lfloor \frac{n-3}{55W}\right\rfloor,\qquad L=NW .
```
There are $N$ groups in a fixed order, each consisting of $W$ physical letters mod 29. Inside each group use consecutive slots for the 55 bits of each physical letter. The letters in a group are **not** required to agree. All remaining old bits are fixed pads preceding the groups.

Take any vector of $L$ planted letters. We will fix a system on this vector independently of the random measurements. Let $h$ be the expansion range constructed below and take
```math
                d=\lfloor h/32\rfloor,\qquad
                a=\lfloor d/(5000W)\rfloor .
```
Both $d$ and $a$ are at least $n$ divided by a fixed power of $k$ for large $k$. Use the [joint rules](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#rules-on-the-actual-letters) with degree and width $d$. These include repeated sharing of the Boolean meaning of **all** derived quadratic equations across fields, local transfers and dropping real squares. One can include the [dense modular calls](how-far-dense-modular-implications-travel-in-a-signed-address-test.md) within the same simulation bounds. Use the binary field among the fields available.

An additional trial can name a total of at most $a$ old positions, raw prefix or terminal positions, and new Boolean names of its own. An arbitrary family of equations on those names is allowed, in any of the available fields. The $`26k`$ proposed aggregate values and the choice of either consistent endpoint are supplied separately. Arbitrary final polarities, auxiliary names, clause shuffles and permutations are allowed.

Except on a set of measurement coins of probability at most
```math
                            29N\,2^{-R},                             \qquad (1)
```
the exact decision reduces to a small Boolean test given below. In particular **if each aggregate has a raw chain not inspected by the extra trial, the decision is identical at every address**. A weaker sufficient condition will follow from the test. With no extra trial every address survives. For a bounded score with absolute value at most one using the candidate only through such responses, the [matched difference](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) satisfies
```math
                       |\Delta|\le 58N\,2^{-R}.
```
This beats every fixed inverse power of $m$ since $`s=\Theta(\log k)`$. The event is simultaneous in the trials, so one can select them adaptively from the same input and coupled randomness. If a public check of probability at least $p$ is imposed, divide the bound by $p$. Selecting trials directly as a function of a proposed label instead gives just the replacement by the smaller test.

## Isolating the actual old letters

A row on three physical letters from distinct groups has the form
```math
                        x_i+x_j+x_l-c\ \in\ \{0,\ldots,7\}
                                 \pmod {29}.                        \qquad (2)
```
Use one-hot indicators, all pair exclusions and the 29-way disjunction split using 26 private bits, as in the [prime construction](pinning-linear-sized-records-before-the-first-public-pair.md). For each forbidden record use the proper negative indicator triple. The split chain on exactly one asserted letter has a unique extension. From one end the false initial alternatives force continuation and from the other end the false terminal alternatives force no continuation. Fix three pad sites by seven exclusions, and use complete sign padding on short constraints, including pins on any spare positions. Thus each letter uses exactly 55 bits and either neighboring letter changes a nonempty set of positions.

We need a linear hypergraph on the groups, so no two rows may share two groups. For every nonempty set $J$ of at most $h$ rows require
```math
                             5|V(J)|\gt 9|J| .                       \qquad (3)
```

Take $`M=\lceil C L\log L\rceil`$ independent ordered triples of distinct groups and choose one physical letter uniformly and independently inside each. Here $C$ is a sufficiently large absolute constant. For each row take $c$ to be its planted sum minus a fresh uniform digit in $`\{0,\ldots,7\}`$.

Consider any change of $b$ physical letters. If $`b\le L/2`$, hitting just one changed letter has probability at least a constant times $`b/L`$. Given a changed first sample, each remaining draw still has at least $`L/2-2W`$ unchanged candidates. Otherwise some fixed nonzero change occurs on at least $`L/56`$ letters. Drawing that change three times has constant probability for large $N$ and alters the sum since three is invertible mod 29. Every altered sum loses at least one of the eight possible digits. Thus the expected number of violations is at least $`c_0 C b\log L`$ for an absolute $`c_0\gt0`$. By the binomial tail bound and a union bound over at most $`(28L)^b`$ alternatives of size $b$, with high probability **each** nonempty change violates more than $b$ rows.

For $`j\le h`$ put $`v=\lfloor9j/5\rfloor`$. The probability of a violation of (3) at that size is at most
```math
   \binom Mj\binom Nv (v/N)^{3j}
       \le [C_1(M/N)(j/N)^{1/5}]^j .
```
One can take
$`h=\lfloor N/(4 C_1 M/N)^5\rfloor`$
with a sufficiently large absolute $`C_1`$. For each fixed $j$ the summand tends to zero, and the terms are dominated by $`4^{-j}`$.

Finally mark every pair of rows meeting in at least two groups. With high probability, the unions of groups of distinct marked pairs are disjoint. For two pairs involving three rows, conditioning on the common row gives probability $`O(N^{-4})`$ and there are $`O(M^3)`$ choices. For four distinct rows there are $`O(M^4)`$ choices. Both pairs are marked with probability $`O(N^{-4})`$, then by independent symmetry the two sets of at most four groups meet with probability $`O(1/N)`$. Both error terms tend to zero because $`M/N`$ is polynomial in $k$. Delete one row of each marked pair. Every group loses at most one row. A change in $b$ letters therefore loses at most $b$ of its violations. This gives uniqueness, linearity and (3) simultaneously. Fix such a system. This existence proof needs no algorithm for finding the planted word.


## The inspected part

Include in $A$ the group of each named old letter and the group being read at each named raw prefix, including the last group for a terminal. Pads and their prefixes require no group. Choose a minimizing set $F$ for
```math
                    4|V(F)\setminus A|-7|F|,\qquad |F|\le h ,
```
breaking ties in favor of larger sets. Put $`U=A\cup V(F)`$. Comparison with the empty set and (3) give
```math
                         |F|\le 20a,\qquad |U|\le36a .
```
For any nonempty subset $J$ of the remaining rows with $`|J|+|F|\le h`$, adding $J$ must strictly increase the score. Hence
```math
                       4|V(J)\setminus U|\gt 7|J| .                  \qquad (4)
```
In particular $F$ contains exactly the rows inside $U$. Every other row touching $U$ has two groups outside. These pairs are disjoint, since two such rows must hit more than $`14/4`$ outside groups.

Run this Boolean test.

1. Use the old bits of groups in $U$ with their local encodings, all rows inside $U$ and the extra equations. Use the fixed values of pads, the initial raw constants and prefixes among the pads.
2. For each maximal consecutive interval of groups in $U$ keep an entering binary vector of the $R$ raw chain values. If the interval starts with the first group these are the actual pad exits. Otherwise its vector is free. Within that interval compute each observed prefix by adding the actual coefficient-weighted old bits from the entrance. If the last group belongs to $U$, use the last interval to compute the terminal vector as well. If it does not, the terminal vector is free.
3. Impose the proposed aggregate sums on the terminal vector, using the zero markers. Ask whether the resulting small system has a Boolean solution.

Only the vectors for needed positions are required. There is no adjacency requirement between the exit of one held interval and the entrance of the next. In particular, for each aggregate it suffices that one raw chain be unobserved in the held interval ending at the last group. Earlier observations of that chain do not matter. Since $`|U|\lt N`$, this last interval, if present, has a free entrance. The indicated unobserved value can always be adjusted for the desired aggregate. Under this condition step 3 imposes no restriction.

**If the test fails**, a refutation is available. Use actual entrance and terminal positions for the vector variables. Linear combination over the binary field derives all indicated prefix equations from their complete XOR and copy clauses, with no need to list intermediate prefix names in the result. The same holds for the aggregate sums. Initial pads and local encodings are available at degree at most three. Count at most
```math
       55W |U| + (|U|+1)R + a + O(W)
```
positions, including extra names, observed prefixes and the fixed pads. This is below $d$ for large $k$. Transfer the contradiction on this common set by the local rule. Alternatively transfer the forbidden tuples and sum their point indicators. The algebraic degree of a derivation here does not bound the work of the truth-table step.

## The uninspected part

Suppose now that the small test has a solution and fix its values. We use a *formal* assignment to each other group, one letter mod 29. Contract each of the disjoint boundary pairs into a single formal group. At an unpaired group use the base letter $x$ of that group. At paired groups in a row with held letter $u$ and translate $c$, use the two base letters
```math
                            x,\qquad c-u-x .
```
Every physical letter of a group can use the group's base or the base plus one. **This choice may be made separately for each physical letter and for each value of the formal letter.** The boundary row is then legal, since its translated sum is zero, one or two.

On every wholly outside row require the three base letters, minus its translate, to sum into $`\{0,\ldots,4\}`$ modulo 29. Whenever that requirement holds, every choice of the three increments gives an allowed physical record by (2). These formal requirements are order-29 rows after independent affine changes at the occurrences.

They still meet the hypotheses of the [pair projection proof](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#specializing-the-singleton-weights). In fact take $t$ outside rows with $`1\le t\le\lfloor h/4\rfloor`$ on $v$ groups before contracting. For each boundary pair with both groups in this set add its original boundary row to the count, say $r$ rows in all. This adds no outside group. Since $`2r\le3t`$ there is room in (4). The number of groups after contraction is $`v-r`$, so
```math
                        4(v-r)\gt7t+3r .
```
For $t=1$ this excludes any contraction inside the triple. For $t=2$ with $`r\gt0`$ it forces at least five groups in the quotient. With $r=0$ this follows from original linearity. This proves the required expansion and the distinct-pair condition. The available vector calculation has budget $`\lfloor\lfloor h/4\rfloor/8\rfloor=d`$.


## Paying for every measured bit

For each group and each possible base letter $x$ form $W$ columns of length $R$. Column $i$ is the difference between the raw contributions of its physical slot at $`x+1`$ and at $x$. Use all 55 bits of that slot including the chain splitting its disjunction. For a fixed $x$ this difference is a nonempty XOR of independent uniform coefficient vectors. Distinct slots use disjoint coefficients. The chance that these columns do not span is at most $`(2^R-1)2^{-W}`$ by testing nonzero linear functionals. Union over all groups and base letters gives (1). No independence across letters is required.

On this event an outside group can take **any given constant entering vector to any given constant exit vector**. For each possible base first subtract the entering vector and the contribution with all slots at base from the desired exit. Choose a subset of its columns with the resulting sum. Use exactly these increments at this base. Do so for all 29 bases. Consequently every physical bit, including an intermediate raw prefix, is a function of just one formal letter or a constant. In a contracted pair the two occurrences can choose their increments independently. Their joint boundary constraint was checked for all such choices.

Between any two held intervals prescribe constant vectors at successive outside boundaries, meeting the required next entrance. Start at the actual pad exits and end at the required terminal vector. Within held intervals all positions are constants by the fixed Boolean solution. This realizes all specified early tests. All subsequent deterministic gates can now use their ordinary computed values and either consistent endpoint. The later measurements have zero coefficients on old positions and the private prefixes of these measurements. No additional formal letter occurs there.

Every original clause holds on the legal closure of its formal groups. Thus the [vector argument with the joint quadratic rule](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#keeping-a-second-system-of-arbitrary-clauses) applies with no further unknown retained bits. A contradiction would send the constant one to zero. This proves survival, including real positive moments on the resulting equations, and finishes the exact test. An impossible old address has not gained a true word.

[MeasuringPlantedLettersAfterOldPins.lean](../lean/MeasuringPlantedLettersAfterOldPins.lean) at `55f30a947` checks the closure size estimate, disjointness count and contraction inequalities (`held`, `disjointPairs`, `contract`), the two kinds of physical rows (`narrow`, `boundary`) and the simultaneous choice of increments from the stated spanning maps (`reset`). Lean 4.19, trust level zero, standard axioms. The planting, counting, reduction and consequences for the print are mathematical arguments here.

## Limits

The restriction to the indicated responses is essential. The small test includes the actual held rows and can expose substantial information about their letters. Other procedures can use the entire table of offsets in (2), the incidence pattern, the gates themselves and direct verification of candidate words. In particular no average-case hardness of this planting is assumed or proved. This gives no lower bound on arbitrary algorithms on the genuine pair and no class conclusion.
