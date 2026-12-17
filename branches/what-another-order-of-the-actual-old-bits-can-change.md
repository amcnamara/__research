# What another order of the actual old bits can change

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [planted address comparison](what-survives-every-address-on-unique-planted-letters.md) keeps the bits of each letter together while generating raw prefix names. Changing the order of additions before printing creates different variables. In particular, a reader can add the very same row again in a second order and use all the intervening names.

**Even several completely different orders of the individual bits can leave the same old-clause verdict at every compatible address.** This includes full uniform permutations and reusing the same row on a common old input. We give a joint construction. It retains polynomially growing degree and local width for dynamic calculations in many fields, and arbitrary joint semantic consequences of quadratic lines on the old bits. It does not grant unrestricted semantic access to quadratics involving the newly scattered prefixes.

## The experiment

Fix a positive integer $t$. For each size fix in advance any distribution on lists of $t$ orders of the old bits. Draw the list independently of the old constraint rows and of the fresh binary measurements. The following conclusion holds for **some fixed sequence of proper unique old inputs** against this distribution. In fact we permit a fixed menu of polynomially many such lists in each draw, followed by adaptive selection from that menu using all the data.

Use the [original sizes](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$, $`R=26k(s+2)`$. Take a matrix $P$ of independent fair bits on the $n$ old positions with $p$ rows, $`R\le p\le k^C`$ for a fixed $C$. Each raw chain in the list can use **any** linear combination of these rows plus a constant. For the original generator take $p=R$ and use the individual rows with the specified independent offsets. Other examples include disjoint independent panels and the same rows reused in each order. The generality of the linear combinations describes an obstruction on coupled trials. It does not change the generator law in the original comparison.

Keep the old bits common in all copies. All copies use zero guard and markers, or omit the guarded contradiction and use zero markers. A raw chain uses one of the orders, retaining all its prefix gates. In each copy supply the proposed aggregate values and a legitimate endpoint of the later array. Call the proposals compatible if there is **one** binary vector $b$ of length $p$ that gives them all when the linear combinations, offsets and sums act on $b$. The real proposals are compatible with $`b=P x`$ for the true old bit word $x$. In the fresh simultaneous comparison one uses a uniform $b$ independent of the same print. In particular, when the same measurement is reused it is replaced consistently. Demanding two different results from identical rows can be refuted by subtraction alone.

We use the following test.

* Apply dynamic Boolean polynomial calculus in arbitrary fields with a common degree cap $d$, including dropping real squares and arbitrary semantic transfers on at most $d$ common names. Include the [bounded modular implications](how-far-dense-modular-implications-travel-in-a-signed-address-test.md) within these costs. Keep the binary field available.
* Also grant the joint Boolean meaning of all derived quadratics on **old names** across all fields. One may import any consequence in budget on the whole print that follows from those premises on the Boolean cube. A fixed old signing or permutation need not be known by a reader.
* Include an arbitrary extra trial on at most $a$ old names and fresh test names altogether. It may, for example, query a conjunction of old literal pins. The extra trial here is not a pin on a partially accumulated raw row.

There are $`d,a\ge n^{1/(110t)}/\mathrm{poly}(k)`$ for which, except with probability $`2^{-\Omega(k^2)}`$, the following holds for every such trial and every list offered. The test refutes precisely if the proposals are incompatible or a small test of the old trial alone fails. The latter test uses just the old clauses specified below. Thus without further trials every compatible proposal survives. For scores in $`[-1,1]`$ using the proposals only through these answers, the [absolute matched signed difference](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) is at most $`2^{-\Omega(k^2)}`$. The result does not cover choosing an arbitrary new order from the clauses outside the menu.

## Keeping the old incidence sparse in two descriptions

Take $`L=\lfloor(n-3)/55\rfloor`$ physical letters mod 29 with 55 bits each and the remaining positions fixed as pads. Use the exact one-hot and splitting scheme of [the planted input](what-survives-every-address-on-unique-planted-letters.md#isolating-the-actual-old-letters). Every one of the 55 bit functions is nonconstant. Choose arbitrary planted values. Take $`M=\lceil C_0 L\log L\rceil`$ independent triples of distinct physical letters with independent translates accepting their planted sums in the interval $`0,\ldots,7`$. Here $`C_0`$ is the sufficiently large absolute constant of the planting argument. The same violation estimate proves uniqueness with high probability. Apply the expansion bound there to the physical hypergraph itself, with $L$ vertices. With high probability
```math
                    5|V(J)|\gt9|J|
          \quad(1\le |J|\le h_0),\qquad
                    h_0=\left\lfloor L/(C_2 M/L)^5\right\rfloor ,
```
for a sufficiently large absolute $`C_2`$. This step does not need linearity. We do not delete constraints.

Fix one list temporarily. Split each order into
$`J_0=\lfloor n^{1/(110t)}\rfloor`$
successive intervals of size at most $`l=\lceil n/J_0\rceil`$. Label a physical letter by the interval of each of its 55 positions in each of the $t$ orders. There are at most $`J_0^{55t}\le\sqrt n`$ labels. Within equal labels form groups of
```math
                    W=29(55p+k^2)
```
physical letters, using a fixed rule on indices. Keep leftovers as singletons that will be held fixed. There are at most $`W\sqrt n`$ leftovers. The total number $N$ of groups is between $`L/W`$ and $`2L/W`$ for large $k$. At a fixed position type in a full group, all letters fall in the **same interval** of each order.

For any fixed grouping a uniform physical sample hits each group with probability at most $`W/L\le 2/N`$. Thus the union estimate for $j$ rows on at most $`\lfloor9j/5\rfloor`$ groups is at most
$`[C_3(M/N)(j/N)^{1/5}]^j`$
for an absolute $`C_3`$, absorbing the constant due to the group size bound. With
$`h=\lfloor N/(4 C_3 M/N)^5\rfloor`$,
the chance of any such event for $`k^2\le j\le h`$ is at most $`2^{-\Omega(k^2)}`$. We will allow the small exceptions in choosing a closure.

Mark every group on a row touching fewer than three groups. Also take a maximal collection of disjoint **pairs of row indices** such that the two rows meet in at least two groups. Mark all groups of those rows. Except with probability $`2^{-\Omega(k^2)}`$ only polynomially many in $k$ groups are marked. Indeed a row repeats a group with probability $`O(1/N)`$. Two independent rows share two groups with probability $`O(1/N^2)`$, even conditional on the first. For $b$ exceptional rows or $b$ disjoint offending pairs, respectively, the union bounds are
```math
                  \frac{(C_4 M/N)^b}{b!},\qquad
                  \frac{(C_4 M^2/N^2)^b}{b!}.
```
Take $b$ a sufficiently large fixed power of $k$, since $M/N$ is polynomial in $k$. Every wholly unmarked row now has distinct groups and no two such rows share two groups.

The estimates for a list are uniform **before** the physical triples are sampled. Average over the offered menu and take a union bound. Condition on the high-probability event of physical uniqueness and physical expansion. Some fixed realization with both properties still has grouped failure probability $`2^{-\Omega(k^2)}`$ over the menu. This order of the quantifiers is important. The groups are for the proof, and the choice of the old instance does not see the realized list.


## Two closures with different jobs

Use $`h_*`$ the minimum of the displayed bound for $h$ over its allowed integer sizes $N$. Take
```math
          d=\left\lfloor h_* /(64l)\right\rfloor,\qquad
          a=\lfloor d/5000\rfloor .
```
The asserted growth follows since $`W,M/L`$ are polynomial in $k$ and $`l=O(n^{1-1/(110t)})`$. The next two closures are applied at different scales.

First, close the at most $a$ inspected **physical letters** by minimizing
$`4|V(F)\setminus A|-7|F|`$
over at most $`h_0`$ rows, breaking ties by larger size. Here $A$ contains the inspected letters and $V$ counts physical letters. Use $`U_0=A\cup V(F)`$. As in the [count for inspected sites](what-survives-every-address-on-unique-planted-letters.md#the-inspected-part), $`|U_0|\le36a`$, $`|F|\le20a`$ and every nonempty additional set $S$ with room obeys
```math
                        4|V(S)\setminus U_0|\gt 7|S| .                \qquad (1)
```
The small test is literal satisfiability of the additional equations, the encodings in $`U_0`$ and the physical rows wholly in $`U_0`$, with the fixed pad bits. Failure allows a local refutation on at most $`55\cdot36a+a+O(1)\le d`$ positions. Incompatibility is independently refutable by summing the binary measurement equations. A left null vector of the combined coefficient map distinguishes inconsistent constants, eliminating the old bits as well.

If the small test passes, fix a witnessing assignment there. For the second closure start with the **groups** meeting $`U_0`$, all leftovers and all marked groups. Call their union of group indices $A'$. Minimize the same expression over at most $h$ rows, now counting groups. Call the resulting rows $F'$ and held groups $`U=A'\cup V(F')`$. For $`|F'|\ge k^2`$ the expansion bound gives $`|F'|\le20|A'|`$. Otherwise use the trivial bound $k^2$. Thus
```math
       |F'|,\ |U|=O(a+W\sqrt n+\mathrm{poly}(k))=o(h_*).
```
Maximality again gives (1) for additional rows with room, counted in groups outside $U$. This works even for fewer than $`k^2`$ additional rows. In particular $F'$ consists of precisely the rows wholly inside $U$.

**No truth table on this larger closure is needed.** Extend the physical solution on $`U_0`$ to all letters in $U$. Each nonempty subcollection of $`F'\setminus F`$ has a physical letter outside $`U_0`$ appearing only once, by (1) on the physical graph. There is room because $`|F'|=o(h_0)`$. Remove such a row repeatedly and insert in reverse, choosing its private letter to give any permitted sum. Values on any unused letters can be fixed arbitrarily. Thus any solution of the small test has the needed extension, even if it disagrees with the true word.

For groups outside $U$ perform the [same boundary contraction](what-survives-every-address-on-unique-planted-letters.md#the-uninspected-part). Each boundary row has an outside pair, disjoint from all other such pairs. Wholly outside rows have three distinct groups even after contraction, the resulting hypergraph is linear and expands with $`4|V(S)|\gt7|S|`$ through $`\lfloor h/4\rfloor`$ rows. For the linearity argument it suffices that wholly outside rows already had the distinctness and pair property. We use the order-29 component vector with budget $`D=\lfloor h/32\rfloor`$.

## One adjustment for all orders

Inside each full group give the letters constant offsets cycling through all 29 residues. Its physical letter at slot $i$ takes the form
```math
                            x+u_i+b_i(x)
                       \pmod {29},\qquad b_i(x)\in\{0,1\}.
```
Here $x$ denotes the base of the group and $`u_i`$ its slot offset. Absorb the offsets into the row translates. For a boundary pair use opposite copies of one formal letter with constants summing to the translated target minus the held letter. This makes the printed row true for every choice of increments. For other rows require translated base sums in $`0,\ldots,4`$, again sufficient for every choice.

Fix the group and $x$. Record **55 separate vectors** of length $p$, one for the contribution to $P$ from each bit type summed over the group. A change of $`b_i`$ toggles precisely the positions where the two neighboring letter encodings differ. Every bit type changes somewhere on the cycle by nonconstancy. Thus each type changes on at least $`W/29`$ slots. Any fixed nonzero linear test of the 55 output vectors uses at least one such type. The tested changes are independent fair bits on at least $`W/29`$ slots, even with other types in the test, since the matrix columns at distinct bit positions are independent. The probability that these changes do not span all outputs is at most
```math
                         2^{55p-W/29}=2^{-k^2}.
```
Take a union bound over groups, base letters and offered lists. The offsets for each full group are fixed in advance. The translation and reversal of a base in a contracted pair just permute the 29 cases. This event works simultaneously for any selection of held groups and all subsequent changes of the raw combinations.

Choose constant target vectors for every bit type of every free group. All word contributions from held letters and pads are constant as well. Make their grand sum the desired common $b$, which is possible since a full free group remains. At each base value choose increments reaching the specified vectors. **Use that same choice across all orders.** Each complete interval now contributes a constant for every linear combination of the measurement rows. Indeed the positions of each type in a group lie together in a single interval of that order. Within an interval any intermediate prefix depends on at most $l$ formal groups, since only its current partial interval contributes nonconstant terms. Physical bits of old letters still use at most one formal group each.

[OldMeasurementsInSeveralOrders.lean](../lean/OldMeasurementsInSeveralOrders.lean) at `ece58a294` checks the choice of one bit per letter for all its contributions under surjectivity (`adjustable`), summation by position class under an additive map (`merge`) and the remaining interval dependence (`insideInterval`). Lean 4.19, trust level zero, standard axioms. The rank event, sparse closures and applications to the test are mathematical arguments here.


## Returning to the equations

Use the [order-29 component argument](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#what-a-low-degree-zero-means) on the contracted groups. Every initial clause holds on its legal local assignments. In particular a raw transition is an identity on the formal product, and all its copies use the same choices. Every later constant and endpoint is obtained by evaluating the deterministic gates at the proposed values, as the later measurements have zero coefficients on the old bits and private measurement chains. All original printed signs and auxiliary positions are retained.

Each monomial in a line uses at most $`ld\le D`$ groups. When multiplying a parent of degree below $d$, the multiplier uses at most $l$ more groups. Expand that multiplier into products of single-group indicators, one group per factor. Apply the vector multiplication rule successively using the reserved room. After cancellation charge each new line afresh. Similarly a local implication involves at most $ld$ groups in total. For dropping squares each product fits the same bound. The positive real component argument therefore holds. An old-only quadratic still uses at most two groups per term, so the specialization by singleton weights applies even after a derivation involving prefixes. All premises of that joint rule hold on the unrestricted product of the formal letters. Any semantic consequence therefore pulls back to the zero function, hence zero component vector. The constant one has nonzero vector, proving survival.

This proves the asserted test, and coupling bounded responses gives the signed estimate with the simultaneous failure probability. The proof does not equate scores for inconsistent substitutions. It also does not allow arbitrary postselection of the orders, a nonlinear change of the measured names or general computation using the old constraints. It gives no unconditional class separation.
