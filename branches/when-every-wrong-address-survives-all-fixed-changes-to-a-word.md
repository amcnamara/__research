# When every wrong address survives all fixed changes to a word

The [list test on a unique old word](which-frequency-lists-must-span-at-the-genuine-address.md) loses the magnitudes of the displacement inequalities in (1). Keep them all, including restrictions by squares of low-degree polynomials. Can feasibility of the resulting system select the real measured address?

**Every address can still pass, even for one positive moment functional per proposed endpoint shared by all the changes.** The construction below has a growing degree bound on the *physical* names, including all prefixes. A change that uses the values of those names can escape. There is an explicit affine example at the end. Neither this example nor the feasibility test supplies an unrestricted [signed score for every old instance](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress).

## Which inequalities?

Use the [two-word grammar](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$. Let $Y$ range over all physical bits and $L$ count violated clauses, with shifted values $`Y+s`$ taken over the binary field. A deterministic satisfying word obeys

```math
                 L(Y+s)\ge 1\quad(s\ne0,\delta).
```

Here $`\delta`$ is the difference of the two words. Its shift has **zero** loss on either endpoint, even after averaging over them on that print. This qualification is essential. Equivalently for our test, include a pin choosing one endpoint at a name where they differ, count its violation in $L$ and use all nonzero shifts. A pin omitted from the loss cannot justify the latter inequality.

Allow the test to know the layout. For a proposal fix the marker and guard to zero, all individual raw exits to any values summing to that proposal, the whole downstream computation and either of the two array choices. Leave earlier names subject to their defining clauses. Use the candidate endpoint difference in the unpinned test. It is determined independently of the earlier names. Every true endpoint has at least one such choice. The addresses below are the $`26k`$ measured bits, with the remaining suffix markers zero. Take late parameters legal simultaneously on these addresses, with the two distinct extensions. This part of the comparison is deterministic.

Ask for real multilinear Boolean moments $`\mathcal E`$ through degree $`2D`$, normalized at one and nonnegative on squares of inputs of degree at most $D$. Ask for every clause violation and pin violation to vanish, including products with monomials within the degree budget. In addition require simultaneously

```math
           \mathcal E[P(Y)^2(L(Y+s)-1)]\ge 0
           \qquad(\deg P\le D-3) .                                      \qquad (1)
```

This includes all paths of up to $`D-3`$ adaptive bit probes followed by one fixed shift per leaf. Use the conjunction of the answers for $P$. Zero-mass branches require no division. It also includes randomized choices and aggregation with nonnegative weights. Testing feasibility can be extremely expensive. Granting it as a yes or no answer is enough for the comparison.

Take

```math
  D=\left\lfloor(m/k^5)^{1/4}\right\rfloor,\quad m=2^k,\quad
  R=(s_{\rm grammar}+2)26k=O(k\log k).
```

This $D$ is a moment parameter. There are $R$ individual measured rows. For all sufficiently large $k$ one can append a uniquely satisfiable component to **any** disjoint uniquely satisfiable payload on at most half the old names and pad to the exact length. For independent uniform raw measurements the probability of simultaneous feasibility at every proposal is at least $`1-2^{-k^2}`$. Arbitrary permutations and sign flips preserve the statement. If a bounded score uses the proposed address only through these answers, its real minus uniform comparison on this distribution has magnitude at most $`2^{1-k^2}`$. This bound presumes legality of the late stage, for example by using an independent legal choice. Any other failure probability must be charged separately. The construction gives no hardness guarantee for recognizing structure in the printed clauses.

## The component

Use $`A=C D`$ hard bits $x$, with $C$ a sufficiently large fixed integer, and $`6A`$ proper triples of literals. Choose them so that there is no satisfying assignment but the odd literal parities admit positive moments. Here is the elementary argument behind this use of the [Grigoriev parity construction for Max 3SAT](https://www.sumofsquares.org/public/lec03-2_lowerbounds_csp.html). Use independent uniform distinct-variable triples with independent literal signs. The expected number of satisfying assignments is $`2^A(7/8)^{6A}=o(1)`$. The chance that some $j$ triples use fewer than $`7j/4`$ distinct bits is at most

```math
 \binom{6A}{j}\binom{A}{\lfloor7j/4\rfloor}
     \left(\frac{\lfloor7j/4\rfloor}{A}\right)^{3j}
 \le [C_0(j/A)^{1/4}]^j
```

for an absolute $`C_0`$ and $j$ up to a sufficiently small fraction of $A$. The sum is $`o(1)`$, by splitting at $`\sqrt A`$. Thus through $`8E`$ triples with $`E=8D`$, at least $`j/2`$ bits occur exactly once among any $j$ triples.

Set the moment of a sign character of size at most $`2E`$ to the product of the prescribed parity signs if its mask is the XOR of at most $`4E`$ triples. Set it to zero otherwise. Two such representations have empty symmetric difference by the expansion. Relate two masks of size at most $E$ if their difference has a representation. Composing two relations uses at most $`8E`$ triples and must reduce to at most $`4E`$ since the endpoint difference has size at most $`2E`$. The signs multiply, so the moment matrix is a direct sum of signed rank-one blocks. Write $H$ for these positive hard moments. Each odd literal parity holds on its three-bit marginal, since the marginal is nonnegative by squares of indicators and has the prescribed parity moment. This makes every hard clause hold locally.

Add a switch $a$, $`l=64D`$ mask bits $u$ and fillers $r$. At $`a=0`$ clamp $`x,u,r`$ individually to zero. At $`a=1`$ impose the hard clauses. In each hard clause compute the OR of its first two literals unconditionally, then use the output with the third literal and $`\neg a`$. Add deterministic AND names for every mask times every hard bit, every mask times every filler, and all distinct mask pairs. Pad shorter clauses by all signs of distinct spare names. This preserves the number of violations for each shorter clause. Pin spare old positions to zero. There is exactly one actual extension. For the moments use $`a=1`$, the true values of the disjoint payload and all the zero outer clamps. The hard moments enter only in this false branch.

## Keeping every prefix

Order the component in $`W=O(D^2)`$ consecutive windows. Give each mask times hard bit its own window. Place the unmasked variables once in incident windows. Give each mask pair and each hard OR gate its own window. Give every window $B$ new, distinct, unmasked fillers. Put the products of any one mask with **all** fillers in a window already using that mask. It is important that these product positions have their own measurement coefficients, independent of those at the unmasked positions. A window uses at most two masks and two hard bits, though it can see fillers from anywhere. Put all fixed positions before the windows.

For each raw chain prescribe its value after every window. Intermediate exits can be zero and the last exits are the requested ones. These extra prescriptions are for constructing the moments alone. Fix $u$ for now. On an arbitrary hard input the exit requirements take the form

```math
                         A(u)r=b(u,x)
```

over the binary field. There are $`RW`$ rows. Each window uses its own entry and exit constants. Each physical bit inside a window, including a partial chain, is affine in $r$ for fixed $`u,x`$. The rest of its formula uses only that window's hard and mask coordinates. Even for tapes leaving the old positions in place, the later protected measurements read only the power and suffix names with nonzero coefficients. Their copies and subsequent gates are fixed, except for aliases of earlier names which can inherit their windows.

Here is the event needed from the independent coefficients.

* $`A(u)`$ has full row rank for every $u$.
* For at most $`2D`$ touched positions, take the XOR of their linear parts on $r$. If it belongs to the row space of $`A(u)`$, the unique expression uses only rows of touched windows.

Indeed, choose $u$, the touched positions, row coefficients in touched windows, and $j$ nonempty row combinations in distinct other windows. In those $j$ windows expose everything except the raw coefficients at their unmasked fillers. Each of the $`jB`$ corresponding filler coordinates in the equality has an independent fair bit, despite the products elsewhere. Earlier exits have already been replaced by constants. The same argument for the empty set of positions handles row dependence. There are at most $`C_1 m`$ possible positions to charge, counting only the old source and distinct partial readings, since aliases may be identified and $`R\lfloor m/k^3\rfloor=O(m)`$. Include a zero term for padding the list. The total failure probability is at most

```math
      2^l(C_1m)^{2D}2^{2DR}\big[(1+2^{R-B})^W-1\big]\le 2^{-k^2}
```

if we take

```math
       B=(l+1)R+\lceil\log_2 W\rceil+l+2D(R+\lceil\log_2(C_1m)\rceil)+k^2+5 .
```

The number of old positions used is $`O(W B l)=O(D^4 k\log k+D^3 k^2)=o(m/k^3)`$. This proves the required fit. The event is independent of the prescribed exit values.

## The same moments for every shift

Use the uniform law of $r$ in that fiber, then apply $H$ on hard bits and finally average uniformly over $u$. Write $`\mathcal E_u`$ for the functional before the last average. To see that this is well-defined, use sign characters for physical monomials. The conditional average over $r$ is zero unless the character frequency is a row combination. On the good event this is a condition on touched windows alone. If the frequency is $`\lambda^{\mathsf T} A(u)`$, include the phase $`(-1)^{\lambda\cdot b(u,x)}`$. For at most $`2D`$ touched sites the result depends only on their at most $`4D`$ hard bits and at most $`4D`$ mask bits. This conclusion also applies to the zero result, because membership can be tested with the touched rows. No global inverse is evaluated inside $H$.

For positivity fix $u$ and expand a polynomial of degree at most $D$ into physical sign characters. Group its terms by their frequency on $r$ modulo the row space. In a group choose a reference term. Each term relative to the reference has a sign depending only on the hard bits of the two terms' windows, at most $`4D`$ bits. The fiber average of the square is a sum of squares of these signed combinations of coefficients. Cross terms vanish between groups, and the reference sign disappears on squaring. Thus $H$ applies and gives a nonnegative result. The finite grouping step is [`DisplacedAddress.colors`](../lean/AllDisplacementsAtAProposedAddress.lean). We obtain

```math
      g(u)=\mathcal E_u[P^2]\ge0,\qquad \deg_{\rm Walsh} g\le4D .
```

Every actual clause and specified pin has zero expected violation for each fixed $u$. All but the activated hard rows hold pointwise under the substitutions, and those rows hold by the three-bit hard marginals. For a violation indicator $I$ of arity $`j\le3`$, Cauchy–Schwarz first gives $`\mathcal E_u[I M]=0`$ for monomials of degree at most $D$, since $`I^2=I`$. For $`\deg M\le D-j`$ we also have $`\mathcal E_u[(I M)^2]=0`$ by idempotence. A second application gives the remaining products through total degree $`2D`$ with the usual allowance for a row of degree $j$.

## Charging simultaneous changes

Fix the entire displacement, even after inspecting all clauses and measurements. Group the shifted loss by the gates and tests that generated it. Each shifted clause contributes a nonnegative expectation against $`P^2`$, using the square of its shifted violation times $P$. A deterministic gate that necessarily fails contributes at least $`g(u)`$ when its failure is forced under the substitution. Indeed the indicator of each local truth-table pattern uses at most three bits. Square it with $P$ and sum over patterns. Padding signs sum out exactly.

* If the disjoint payload changes, its uniqueness gives a violation. The same is true of fixed padding, or a change among the clamped outer guard, its private contradiction or markers. Those assigned values are constants.
* Changing $a$ exposes all $l$ shifted masks to zero clamps. Changing any mask, say $`u_i`$, exposes all other masks through the pair products. At fixed $`u_i`$, the error bit of each changed-input product with $`u_j`$ is $`u_j`$ plus a prescribed constant. With the masks unchanged, moving any hard bit or filler also exposes every mask through its product with that bit. This does not require the changed bit to be unbiased. In each case at least two requirements fail except on a set of at most $`2(l+1)`$ mask values. Choose just one applicable test in this list.
* Otherwise a change of deterministic outputs forces an earliest wrong gate, with the same inputs as before. Check the source and measured gates first. At unchanged late inputs the two permitted tag choices and all their consequences are constants on the substitution. A third choice fails, and a second choice must either be the excluded swap, fail the charged pin or change a required output incorrectly. Aliases of earlier values are checked by their copying gates.

Consequently outside a set of size at most $`2(l+1)`$ the second case gives at least $`2g(u)`$ in conditional weighted loss. In the other cases the single required failure suffices everywhere. For the second case the Fourier expansion above has at most

```math
       S=\sum_{i=0}^{4D}\binom{l}{i}
           \le 4^{4D}(5/4)^l\le2^{l/2}
```

frequencies. Each coefficient has magnitude at most the mean of the nonnegative $g$. Hence $`\max g\le S\,\mathbb E g`$ and the exceptional set carries at most half the weight. This proves (1) by [`DisplacedAddress.weighted`](../lean/AllDisplacementsAtAProposedAddress.lean), without a union bound over shifts or over polynomials. Both lemmas were checked in Lean 4.19.0 at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The construction and its application to the physical gates are handwritten.

## An affine update gets through

For the particular construction one can find a single nonzero filler displacement $v$ satisfying

```math
                         A(u)v=0\quad\text{for every }u.
```

Each row of $A$ is binary affine in the masks. Stack its constant and linear parts over all windows. There are at most $`(l+1)RW`$ rows on $`BW`$ columns. The choice of $B$ above leaves a nontrivial kernel, and ordinary elimination suffices with the generating layout.

Toggle the selected fillers and toggle each of their product names by its mask bit. In each measured chain add the cumulative XOR of the resulting input changes. No window exit changes. A prefix update uses at most the two mask names in its own window. Change any alias accordingly, and leave everything else alone. The map is affine over the binary field, has no fixed point and cannot swap the two real endpoints, since it changes a filler. A real word necessarily incurs a clamp violation. The fake functional sees zero loss after this update. Indeed the update just translates $r$ inside its fiber and maintains every defining substitution. Its shifted clauses are within the moment budget since each affected output is the parity of at most three bits and $D$ is large. Thus allowing a different change **at each output**, even with few inputs per output, goes beyond the common short probe path in (1). This defeats this specific functional. It does not certify that no other one survives, or that the chosen update distinguishes addresses without further work.

## A signed check without a large-degree assumption

The [finite control](../experiments/charging_all_displacements_on_two_signed_power_words.py) uses the [reduced printer](../experiments/checking_eight_equal_gains_on_the_signed_public_diagonal.py), the [full old chains](../experiments/pricing_a_genuine_address_by_public_quadratic_derivatives.py) and [the symbolic signed-clause check](../experiments/checking_the_old_clauses_under_every_proposed_power_address.py) at `1f7a5a76c`. It has degree six, constant weight in (1), one mask and specially chosen raw coefficients. It tests the proposed inequality on a finite input. The growth and probability estimates above concern the separate asymptotic construction.

Join the 15 pairs on six elements to the 15 perfect matchings containing them by incidence. Subdivide one edge. Put one bit on each of the 46 edges of the new graph. Demand even parity at each vertex, including the switch in the new degree-two vertex's equation. Sum all equations to force the switch off. When off it clamps the edges, mask and fillers to zero. When on the residual is an odd-charge Tseitin system. For a comparison with the cut method see [the formalized Grigoriev theorem](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/Propositional/Algebraic/SumOfSquares/Tseitin.html). Here the finite check derives its moments directly.

Classify all 16,262 edge subsets of size at most three by their inner products with a cycle basis. Two have the same class exactly when their difference is a cut. Each cut of size at most six occurs this way. For each one recover the smaller shore and give the cut character the sign of the total charge there. Noncuts have moment zero. Including the empty shore, the numbers at sizes zero through five are $`1,31,465,183,210,42`$, and there are no others. In a triangle of masks in a class the three shores sum to zero since their union misses a vertex. The signs therefore give positive blocks of rank one, 8,056 in all. Each edge is unbiased, and each of the 122 residual clauses has zero expected violation.

Use two copies of the mask product for each edge and each filler. A shift moving an edge or filler with fixed mask fails each of its two gate checks with probability one half. If the mask changes use an unbiased edge, conditioning on the mask. A change turning off the switch exposes all edges to clamps. Other cases follow by first incorrect gate or endpoint as above.

The first 46 fillers duplicate edge values in the substitution, with matching measurement columns placed immediately after each edge and its two products. The final 25 fillers have the identity as their columns, with duplicate product effects canceling. They set all 25 readings. At fixed mask every physical name substitutes to a constant or a single signed edge. An update flips the first filler, changes its products and uses the terminal fillers to cancel its effect. Each physical change is constant at a given mask, so the whole update is affine and it always moves that filler.

At `fde560f68` the old part has 353 names and 1,530 clauses. Both real words pass the entire signed layout of 2,412,444 names and 9,821,001 clauses. The measured address is 6 and the real swap changes 15 names. At each mask and all 32 proposals, both formal endpoints leave exactly the 122 parity clauses before and after the affine update. The check evaluates every signed triple against the full space of its three substituted literals. It does not enumerate all physical shifts. The case split above reduces the constant shifts to the checked clamp, parity and product costs.

| Mask | Changed old names | Changed physical names |
| ---: | ---: | ---: |
| 0 | 15 | 8,568 |
| 1 | 36 | 6,870 |

The test concerns the feasibility statistic in the genuine-address comparison. It does not claim that the substituted endpoints are satisfying words. In particular the printed switch is visible at position 2,266,092 with reversed polarity, and the finite parity contradiction can be detected directly by binary elimination. Reading actual coefficients, adapting many output changes to the word or changing the reprint can all use information outside this statistic.
