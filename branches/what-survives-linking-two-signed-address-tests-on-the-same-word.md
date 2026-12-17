# What survives linking two signed address tests on the same word

BIAS, family 947, r1876. The [single masked site](a-guess-at-any-reprinted-site-for-the-genuine-address.md#reprint-the-old-instance) and the [paid terms of a parity chain](one-direction-of-a-plant-on-the-other-genuine-address-rows.md#the-paid-terms) expose new names for old information. A clause proof could use the **original and auxiliary signed prints together**, including the measurement prefixes and the prescribed relation between their answers. Does the wrong answer then become distinguishable by refuting it?

On the sources below there are two negative results.

* Over the binary field one can include **all** paid targets at once, even when the auxiliary shares were deliberately solved for. There is no change in the graded ranks between proposals. A degree-three calculation explains exactly what the eight clauses per masked triple buy on an arbitrary old formula.
* Over **every** field, for one linked test, even allowing arbitrarily high degrees with a small enough menu of signed products, all matched proposals survive. Without the original challenge pinned, every individual masked site or paid observation admits both values separately at every auxiliary answer in this test. The exceptional probability is charged under the actual draws.

These are statements about proof systems. A wrong proposal has no satisfying extension. There is no bound here on an arbitrary function of the displayed clauses or on the full [signed gap](../metrics/2026-12-17-rp-gap.md#the-exact-comparison).

## Two links

Use $`c=1`$. Write $`X=(1,x)`$ for the unknown old word including a leading constant. Work with the [genuine odd-power generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) with guard fixed to zero, or with the guard removed and zero markers. The measurements on the original old positions include a challenge row $q$ and subsequent rows $B$. The printer has enough room by using scale $`k+1`$ for the original and $k$ for the auxiliary. Zero padding is suppressed in affine rows. Use the specified full prefixes including copies. All references to names can be transported through independent sign changes and permutations.

1. In the parity version, choose a paid type $d$ at some old index $j$. The extended word $`E_P X`$ includes $`y_0=PX`$ followed by $`y_j=y_{j-1}+x_j`$. The test reads one of $`y_{j-1},y_j`$, optionally plus $`x_j`$. Its offset $`v_d`$ from $P$ is a prefix. Set $`P=q+v_d`$, so the paid bit is exactly $`qX`$. Use the [actual sharing law](one-direction-of-a-plant-on-the-other-genuine-address-rows.md#giving-the-auxiliary-procedure-its-own-measurements) with auxiliary aggregate rows $`Q'E_P=B`$. Here $B$ has $`26k`$ rows. Link both prints on the same $x$. Test the same proposed $B$ answers on both, with the selected observation set to the proposed challenge bit.
2. In the masked version, choose a site $i$ and use the [three-row prescription](a-guess-at-any-reprinted-site-for-the-genuine-address.md#prescribing-one-row-without-knowing-the-bit) $`M_i=q`$. The selected site is $`qX+c_i(x)`$. The residue may depend on the word. In addition to the masked clauses, allow a whole auxiliary print on them with independent measurements. Here its proposals are independent coordinates. Do not equate the selected site with the challenge when its residue is nonzero.

Arbitrary changes to the measurement matrices outside these conditions need not preserve the result.

## What the eight clauses give at degree three

Use binary polynomial calculus on Boolean functions. For the three signed literal truths $`a,b,c`$, set $`A=a+r`$, $`B'=b+r`$, $`C'=c+r`$ and $`w=y+r`$, where $r$ is the mask and $y$ the new majority site. Each majority input pair has two complementary forbidden corners with the output. Adding the two violation polynomials gives the product of the two inequalities with $y$. For the three pairs of $`A,B',1+r`$ this gives

```math
             (a+w)(b+w),\qquad a(1+w),\qquad b(1+w).
```

The not-all-equal pair on $`y,C',r`$ gives $`(1+w)(1+c)`$. The sum of the first three products is $`O=w+a+b+ab`$. Adding $`(1+c)O`$ to the fourth gives the original violation $`(1+a)(1+b)(1+c)`$.

Conversely $`aO`$ and $`bO`$ give the second and third products. Addition gives the first and the same multiplication by $`1+c`$ gives back the fourth using the old violation. Split each product into its two original terms by multiplying by $y$ or its complement for a majority pair, and by $r$ or its complement for the last pair. Products are reduced on the Boolean cube before further multiplication. No parent multiplied here has degree above two.

Thus the full information is the old clause and **one unmasked OR name** with $`O=0`$. Multiple reprints of this ordered clause can share that name, since subtracting two such definitions gives an affine equation. This works for any original triple. A bare clause does not make the OR affine in its old inputs, as is seen with $`c=1`$. The other mask and prefix definitions are affine. In particular, if there are no old input names in a standalone masked print, first name the unmasked inputs by adding $r$ back. The terminal equations defining the masks then follow by summing the chain equations. Introducing or dropping these affine definitions preserves the filtered quotient by [affine substitution](when-the-old-clause-ranks-cannot-price-a-proposed-address.md#local-spaces-before-imposing-readings).

[UnmaskingTheEightClauses.eliminate](../lean/UnmaskingTheEightClauses.lean), `84e1a8e8c`, checks the two derivations with only the displayed quadratic parents and affine multipliers. It is a local identity, without a premise that a solution exists.

## A source with no new nonlinear names

Use $J$ consecutive [activated pigeon blocks](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance) on $N$ holes each, with the expanding graphs and the one collision from that proof. In each block use an activation $a$ as a third literal on the one collision. At $`a=1`$ every edge and filler in the block is clamped to the designated edge assignment and zero fillers. At $`a=0`$ the graph pigeon formula remains. The latter is impossible. Thus the old word is unique. Fix three leading bits to one using seven proper clauses, with $p$ the first such bit. Use this clause order within each block.

* For each pigeon, keep the three positive edges as the ordered positive triple. Use each negative pair as the first two literals of two triples padded by both signs of $a$, except that the collision gets just the positive padding.
* Write each clamp with first literal $`\neg a`$, the clamped literal second and both signs of $p$ as padding. Add $`(f,a,p)`$ for each filler $f$. This last clause is redundant.
* Place a run of $W$ fillers immediately after each graph edge, and a final run after those. In the clause list emit the positive triple at its third edge, before that edge's fillers. Emit each filler clause at its own filler. Keep the rest of the block's rows within the block.

The redundant clauses do not alter the filtered quotient since they follow from the pin on $p$ in degree three. The same holds for the full sign padding. The OR of the first two literal truths in each row has the following binary expression through degree three.

| Row | Unmasked OR |
| --- | --- |
| Positive triple with last edge $e$ | $`1+e`$ |
| Ordinary negative pair | $1$ |
| Collision | $`1+a`$ |
| Clamp | $1$ |
| Extra filler clause | $`f+a`$ |
| Leading pins | The prescribed constant |

For the positive triple the pair products vanish by functionality. Its positive violation then gives the sum of the three edges equal to one. For the collision on edges $u,v$, the violation gives $`uv=auv`$ and clamping gives $`au=av=a`$. For the extra filler clause use $`af=0`$. The other rows follow immediately from their two signs or the pins. Thus every OR definition above can both be obtained from and replaced by the corresponding affine definition in the old system. The same holds if the masked and original copies both occur. To link the two sets of names one can give the unmasking XORs explicitly.

Use $`R=(s+2)26k`$ individual raw rows on the auxiliary old names, and $`R_0`$ the corresponding count at the original scale. For example take

```math
 \begin{aligned}
 W &= 16(R_0+5R+k^2+3), \qquad n_0=\lfloor 2^k/k^3\rfloor,\\[0pt]
 J &= N=\left\lfloor(n_0/(1000 W))^{1/3}\right\rfloor .
 \end{aligned}
```

The degrees of the holes are bounded in the chosen graphs. All the old clauses, new names and new clauses take $`O(JNW)`$ slots. Pad each input to its prescribed number of names by zeros using the two other leading pins and all four signs as needed. These extra forced names are outside the masked and paid lists. The mask applies to the original proper formula **before** size padding. If desired the masked grammar itself can fill its old arity exactly by duplicating a leading pin clause as many times as necessary before masking, since each extra clause gives one more majority site. Then those additional sites are masked too.

## Simultaneous binary tests

Take an integer cap $`3\le D\le \min(J,2\lfloor\gamma N\rfloor/15)`$ as in the [graph degree bound](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance). Use this cap for the dynamic closure, including multiplications after cancellation. Each original aggregate row is a uniform affine row. Require its matrix to have full row rank on the fillers of each block. The probability of failure is at most $`J2^{26(k+1)-W}`$ by using just one run per block.

Fix all original proposed aggregates. Attach any finite number of parity reprints sharing the old variables with the stated alignment, including all paid types. There is **no independence condition** on how these reprints are chosen. Their early gates are affine. After substitution every paid trial is just the first original equation and every new proposed aggregate just one of the subsequent equations. Replacing an aligned answer by a contradictory one would of course give an affine contradiction. An XOR definition is recovered by summing its four violations in characteristic two, and each violation is recovered by multiplying the definition by two literal indicators. Hence this elimination works at the stated cap regardless of prefix order.

The old quotient is now exactly the one for the original affine equations. Each nonzero combination sees fillers of at least $D$ blocks. The [filtered basis and convolution](when-the-old-clause-ranks-cannot-price-a-proposed-address.md#a-basis-simultaneously-free-in-the-readings) apply, since the only changes to the block clauses were the equivalent paddings and redundant clauses just checked. In particular the old quotient contains the unit as a nonzero class at **all** answers, with identical graded dimensions and old leading spaces. This remains true after eliminating the affine names in all the copies. In the full signed systems each fixed aggregate forces the subsequent address map and all the later constants. By the [late array calculation](when-the-old-clause-ranks-cannot-price-a-proposed-address.md#exact-effect-of-a-further-test) there is one extra free endpoint bit per separate legal array. Individual raw shares are defined on the old word here, so do not separately count free raw bits. With $h$ such arrays and ordinary graded series variable $t$, multiply the old series by $`(1+t)^h`$ through degree $D$. Fixing an endpoint removes its factor.

The same reasoning includes masked reprints. First eliminate the masked names by the table. This gives an affine map on the old positions. Attaching just the masked clauses introduces no reading equation. If whole additional prints are used, keep a basis of the combined aggregate rows after substitution. The same conclusion holds whenever the proposals respect all dependencies and each nonzero combination of the basis sees at least $D$ blocks through fillers. For **one** extra masked print with independent raw draws this costs at most $`J2^{26(k+1)+26k-W}`$ including the original exception. Indeed the masked map has full column rank on the augmented old word since it includes both the unmasking bit and every masked input. Independent uniform rows pulled back through this map remain independent uniform conditional on the map and the original draws.

Here the masked target equals $`qX+c_i(x)`$, so its equation after subtracting the actual residue is already accounted for. Fixing a residue **value** independently can give extra information. In particular fixing every masked input residue fixes the entire original word. The simultaneous paid conclusion does not make that error.

## One linked test over every field

Here is a different argument. It keeps every prefix a constant or a literal over a single graph, and handles both low-degree proofs and [sparse signed products](what-a-sparse-clause-proof-can-learn-about-an-odd-power-address.md#distinct-products). The two chains can be nested, since the first printer measures names created by another measurement. Allow arbitrary signs and clause order after generation, preserving the indicated order inside the chains.

For a fixed paid type or masked site, leave a graph block free with $`a=0`$. Keep every other old site outside the block at its true bit. Choose a block away from the paid index, or away from the old bit, clause or prefix step of the selected masked site. Initial mask names and terminal corrections exclude no block. A paid prefix then includes all or none of the block. Assign the three masks freely in the masked version. In the parity version assign the first running total $`y_0`$ freely, preserving the unweighted parity of the original word.

### A joint rank test on one filler run

Let $v$ vary the $W$ bits of this run alone, with initial states fixed. Collect the following linear coordinates of the change.

* Terminal changes for the inner chains. These are the three mask rows on $v$, or $`Pv`$ and the parity of $v$.
* Changes of all $R$ auxiliary raw sums, **separately** for each of the following streams, using names in the run only. For the masked instance these streams are masked old bits, the extra filler OR sites, and each of the three running prefixes. On the first two the change is $v$. On a chain with coefficients $U$ it is the vector of prefixes of $`U_jv_j`$. For the parity instance use old bits, the prefixes with coefficients $P$, and the unweighted prefixes. A change of the incoming parity of the unweighted chain is treated separately, since the first terminal change is already a coordinate.
* Changes of the independent original raw rows. Omit one share of the original challenge, and in the parity case one share of each original row in $B$.

All these outputs together number at most $`H=3+5R+R_0`$. Demand that the run map have full row rank.

The law matters here. For the masked case the prescription at a fixed site is a bijection from a uniform challenge and the other independent draws to the three uniform rows. For the parity case generate $P$ and independent auxiliary raw shares first. Recover $`q=P+v_d`$ and $`B=Q'E_P`$. Equivalently one can draw $q,B$ first and solve the indicated auxiliary entries by the identity block of $`E_P`$. These give the same law since the solved entries have a unique completion. In either case, given the required original aggregates, retain all independent original shares and recover the omitted ones by subtraction. On zero padding simply suppress the irrelevant columns. In this parametrization the random entries required below really are independent before the omitted shares are reconstructed.

A fixed nonzero relation using an independent original raw row or a direct stream has probability $`2^{-W}`$ by exposing one row last. If it uses a running stream, condition on the inner mask. For the support $S$ of that mask in the run, expose the selected raw row at the $`|S|`$ corresponding prefix sites last. Its contribution on those input bits is an upper triangular array of suffix sums with diagonal one. Thus at most one assignment there works. Averaging over the fair mask gives

```math
 2^{-W}\sum_{S\subseteq[W]} 2^{-|S|}=(3/4)^W.
```

The unweighted stream has full support. A nontrivial relation involving just terminals is either impossible or costs $`2^{-W}`$. This reasoning works even for a relation involving multiple streams because the actual raw positions are distinct. [LinkedPrefixRank](../lean/LinkedPrefixRank.lean) at `82806881f` checks the triangular uniqueness, finite count and mask average in `determined`, `fixedMask` and `randomMask`. Over all runs a valid upper bound for failure is therefore

```math
                 \epsilon=J(3N+4)2^H(3/4)^W .
```

No factor for the number of proposals or for the mask values occurs. For separate prescriptions at different sites a union bound over their polynomial number still leaves $`2^{-\Omega(k^2)}`$. This uses the law at each fixed site, not the law conditional on a favorable postselection.

### Why the prefixes stay literal

Use the unassigned edges of the free block as graph variables. At the first two edges of a positive triple, the associated OR site is not yet emitted. At its third edge assign that site by the **complement of the third edge**, then apply the fixed mask. Assign a negative-pair OR or clamp OR to one before masking, and a filler OR to its filler before masking. These assignments are substitutions into an impossible graph, so check the clauses. The positive triple leaves its positive graph clause and negative pairs. The extra negative triple from one majority implication is a weakening of a negative pair. Assigning a negative-pair OR to one leaves that negative pair. All other new rows are tautological. Thus the only nontrivial residues are the graph rows and weakenings by one literal. They have proofs at cap three. This check uses the majority clauses themselves and works also in odd characteristic.

Process one graph edge and its following run at a time. Turn the edge on formally. Compute its terminal changes, its direct and prefix contributions to every stream through the **end of the run**, and its effects on all independent original rows. The prefix changes include the incoming change from this edge at every subsequent prefix inside the run, even on copies. Solve for a subset of the run by the full rank test to cancel that entire vector. Set just those fillers equal to this same edge. All inner chains leave the run without dependence on the edge. The unweighted chain starts at the prescribed terminal of the first chain, which does not change. Each measured stream locally contributes zero dependence on that edge, so its raw prefixes start fresh before the next edge.

The omitted original rows also reset. In the parity case the change preserves the weighted and unweighted terminals and hence $`q=P+v_d`$ on this edge and run. Each auxiliary raw change is zero, so $`B=Q'E_P`$ has zero change there. In the masked case the three terminals do not change, and the site prefix includes all or none of this block. Hence the effective challenge row has zero change too. Each omitted share is therefore constant in this graph edge after the run. This argument uses the **whole** effect of the edge and its assigned fillers on that one run. It does not assume a separate random draw for any dependent share.

In the final extra run first realize the chosen terminal values. The masks and initial states used in computing the streams are now consistent. With zero further terminal changes, use the same rank test to correct the raw targets, using just the direct old-bit stream for the auxiliary corrections. Set all other stream corrections to zero. Give the independent original shares targets realizing all remaining proposals. The omitted shares now give the prescribed aggregates by construction. An adjustment with zero terminal changes only affects prefix sites inside its run. The original and auxiliary equations are imposed on the **same** old bits.

For a paid request the unchanged parity of the free block keeps $`v_dX`$ at its true value. Varying $`y_0`$ realizes either challenge. For a masked input or clause outside the block, moving $r$ varies the selected site. Each initial mask is free. For an accumulator before the block its own pad can be varied independently of the input terms and $r$. After the block use the total and the fixed suffix to express the prefix. Its own pad is again independent of the total and $r$, since the three pads for the three chains are respectively the second, third and second mask. This includes the correction positions. Thus either challenge can be set, with the actual residue for the chosen site unchanged. Without a prescribed challenge this gives both separate options at that site. It does not give arbitrary simultaneous options.

Every prefix in each printer is now a constant, a free graph literal or its complement. The remaining late gates receive constants by the [literal substitution](what-the-old-clauses-still-allow-at-every-measured-address.md#the-literal-substitution), and an allowed endpoint can be chosen in each array. Signed renaming preserves this property. Consequently a refutation through cap $D$ would project to a graph refutation at that cap, contradicting [Mikša and Nordström, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38). A proof in the signed-product convention with a subexponential number of distinct products in $N$ would also contradict the [graph support bound](what-a-sparse-clause-proof-can-learn-about-an-odd-power-address.md). Each product projects to at most one, and the weakenings cost only linearly many new constant-size products.

### What this charges

If a bounded score with values in $`[-1,1]`$ uses the candidate only through these matched refutation outcomes, its absolute signed gap is at most $`2\epsilon`$ for a fixed prescription. If the candidate is also read directly, replacing the outcomes by survival changes its gap by at most $`4\epsilon`$. The simultaneous binary result uses the corresponding rank exception instead. These estimates allow the rest of the public print to be retained. They do not claim an exact zero mean for a site guess. In particular a zero linear challenge has probability $`2^{-n}`$ on $n$ original positions. In the [auxiliary row-span control](one-direction-of-a-plant-on-the-other-genuine-address-rows.md#a-public-control-that-does-use-the-auxiliary-answers) replacing only auxiliary answers leaves that contribution at full rank. Replacing the **whole** address instead gives zero there. An observation method using inhomogeneous rows, comparing different costs above these caps, or freely examining the original clauses is still outside this argument.

## Checks

* [Local binary check](../experiments/eliminating_the_eight_signed_clauses_over_binary_rows.py), `84e1a8e8c`. Dynamic closure at degree three on all sixteen local templates gave equal row spaces for the actual masked rows and the affine definitions over the old clauses. In the order pins, clamps, extra filler, ordinary pair, collision and positive triple the ranks are $`38,20,23,20,26,30`$. For a bare triple no affine definition of the output follows. All $`512`$ challenge rows at eight old bits passed the simultaneous paid identity on all $`32`$ types, including the solved auxiliary shares.
* [Separate reprints](../experiments/checking_signed_sites_with_two_levels_of_affine_prefixes.py), `b196fa6fc`. With $`9019`$ old positions and runs of $`160`$, both signs gave rank $`128`$ for masked streams and $`77`$ for parity streams. All $`63333`$ masked sites and $`36076`$ paid types gave both values separately over all $`32`$ proposals. The $`326260`$ masked signed clauses left $`69`$ graph clauses and nine weakenings. My first assertion expected just the graph clauses. The additional majority implications were checked against their exact negative pairs. The $`99435`$ parity clauses leave exactly the graph clauses. The running-parity layout also matched the older printer at all $`512`$ masks of its small case.
* [Common-word check](../experiments/checking_the_linked_addresses_on_a_shared_old_block.py), `82806881f`. With $`11035`$ original positions, runs of $`196`$ and $`33299`$ original signed clauses, the paired signed counts were $`398836`$ and $`121611`$ for the two auxiliaries. The joint ranks were $`157`$ and $`106`$. Both sign seeds, both placements relative to the retained prefix and all $`64`$ bit and address pairs passed. This used a selected accumulator in the masked case and a selected paid subset in the parity case. The latter check includes the transpose through both chains.

The two larger checks use the signed early clauses and inspect the raw prefixes symbolically. They test the real early word as well as the restrictions. The full late files for these variants were not materialized. The earlier [full signed check](what-the-old-clauses-still-allow-at-every-measured-address.md) used a different source. Lean 4.19 with trust level zero checks the named identities and counts. Expansion, linking of the orders and the reduction to the full late print above are mathematical arguments. Neither complexity-class direction follows.
