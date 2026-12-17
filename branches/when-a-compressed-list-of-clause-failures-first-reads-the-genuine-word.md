# When a compressed list of clause failures first reads the genuine word

BIAS, r1878, December 17, 2026. I tested whether keeping the parities of **all** the counts after random linear restrictions can compensate for many false survivors. The restriction may depend on the actual measured rows. There is a sharp example. Discard one more residual dimension than the threshold below and every answer agrees across a family of different unique solutions. At the threshold, trials at **just address zero** recover the correct measured address with high probability.

This is a restriction on access to some signed clauses. The unrestricted algorithm receives those signs and can solve these examples directly. No conclusion about the unrestricted gap follows.

## What is supplied and what is charged

Use $`c=1`$ in the [genuine signed printer](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), with $`m=2^k`$, old arity $`n=\lfloor m/k^3\rfloor`$ and $`t=26k`$ measured bits. Arbitrary fixed signing and shuffling are allowed. Let $Q$ be the aggregate uniform binary matrix, with a constant column included. On the old part distinguish the input bits from the helpers uniquely computed from them. Here the reader is given their layout, and the following operation on that particular division into inputs and helpers.

* Fill every old definition correctly for every input. Let $Y$ be the vector of **individual clause violations**. On this graph of the definitions it has $M$ potentially nonzero coordinates. All other entries, including unused copies of padded short clauses, are zero. The count includes wrong inputs. It is reduced modulo two.
* Impose any binary affine conditions of joint rank at most $q$ on these $M$ coordinates. Also impose $j$ binary affine conditions on all the old bits including the helpers. Return the parity of the number of inputs passing. The entire histogram modulo two is allowed. Binary affine weights on the replies, or arbitrary Boolean functions of the $j$ readings, follow by adding cells. The genuine address trial $`Q(1,W)=z`$ on the completed old word $W$ costs $`j=t`$.
* The reader can choose any number of these questions adaptively. It gets all public data, including the layout and ordered signs, except for one polarity at each of $p$ specified clauses. Write $`\theta`$ for the vector of these polarities before transport. Later we allow direct inspection of almost all of them too. It does not get a list of the surviving inputs or the unique solution.

For integers $`L\ge2`$ and $`d\ge1`$ the construction has

```math
          N=2Ld\quad\text{input bits},\qquad M=(2L-1)d.
```

For every $`j\ge1`$ all the replies are independent of $`\theta`$ if

```math
                       q+L(j-1)\lt M .                              \qquad (1)
```

With $`j=0`$ the replies agree for all $q$. This is exact agreement of functions of the query, before any probabilities are taken. With $`j=t`$ and $`d\ge t`$, at equality in (1) a polynomial number of queries suffice to recover **all** $t$ measured bits, except on a set of aggregate matrices of probability less than $`2^{t-d}`$. The queries actually used at equality have polynomial-time implementations on these signed inputs with the layout. No result here requires polynomial-time evaluation for every dense compression.

For example take $L$ of order $`\sqrt{n/t}`$ and $d$ of order $`n/L`$ so that $N$ is a small fixed fraction of $n$. This fits even with the extra readout specified below. The first successful rank is $`N-O(\sqrt{Nt})`$, although there are already independent quadratic pivots at $`N/2`$.

The [small odd-support method](recovering-a-genuine-address-from-small-odd-syndrome-support.md) and the [test of its first accessible layer](how-the-clause-encoding-changes-the-first-accessible-parity.md) also use binary counts. Here we do not attempt to find a small affine cover of the odd support. The difference between two settings is summed after passing to the entire residual cube on the one part where they disagree. The coefficient calculation uses the ordinary binary case of [Li, Pang and Yuan, Corollary 3.5](https://arxiv.org/pdf/2610.35739#page=6). We include the argument. The [earlier occurrence comparison](one-uniform-occurrence-check-paired-with-a-genuine-reading.md) grants integer counts on a different projection. Modulo two is essential here.

## A proper formula with full quadratic pivots

On each of $d$ disjoint blocks take input bits $`a_1,b_1,\ldots,a_L,b_L`$. Require all the following residuals to be zero, with addition in the binary field.

```math
 \begin{aligned}
       y_1 &=a_1 b_1+a_1+a_2,\\[0pt]
       y_i &=a_i b_i+a_{i+1}\quad(2\le i\le L),\qquad a_{L+1}=a_1,\\[0pt]
       u_i &=1+b_1 b_i\quad(2\le i\le L).
 \end{aligned}                                                         \qquad (2)
```

Each block has $L$ independent product pairs covering all its inputs in the first $L$ rows. Across the blocks the product of these $`N/2`$ residuals has a full monomial with coefficient one. All terms choosing a lower part miss a variable, hence sum to zero. In particular this first layer is actually present.

Call $`b_1`$ the output bit of a block, and let $C$ be the AND of all $d$ output bits. Force three distinct spare positions to zero. Compute all products in (2), the sum $`a_1b_1+a_1`$ and each final $`y_i`$ with fresh positions and deterministic gates. For a binary gate one may forbid the four wrong triples. Require $`y_i=0`$ for $`1\le i\le L`$ and $`b_1b_i=1`$ for $`2\le i\le L`$. Expand short clauses by all signs on distinct spares, excluding the name being tested. Exactly one of the four clauses for each requirement can fail on the graph, the one padded by two positive zero bits. Its failure bit is the corresponding residual in (2). Compute $C$ by successive ANDs.

Add $p$ bits $`w_\nu=C\theta_\nu`$. Use $`C\vee\neg w_\nu`$ padded as above, and the single signed clause

```math
                   \neg C\ \vee\ w_\nu^{[\theta_\nu]}\ \vee\ z_0 ,
```

where $`z_0`$ is a pinned zero and the indicated literal is positive for $`\theta_\nu=1`$, negative otherwise. Both requirements always hold when the definition is filled correctly. Only the sign of this occurrence varies. Extra deterministic computations of the $`w_\nu`$ are allowed. Unused positions are pinned to zero. Every helper in these computations is included among the old bits available to the queries. Transport by a common signed permutation of the variables and common ordering of the clauses preserves the description.

All solutions have $`C=1`$ since $`u_2=0`$ forces $`b_1=1`$ on every block. On this slice each residual vector has **one preimage**, including the wrong settings. The inverse in each block is

```math
         b_1=1,\qquad b_i=1+u_i\ (i\ge2),\qquad a_2=y_1,\qquad
         a_{i+1}=y_i+(1+u_i)a_i\ (2\le i\le L).
```

In particular at residual zero all $`a_i`$ are zero, all $`b_i`$ are one and $`w=\theta`$. There is exactly one old word. On the slice every block position is a polynomial of degree at most $L$ in the residuals. The only monomial of degree $L$ that can appear in this block is

```math
                          m_*= y_1 u_2\cdots u_L .
```

It occurs exactly in $`a_1`$, the product $`a_1b_1`$ and the product $`a_L b_L`$. The first sum gate cancels it. The computations on the $`w_\nu`$ become constants, possibly different for different $`\theta`$.

### Why the whole transcript agrees

Outside the slice the error vector and the entire completed assignment are independent of $`\theta`$, because $`w=0`$ and the sign-bearing clauses are always satisfied. In a difference of two counts this part cancels. On the slice the $M$ residuals are free. An affine reading of old positions becomes a polynomial of degree at most $L$ whose **only** dependence on $`\theta`$ is its constant term, while the indicator of the residual conditions has degree at most $q$. Inconsistent conditions cost nothing, and independent ones suffice. In the difference of two products of the $j$ old-bit indicators the term using the same variable parts in all factors cancels. Every remaining term has degree at most $`L(j-1)`$. A polynomial of degree below $M$ sums to zero on this cube since every monomial omits a bit. This proves (1), including the empty and dependent queries. Induction over the reply history allows arbitrary adaptivity and dependence on the challenge rows.

The statement includes tests of the two physical readings at the actual computed address. As in the [fixed-answer lift](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md#what-the-identity-may-use), keep the outer guard, markers and private variables at zero. At each computed answer both completions have exactly the old losses, even away from an old solution. For a proposed answer $z$ use its $t$ tests first. Every further affine test on the entire ordered pair is affine in the old positions on that branch, since early prefixes are affine and all late computations apart from copies are then fixed. Thus charge $`j=t+j'`$ for $`j'`$ extra affine tests. One may sum the replies over $z$ to remove the address condition. These tests still use parities of counts. Restricting a free physical search to the exact gate definitions is part of the chosen method.

## What changes at equality

For $`1\le j\le d+1`$, omit precisely the variables of $`m_*`$ in each of $`j-1`$ distinct blocks from the residual check, fixing every retained coordinate to zero. Ask for the joint parity at $`w_\nu=1`$ and $`a_1=1`$ on these blocks. There is no contribution from $`C=0`$. On $`C=1`$ the sum over free coordinates is the coefficient of the product of the omitted monomials, namely $`\theta_\nu`$. This prices the first change in (1) exactly. At $`j=1`$ no residual coordinate can be omitted.

### Using only the fixed measured rows

One need not choose a favorable test bit. Write $`X_\theta`$ for the true extended old word with leading one and $`Z_\theta=QX_\theta`$. On $`C=1`$ the address as a function of the free residuals is

```math
                     Z_\theta + H(Y),\qquad H(0)=0,
```

where $H$ is independent of $`\theta`$. Write $`D_i\in\mathbb F_2^t`$ for the vector coefficient of $`m_*`$ from block $i$. It is the XOR of the three corresponding measurement columns listed after (2). The $`D_i`$ are independent uniform vectors since the triples are disjoint. With probability at least $`1-(2^t-1)2^{-d}`$ they span, by testing every nonzero linear combination of the rows. Test the rank, giving a fair guess on failure. No conditioning on passing other public checks is used.

On success take $t$ independent columns. For each one, say $`D_b`$, choose the other $`t-1`$ as the blocks whose $`m_*`$ coordinates are omitted. Again pin every retained coordinate to zero. Ask for the parity of those trials with measured address **zero**. Add in the binary field the answer computed with all the hidden signs set to zero under exactly the same measurements. The $`C=0`$ contributions cancel. On the active part the sum is over $`L(t-1)`$ free coordinates. In the difference of the two address-zero indicators

```math
       \prod_{j=1}^{t}(1+H_j(Y)+(Z_\theta)_j)\space
                +\prod_{j=1}^{t}(1+H_j(Y)+(Z_0)_j)
```

only the terms with one changed constant and $`t-1`$ factors of degree $L$ can cover those coordinates. Each factor at that degree contributes one entire $`m_*`$ from a block. All $`t-1`$ blocks must occur once each. The surviving sum is the determinant with columns $`Z_\theta+Z_0`$ and all the chosen $`D_i`$ other than $`D_b`$, since the determinant signs agree in characteristic two. It is the coefficient of $`D_b`$ in $`Z_\theta+Z_0`$. This recovers the true measured answer with $t$ parity replies. It does not require all the syndrome histograms.

**Cost including the inactive part.** Evaluate the zero-sign calibration by a dynamic program. Within a block keep the initial $`a_1,b_1`$, the current $`a_i`$ and the running address. Choose $`b_i`$ when needed and $`a_{i+1}`$ on each step except the closing step, which reuses $`a_1`$. Check pinned $`y_i,u_i`$ immediately. Charge the columns of $`a_i,b_i`$, their product, the sum gate if present, $`y_i`$ and the product defining $`u_i`$ as those bits are produced. Keep the running AND across blocks and charge each added intermediate once. At the end charge the columns of all computations on $w$, which is determined by this AND and the chosen signs. Include the constant column once. Keep multiplicities modulo two. This uses $`O(2^t)`$ states with a constant number of choices and polynomial work per state and step. Since $`2^t=m^{26}`$, the calibration is polynomial. So are the actual queries in this implementation when all signs are given. The restricted interface supplies the reply without exposing the individual signs to the reader.

On this family, comparing the proposed address to the returned one has expected true minus independent-uniform score at least $`(1-2^{-t})(1-2^{t-d})`$ for the zero-one equality test with equal fallback scores. For the physical sampler, a correct address gives the two endpoints from the public late circuit and hence a differing array bit. Their outer computations need only the address, as the outer guard is off. On malformed data one can enforce the displayed caps and return a fixed cut. This is a high-probability acquisition on the uniform generator. With all signs supplied, the direct evaluation at the true input works regardless of rank.

## How the missed dimension affects the actual signed comparison

It is important that the replies in (1) give no sign information even if combined with **some** direct inspections. Otherwise access to one appropriate sign might already give the address preference. Here is an actual comparison allowing all but $s$ of the hidden occurrences to be inspected in an adaptive order, for $s$ a sufficiently large multiple of $k$. The test uses the readout idea of [the adaptive inspections result](what-one-observation-of-the-measured-signs-costs-after-adaptive-reading.md#mixing-every-possible-set-of-unread-bits), `1f97ae48e`. That work already charges direct sign reads and even allows information from a separate store. We need only its first two linear compression steps and the argument for pricing correlations on each remaining subcube. We add exact parity replies on the actual failed clauses and use a quadratic readout to obtain a common comparison for all the adaptive cuts.

Take $`p=\lfloor\gamma n\rfloor`$ for a sufficiently small absolute $`\gamma\gt0`$, and $`s=8192(h+1)k`$. Keep the $p$ positions $`w_\nu`$. Use a binary linear map on them, of output length $`r=O(sk)`$, with every $s$ columns independent. Compute it in $`O(p)`$ XOR gates as follows.

* In each of six independent tables hash the indices to $`\lceil\sqrt p\rceil`$ buckets, taking the XOR in each bucket. A fixed dependency of size $`j\le s`$ has even $j$ and its indices must pair within each table. The probability is at most $`(j/\sqrt p)^{3j}`$, by a union bound over pairings. Summing over at most $`p^j`$ sets at each $j$ gives $`o(1)`$.
* After such tables, a random projection of the buckets to $`r=\lceil 3s\log_2 p\rceil`$ bits misses some independence requirement with probability at most $`p^s2^s2^{-r}`$, by checking the nonzero sums in each set. The cost is $`O(r\sqrt p)`$ more gates.

Fix successful maps. Add every pair product of distinct projected coordinates, costing $`O(r^2)`$ more positions. They fit with the earlier blocks and padding. Repeated inputs in a linear combination can be canceled before computing it. Pin empty sums, and use fresh copies when needed. These choices need only exist for the negative example. The positive reader uses the supplied circuit. No cost of finding a successful map is assumed away in a general algorithm.

At the true assignment the only old dependence on $`\theta`$ is now of degree at most two. The raw measurements are still uniform on every old position including the separate products. Fixing any $`p-s`$ signs leaves a subcube in which the linear image of the remaining $s$ coordinates has rank $s$. For every nonzero address mask $v$ the binary polar of $`v\cdot Z_\theta`$ on those free bits is a uniform alternating matrix, because pair products span all alternating forms and restriction to an injective subspace is onto. This polar is independent of the values at fixed indices. Its probability of rank below $`s/8`$ is at most

```math
                2^{s^2/4-s(s-1)/2},
```

by factoring low ranks through $`s/8`$ coordinates. With probability tending to one every such rank is at least $`s/8`$ simultaneously over the at most $`p^s2^t`$ choices. Fix such early data for the physical comparison.

### Every leaf, with the actual correction bits

For a deterministic reader, granting its tape, the replies (1) do not refine the partition at all. Pad to exactly $`p-s`$ distinct inspections. The leaves are coordinate subcubes even if the requested sites depend on all earlier replies. Analyze a uniform $`\theta`$ in a leaf. The address is within $`2^t 2^{-s/16}`$ in total variation of uniform. Indeed a quadratic sign of polar rank $R$ has absolute mean at most $`2^{-R/2}`$, by squaring and summing its derivatives, then use character inversion.

There is a little more to check for corrections. At a fixed proposed address, separate off any tapped bits determined by that address and the late circuit. The remaining common early bits are functions $`F(\theta)`$ with at most $h$ entries, quadratic in the free signs. In the actual evaluation one may always use their genuine prefix formulas. The bits fixed directly by the address can be included with the late part. Aliases and signed copies obey the same rule.

For a mask $u$ on $F$, mark any $v$ on the address for which $`u\cdot F+v\cdot Z_\theta`$ has polar rank below $`128k`$. The marked pairs lie on the graph of a linear map $`u\mapsto T^\top u`$. To see this, take a basis of the marked first components and their partners. If any other marked pair disagrees with the resulting linear combinations, adding at most $`h+1`$ marked pairs gives a nonzero pure address mask with rank at most $`(h+1)128k\lt s/8`$. This is impossible. Extend to the remaining first components by linearity.

Consequently every character on $`(F+TZ_\theta,Z_\theta)`$ involving a nonzero address mask has magnitude at most $`2^{-64k}`$ in mean. By inversion the joint law differs in total variation by at most $`2^{t+h-64k}`$ from its first marginal times a uniform address. This gives a mixture of affine prescriptions $`F=f+Tz`$ when applying the [simultaneous cut estimate](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#the-simultaneous-cut-estimate). There are at most $`2^{h(t+1)}`$ extra prescriptions per correction support, all specified before choosing the late data. The extra union factor is polynomial in $m$ and fits the cited $`2^{O_h(k^4)}`$ union at moment order $`2k^4`$. There is **no union over leaves**. For each possible law chosen at a leaf it suffices to average the simultaneous estimates for the individual affine prescriptions. Ordinary parity on all common bits cancels.

Choose common late data passing the public checks, using the [normalization on surviving addresses](when-one-parity-law-has-to-serve-all-the-surviving-addresses.md#one-fixed-law-of-addresses). The proportion of addresses with distinct hits and nonzero endpoints is bounded below by a constant. Thus this event has probability bounded below in every leaf. Multiplying the separation test by its indicator and normalizing changes the above total variation error by only a constant factor. On averaging over $`\theta`$ conditioned on these legal addresses and over the tape, **every reader of this type** has actual separation at most

```math
                          \tfrac12+C_h\sqrt{k}/m .                     \qquad (3)
```

Each included pair satisfies all the clauses of its own signed input. In particular no such reader obtains the larger guarantee on all of them. The top-column rank event also holds simultaneously with the chosen early properties when $`d-t`$ grows. On the same inputs, the equality-rank queries then give success one.


### The signed score with the independent substitution

Now use the [address score](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), without conditioning the generator on any of its checks. Write $D$ for the other public coins and layout. Freeze the tape of the score separately. A bounded $`g(Q,D,z)`$ can use (1) and $`p-s`$ inspected occurrences for each proposed $z$. It sees no additional true readings. The score may have a different sign of advantage on each old formula. For a fresh independent uniform $Z$, define

```math
     \Delta_\theta=\mathbb E[g(Q,D,Z_\theta)-g(Q,D,Z)],
         \qquad f(\theta)=\mathrm{sgn}(\Delta_\theta).
```

Here $f$ is fixed before sampling the fresh rows. Put $`\epsilon=2^{-s/64}`$. Then

```math
           \mathbb E_\theta|\Delta_\theta|
                \le 2^t(\epsilon+2^{-\Omega(s^2)}) .                    \qquad (4)
```

For this comparison the average on the left is uniform on all old settings. Taking $`s=8192(h+1)k^2`$ in the same construction makes (4) smaller than every inverse polynomial. This larger choice still has $`r^2=o(n)`$ and preserves all the construction and estimates above.

For completeness apply the [heavy-parity argument](what-one-observation-of-the-measured-signs-costs-after-adaptive-reading.md#the-price-of-a-heavy-parity) to this quadratic readout. On any fixed subcube with $s$ free coordinates consider quadratic signs with absolute correlation above $`\epsilon`$ against the restriction of $f$. Choose a maximal list whose pairwise polar differences have rank at least $`s/8`$. Their pairwise correlations have magnitude at most $`2^{-s/16}=\epsilon^4`$. Orienting each toward $f$ and applying Cauchy to the sum gives $`(a\epsilon)^2\le a+a^2\epsilon^4`$ for list length $a$, hence $`a\le2/\epsilon^2`$. Every other such sign has polar within rank less than $`s/8`$ of one of these. Thus for any fixed nonzero $v$, the probability over $Q$ that $`(-1)^{v\cdot Z_\theta}`$ has absolute correlation above $`\epsilon`$ on this subcube is at most

```math
                (2/\epsilon^2)\,2^{s^2/4-s(s-1)/2}.
```

For each fixed $`\theta`$ take a union over at most $`p^s`$ subcubes **through it** and all nonzero $v$. This costs at most $`2^{-\Omega(s^2)}`$ in total probability. Averaging over $`\theta`$ bounds the expected fraction of points in offending leaves, even with the inspection tree selected using the measurement. This is why the count of all possible trees is irrelevant.

For fixed public coins and each $z$ use the tree for that proposal. Its score is constant in each leaf. Expand the signed difference as

```math
 \mathbb E_\theta|\Delta_\theta|
    =2^{-t}\sum_z\sum_{v\ne0}
          (-1)^{v\cdot z}\mathbb E[f(\theta)g(Q,D,z)(-1)^{v\cdot Z_\theta}] .
```

This follows by expanding the indicator $`Z_\theta=z`$ and removing its constant term. Average first over a leaf, then over the tree's points with their uniform weights, and finally over the public and private coins. The preceding correlation and exceptional fraction prove (4). This controls opposite signs after averaging the generator. A pointwise absolute difference for a single draw would give no such conclusion.

## Checks and scope

The [exact replay](../experiments/measuring_the_first_projection_that_reads_a_switched_word.py) and [Lean summation lemmas](../lean/WhenAnAffineRestrictionFirstSeesTheSwitchedBit.lean) are in `51ae4acdd`. Lean 4.19, trust zero, checked `shiftProduct` and `sameAnswers` with the standard axioms. They prove the loss of one factor and the cancellation by a free bit, given the stated bounds on the factors. The encoding, rank, cut and probability arguments above are handwritten.

* For $`(L,d)=(2,2),(3,1),(4,1),(5,1)`$ the check formed all assignments under each sign, comparing actual failed clauses with (2). The vector of all binary first moments changes in exactly the same position on every individual residual fiber. Pairing fibers across every nonzero missing direction gave respectively $`4032,992,16256,261632`$ equalities. The state computation agreed with direct enumeration on 25 measurement and pin choices per sign in each case.
* At $`(2,2)`$ the 128 dense trials with two additional readings and at most three residual checks gave equal full histograms. The chosen four checks changed all four cells. In larger examples the triples of input count, residual count and retained rank were $`(42,35,23)`$, $`(144,135,95)`$ and $`(1386,1353,1227)`$. The returned addresses were $`6,32,76`$.
* On the reduced printer use $`(L,d,p,t)=(2,6,7,5)`$ and every product of two distinct switched bits directly. There are 96 old names. Search the seeds beginning at 1878 for independent spanning columns, coverage of all addresses and an isolated change of the first address bit between settings zero and one. Seed 1928 gives columns $`26,18,3,23,30,8`$. At rank nine the 600 all-address histogram comparisons agree, omitting the top coordinates in each choice of four blocks and then one further check, for four signed changes each. At rank ten the zero-address trials recovered the true address for **all 128** settings.
* With `--full`, common signing and shuffling leave one changed occurrence at flattened zero-based offset $`12611050`$, from $`672850`$ to $`-672850`$. Both words for each of the two settings satisfy all $`5790388`$ clauses on $`1404828`$ positions. The genuine addresses are 12 and 13, giving opposite verdicts one and zero for the same diagonal parity. Direct substitution gives 16 successes out of 32 on both. The number of settings giving an address ranges from one to seven. Assuming equal multiplicities here would be wrong. The fresh comparison uses independent uniform addresses.

The seed selection is just a finite control. In the growing theorem the error bound for the rank test is over the original uniform rows. The analysis gives a threshold for this restricted use of random restrictions on a specific graph of definitions. Giving the reader all the signed clauses defeats the negative example immediately. The outstanding operation is a signed gain for arbitrary unique old formulas, with every query actually implemented on the supplied input.
