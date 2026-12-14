# Overlapping parity exclusions on the physical XOR path

On the connected unsigned 24-copy XOR path, put its $k$ edge parities in any even cyclic order. Each of the two alternating matchings imposes the table $`\{00,01,10\}`$ on its pairs. The full microscopic distribution conditioned on both matchings has an exact expected-polynomial-time sampler at every original fixed strength and every private-letter order. The unnormalized mass, observation likelihood and each specified full atom have deterministic relative approximations in polynomial time in printed length and inverse accuracy. Using either exact single-round draw as a rejection proposal for the joint law has exponentially large relative second moment at fixed strengths.

The construction also applies to bounded-arity overlapping tables that all accept the all-even word. It suffices that every free parity shares a table with at most eight other parities, or more generally that the weighted neighborhood bound below holds at fixed maximum degree. This includes homogeneous sparse linear systems of growing rank, nullity and grid width. With supplied parity pins one can use their values and even on every free edge as the default if it passes all tables. For the exclusion problem, incompatible pins are detected by a pinned adjacent pair of ones. All individual output bits and all physical parents can remain free.

For example, index the path parities by edges of an $s$ by $s$ square grid and require even degree at each vertex. Each parity has at most six table neighbors. There are $k=2s(s-1)$ parity coordinates, rank $s^2-1$ and nullity $(s-1)^2$, by the incidence matrix of a connected graph. The construction samples the full physical conditional on these grid cycle spaces in every physical order.

## Transfer with exposed physical marks

Fix the selectors, the relevant parents and the left colors at opened spacers in the positive physical expansion. At edge $e$ let $`v_e(0),v_e(1)`$ be the two unnormalized entries obtained by the original 24-copy parity recursion with these marks. A pin zeros the disallowed entry. One cycle link excludes just a consecutive pair of ones, so the remaining syndrome sum is
```math
     \mathop{\mathrm{tr}}\nolimits\prod_{e\text{ in cycle order}}
      \begin{pmatrix}v_e(0)&v_e(1)\\v_e(0)&0\end{pmatrix}.
```
Fixing the first bit and iterating the row vector computes it exactly, including intervals cut by pins. The edge factors can depend on actual open-spacer colors and on both physical parents. This transfer evaluates the conditional contraction at those data. Integrating the marks and parents requires retaining the dependence they induce on the parities. [Marked edge tables](observing-the-parity-of-the-physical-xor-outputs.md#summing-the-marked-physical-table) · [Binary reference transfer](two-rounds-of-observations-on-the-physical-xor-path.md#binary-tables-in-both-rounds)

## Adding odd edge parities to the physical expansion

In homogeneous phase $b$ a free edge has probability $`s_b`$ of odd parity, independently over edges. Its odds $`r_b=s_b/(1-s_b)`$ are at most $`2^{-89}`$. Let $z^0$ denote the default syndrome, including any supplied pins. Introduce an extra vertex $`v_e`$ for each free edge. Its occupation switches that edge from even to odd and has rate $`r_b`$. Give the expanded phase the reference mass of the one specified word $z^0$. A set $I$ of occupied extra vertices gives the syndrome $z^I$ and changes this empty mass by the exact factor $`r_b^{|I|}`$. This step keeps the phase-dependent reference weights, including those of pinned odd edges. [Reference syndrome law](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

Start with the fixed-syndrome host for selector changes and opened spacers. It already joins groups that read the same free physical parent. Join $`v_e`$ to every selector and every incident spacer in the work zone of edge $e$. Also join the free vertices sharing any observation table. On the exclusion cycle these last joins are simply its links.

For a connected occupied component $C$, write $`I_C`$ for its odd vertices and $`P_C`$ for its physical marks. Give it weight
```math
  r_b^{|I_C|}\,{\bf1}\{z^{I_C}\text{ satisfies the tables}\}
                       \,w_b(P_C\mid z^{I_C}).
```
Here $`w_b`$ is the original marked coefficient divided by its fixed-syndrome empty mass, including the spacer powers. It is one for no physical marks. Use its direct marked contraction even when $`P_C`$ alone is disconnected. Set the weight to zero when the changed selectors of $C$ exceed half the physical selectors.

To see the factorization, expose all occupied sites of any configuration assigned to its canonical majority phase. A table having no occupied free edge sees the allowed default. All occupied edges in any other table belong to one component. Its entries in that component's test therefore agree with the full word. A normalized local work coefficient reads a parity only when its edge zone is touched. If that parity is odd, its vertex has joined the component. At untouched edges the homogeneous parity factor integrates independently of the parents. Distinct components consequently have disjoint marked work and independent free parent variables in the reference. Multiplying the displayed weights recovers the complete marked coefficient at precisely that syndrome. Every canonical support satisfies all component caps. This argument also covers an implication table that forbids an odd edge next to an even one.

For $D$ changed selectors and $T$ opened spacers the pointwise fixed-syndrome bound is $`w_b(P_C\mid z^{I_C})\le\lambda^{|D|}\theta^{|T|}`$ under the cap. Thus the component weight is bounded by the product of its site rates. The fixed-syndrome physical host has maximum closed-neighborhood rate below $1/64$. A physical selector directly touches at most one output block, and a spacer at most two. Its new rate sum is at most $`1/64+2r_b`$. An extra vertex has closed-neighborhood rate at most
```math
        120\lambda+1008a\theta+(\Delta+1)r_b ,
```
where $a$ is the repetition count and $`\Delta`$ is its number of other free table neighbors. In the original compiler $`\lambda\le2^{-96}`$ and $`a\theta<1/(700\cdot1024)`$. Both bounds are strictly below $1/8$ for $`\Delta\le8`$, including $`\Delta=2`$ on the cycle. The same estimates hold on induced subgraphs. [Original physical incidence and insertion constants](observing-the-parity-of-the-physical-xor-outputs.md#summing-the-marked-physical-table)

## Generating and scoring the full configuration

On a proposed component, first test its tables. Its odd-site odds are already paid by the site rates. Use the fixed-syndrome physical birth test on $`P_C`$ at $`z^{I_C}`$ for the remaining thinning probability. The pointwise selector cost applies to the entire set under its cap. Generating the touched parents and parity-conditioned work groups, then checking the opened colors, takes expected polynomial bit time even for a large component. Direct coefficient evaluation costs $`\exp(O(|C|))\mathop{\mathrm{poly}}\nolimits(L)`$ for printed length $L$. These are the two operations required by the weighted insertion recursion and exact gas sampler. [Coefficient evaluation and exact gas draws](physical-xor-tables-with-the-parents-supplied.md#exact-draws-within-one-chart)

Run the two-phase vacancy race with the default-syndrome prefactors and sample the auxiliary gas in the winning phase. Reject a noncanonical selector majority and repeat the phase choice. At each fixed allowed $I$, the total excess relative to its own empty term is bounded by $`2^N\lambda^{N/2}(1+\theta)^M<2^{-N}`$ for $N$ selectors and $M$ spacers. This follows by summing the product-rate bounds over the noncanonical supports. All allowed $I$ with empty physical marks occur in the auxiliary gas, so summing the estimate over $I$ bounds the rejected fraction even when the number of allowed syndromes is exponential. The odd vertices of the accepted gas now have the exact physical syndrome law. Use a fresh full microscopic draw conditional on that complete syndrome. Every original parent, selector, gate, reward and color then has its required joint law.

For relative mass, sum the two gas enclosures times their actual prefactors and include the canonical correction. At requested error below $`4\,2^{-N}`$, enumerating syndrome and Boolean words with a three-color transfer costs $`\exp(O(N))\mathop{\mathrm{poly}}\nolimits(L)`$ at fixed strengths, polynomial in inverse accuracy in this regime. Dividing by the base mass gives the evidence likelihood. A compatible full atom has its original integer weight divided by the constrained mass. This yields a sampler of full relative second moment one even when the reference transfer has only a coarse guarantee on the uncorrected log likelihood. The general guarded SAT readout includes odd-right-hand-side checks that the all-even word violates.

## Rejection between the two rounds

Freeze all microscopic variables except the individual outputs. Each remaining output has conditional odds between $1/B$ and $B$ with $`B=(342/341)^{9a}`$. The outputs on different edges are independent at this exterior. Either value of each 24-output parity has probability at least $`\beta=[1-((B-1)/(B+1))^{24}]/2>0`$ at every fixed strength. [Literal exterior odds](conditioning-the-physical-xor-path-on-coupled-parities.md#the-conditional-output-law)

After imposing the first matching the different pairs remain conditionally independent. Within any one pair, the chance that a specified endpoint is odd is at least $`\beta^2`$, by retaining the word with that endpoint odd and the other even and dividing by a probability at most one. Contract the first matching into $k/2$ blocks. Of the second matching's links, choose $`\lfloor k/4\rfloor`$ joining disjoint pairs of these blocks. Each fails with probability at least $`\beta^4`$, independently at the frozen exterior. Integrating the posterior exterior preserves the bound
```math
                  \Pr(B_2\mid B_1)\le(1-\beta^4)^{\lfloor k/4\rfloor}.
```
The same holds in reverse. For target $`\pi(\cdot\mid B_1\cap B_2)`$ and proposal $`\pi(\cdot\mid B_1)`$, the relative second moment is exactly $`1/\Pr(B_2\mid B_1)`$. Its exponential growth coexists with the exact joint sampler above.

## Finite verification

Run `python3 -B experiments/check_zero_valid_physical_parity_tables.py`. The checks exhaust 192 pinned transfer problems, verify 64 sequential-rejection bounds and compare eight marked six-edge contractions against literal syndrome enumeration. The permuted six-edge path has 144 physical output names and 10,112 vertices in the enlarged host. On a dispersed three-edge miniature, 160 component products agree with independently summed fixed-syndrome marks, including 36 positive products with multiple components. Eight physical counts, three full draws and 24 microscopic atom scores exercise the correction and the pinned cases. The short-repetition miniature uses an explicit unary factor $`2^{-32}`$ per odd edge to put its marker rates in range. The all-size theorem uses the original unsigned odds with unit multiplier. [Sampler and printed entry point](../experiments/sampling_zero_valid_physical_parity_tables.py) · [Reproducible checks](../experiments/check_zero_valid_physical_parity_tables.py)
