# When two heads can read opposite ends of the signed table

December 17, 2026. BIAS, family 947, r1879.

A pair of read heads can defeat the [single moving cut](the-traffic-between-halves-of-a-planted-address.md#allowing-the-cut-to-depend-on-a-run) by examining the two sides simultaneously. Here is a different old input to the same [public generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), with a bound even for several heads. It uses the total communication theorem in [the planted table comparison](the-traffic-between-halves-of-a-planted-address.md#a-one-block-comparison-that-survives-many-rounds).

Fix $`c=1`$, correction size $h$ and a rational $`0\lt\gamma\lt1/2`$. Write $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$, $`R=2^{\lfloor\gamma k\rfloor}`$. The whole signed list will have $`L=\Theta(m^2/k^5)`$ clauses. Give a reader $p$ read-only heads initially at the start, $S$ state bits, and at most $T$ adjacent moves **in total**. The heads may wait, reverse, read jointly, and choose future movements from all observations. The state includes any accessible clock, control and tape indices, except for the head locations. A fixed-format output can be streamed write-only. The lower bound allows the exterior, all slots' roles, renaming and polarity as free data. In particular the reader can know which two slots contain a pair of coefficients. It has to inspect the slots to see the coefficients.

Achieving the [sufficient constant on every genuine pair](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) requires
```math
              T=\Omega(L),\qquad
              T^2\max\{S+1,pL/R^2\}=\Omega(L^3/p).                 \qquad (1)
```
This holds for a uniform shuffle, averaging the success guarantee over that shuffle, and separately for one prescribed ordering of the family. On the prescribed order two heads suffice for $`T=O(rL)`$ and $`S=O(L/r^2)`$ throughout the dyadic scales $`2\le r\le R`$. At the finest scale they can even get by with just the exterior and small arrays of counters. The positive control uses only the named signed clauses. No lower bound against unit-cost random access follows.

The idea of finding blocks never checked by a pair of heads occurs in [Schweikardt, Theorems 4.3 and 4.6](https://arxiv.org/pdf/0902.1605#page=6) for directed reading heads on multiple streams. Here we charge total motion and estimate inverse polynomial bias on a single shuffled list. The [label symmetry in Magniez and Zur](https://arxiv.org/pdf/2609.10808#page=1) is unavailable. The signed labels and all their algebraic uses may influence the reader. Even the planted target parity must include the actual old product gates.

## An old sign attached to each of two arguments

Use $`B=4096R`$ blocks, $`d=16384kR`$, $`q=\lfloor n/(8B)\rfloor`$. Each block has two one-hot rows of length $q$, using pinned endpoints and the five forbidden triples per integer step of the [previous construction](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md#two-clauses-at-each-address-of-an-old-table). The rows select one cell $i$ out of $`q^2`$. For each cell print two binary strings $`x_i,y_i`$ of length $d$ by using a proper ternary per bit. Simultaneous truth of the two indicators for the cell implies the required bit value of a shared register, either $`X_\ell`$ or $`Y_\ell`$. Equivalently, each clause is the OR of the two negated indicators and the signed register name. Use different registers on different blocks. The chosen cell loads both of its strings and no other cell constrains them.

Compute $`X_\ell Y_\ell`$ on a distinct new name at every position, and form the binary running sums, starting with a copy of the first product. Pin the last sum to one. Use complete gates with the same separated padding as in the [full scan construction](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md). Each block uses $`4q+6+4d`$ positions including four spares. Since $`R^2 k=o(n)`$, the blocks fit. Pin the remaining old positions to zero.

Require exactly one cell on each block to have binary inner product one. This makes the whole old word unique, including every product and prefix. For the lower bound choose the winning cell uniformly and independently per block. At each cell independently draw a uniform pair of strings conditional on the required inner product. Only signs vary with these draws. Retain the full guard, markers, good private core, measurement shares and late generator. The number of table rows is $`2Bdq^2`$. The arity and the number of exterior clauses are $`m k^{O(1)}=o(L/R^2)`$.

## Bins whose contents never meet

Fix a dyadic $r$ between $`128p`$ and $R$. First consider any contiguous partition into $r$ bins each containing at least $`L/(2r)`$ slots. Put $`w=\lfloor L/(4r)\rfloor`$. For each head mark all bins within distance $w$ of its starting location. Renew **that head's** marks after every $w$ moves of the head, centering the new marks at its current location. A renewal and the initial marking introduce at most three bins each. At every time the union of marks contains every readable slot's bin.

Let $`e_u`$ count introductions of bin $u$, counting reintroductions too. Let $`b_u`$ count the other bins that ever occur in the marked union with $u$. Put $`A=p+\lfloor T/w\rfloor`$. Then
```math
                 \sum_u e_u\le 3A,\qquad
                 \sum_u b_u\le 18p A.
```
Charge each new unordered contact to one of its two bins introduced at that time, with at most $`3p`$ partners per introduction. This includes the initial contacts. Counting contacts just when a particular head moves would miss those accumulated while it waits. We can serialize simultaneous moves, sampling only at the prescribed observations.

If $`T\le 10^{-5}rL/p`$, then $`3p\sum_u e_u+3\sum_u b_u\lt r^2`$ for large $k$. Some $u$ has
```math
             3p e_u\lt r,\qquad 3 b_u\lt r.
```
Choose the first such $u$. Take $V$ to be the first $`r/2`$ bins other than $u$ never occurring with it. The choice can depend on the entire run.

For each **fixed** candidate $`u,V`$, give Alice the private slots in $u$, Bob those in $V$, and give both all remaining data. Simulate with Alice whenever the marked union contains $u$, and Bob otherwise. Abort with score zero if it ever contains both $u$ and a member of $V$, or if $u$ is introduced too often. Until then the simulator has all the needed data. The owner changes at most $`2e_u`$ times. Include the state, head positions, renewal centers and movement counters on a change. Both players can score the introduction counts and contact edges on their own simulated stretches, attributing a renewal to the party computing it and checking the new union before serving a read. They exchange the counts and graphs at the end, returning zero unless this is the prescribed choice. A counter for aborting on the next excess introduction can travel with the state. With the whole output also transmitted at the end, **two** trials cost
```math
      O\left(\frac r p (S+p\log L)+r^2+r\log L\right)+o(L)
```
bits, where the separate $`o(L)`$ covers the fixed output format. A malformed or truncated reader is handled by the same public fallback as in the [one-head simulation](the-traffic-between-halves-of-a-planted-address.md#allowing-the-cut-to-depend-on-a-run). There is no free selection of a favorable simulated run.

## Locating the separated products

Call a block usable for $`u,V`$ if **every** cell has at least $`d/(4r)`$ terms with its $X$ slot in $u$ and its $Y$ slot in $V$. The two order laws supply these blocks as follows.

* For a uniform shuffle, give **every** slot an independent bin uniform on the $r$ bins. Use independent uniform orders inside them and concatenate. This gives one uniform shuffle. The chance of violating the bin size condition is at most $`r e^{-L/(8r)}`$, by the binomial tail. For any fixed $`u,V`$ each block is usable with probability at least $`1-q^2 e^{-d/(16r)}`$, since each term in a cell has split probability $`1/(2r)`$. These events are independent over blocks **before** imposing the size test. Give the sizes and ordering as public data and multiply the simulated scores by the size test. Use the bound on the failure probability only once when returning to the original score.
* For the prescribed order, put the exterior first. Follow it by $R$ equal fine bins, numbered from zero. Block $j$ has shift $`j\bmod R`$. Enumerate its product terms by $`i\in[0,R)`$ and one of $`d/R`$ replica indices. At every cell the corresponding left slot goes to fine bin $i$, the right slot to $`i+j\bmod R`$. In each bin order by block, cell, replica and side. The $r$ coarse bins are consecutive groups of $`R/r`$ fine bins, with the first also taking the exterior. For a uniform shift, the mean number of fine indices from $u$ sent into $V$ is $`R/(2r)`$, with maximum $`R/r`$. At least one third of the shifts send at least $`R/(4r)`$ indices there. Since the shifts occur equally often, at least $`B/3`$ entire blocks are usable. This does not assume a random layout.

In either case the test on a usable block still has to recover the true parity contributions of the chosen strings. A test on the two one-hot rows alone would omit most of the measured word.

## Keeping the correct old word in the comparison

Use [the paired Fourier expansion](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md#the-price-of-seeing-the-entire-measurement-print) with the assigned $`u,V`$ indicator inserted. At fixed correction codes, measured characters and offset characters the two trials require the sign of one uniform row $P$ on the whole old word. The row is supplied first, with independent uniform coordinates per block. Each trial avoids all private taps in its reservation. Generate the two measurement draws jointly by filling one row last. This uses no old answer. The score factors can be computed on completing the indicated simulations. Fix the public slot roles and ordering independently of the old signs before sampling this row.

On a block the part of $P$ on the loaded registers, their products and prefixes is exactly
```math
                   \sum_{\ell=1}^d
              (a_\ell X_\ell+b_\ell Y_\ell+c_\ell X_\ell Y_\ell).
```
For $`c_\ell`$ include **all** prefix coefficients at indices at least $`\ell`$ along with the product coefficient. The remaining contribution depends just on the winning cell, its indicator states and constants. In particular the independent indicators' **row coefficients** have not been used to compute these three coefficient arrays.

On each cell of a usable block select $D$ split terms with the same coefficient triple. Take $D$ to be the largest odd integer at most $`d/(32r)`$. This is possible by the eight patterns. The first suitable pattern and positions suffice. Publish all other term values for that cell, and the parities $`s,t`$ of its two selected substrings. At a hypothetical win the hidden inner product is forced to be
```math
                     1+\sum_{\ell\ {\rm outside}} X_\ell Y_\ell .
```
Consequently the three contributions on this set can be evaluated from $`s,t`$ and this value. They determine a sign for every possible winning cell once the exposed terms and indicator coefficients are given. The selection of split terms can use $P$. We must still prove that this disclosure and the two parties' private bits produce the correct law.

## An exact mixture on the real input

For one usable block use the single-plant law of the [communication bound](the-traffic-between-halves-of-a-planted-address.md#a-one-block-comparison-that-survives-many-rounds) on
```math
                            J=q^2(D-3)
```
places, indexed by cells and $`D-3`$ subindices each. For cell $i$ write $`A_i,B_i`$ for the two local strings of $`D-3`$ entries. Their dot product is one exactly at the cell with the plant. The parties do not know that cell.

First simulate a component of the desired distribution. On every cell draw the exposed terms and $`s,t`$ independently uniformly, and write $o$ for the exposed dot product. In dimension $`D-1`$ take the two vectors
```math
                    (A_i,1,0),\qquad(B_i,o+st,1).
```
They are nonzero. Apply a uniform invertible map to the first and its inverse transpose to the second. Use dual bases of the even parity space on $D$ coordinates for the results, and add $`s{\bf1}`$ and $`t{\bf1}`$, respectively. This is local with shared randomness. The all-ones vector has square one since $D$ is odd. The even space is its nondegenerate orthogonal complement. For example, use the first $`D-1`$ vectors $`e_j+e_D`$ and their duals $`e_j+{\bf1}`$. The full cell product, including the exposed terms, is now $`A_i\cdot B_i`$ as required.

The invertible group is transitive on a nonzero vector and a nonzero functional with specified pairing. For pairing one, complete the distinguished vector with a basis of the kernel. For pairing zero, start a basis of the kernel with that vector and append a vector evaluated to one. Thus for each assigned product and fixed exposed values and parities the hidden pair is uniform on the allowed orbit, even given the original private strings. Draw the maps independently over cells. Conditional on the winning cell, all resulting table values are independent between cells in this component.

The component is not the full uniform law. Put $`n'=D-1`$. Each nonzero orbit has at least $`(2^{n'}-1)(2^{n'-1}-1)`$ pairs. The full law at prescribed product on $d$ bits is uniform on $`2^{2d-1}\pm2^{d-1}`$ pairs, by counting first strings. The likelihood ratio of the component to the desired law at one cell is at most
```math
 \frac{2^{2d-1}+2^{d-1}}
      {2^{2(d-D)}\,4(2^{D-1}-1)(2^{D-2}-1)}
 =\frac{1+2^{-d}}{(1-2^{1-D})(1-2^{2-D})}.
```
Since $`D\ge512k-2`$ and $`q\le m`$, the product over all $`q^2`$ cells is below two for large $k$. The winning cell is uniform in both laws. This calculation holds for **every fixed row and usable layout**. Use the component with probability $`1/2`$. With the remaining probability supply both parties the entire block drawn from twice the true law minus the component. This is a probability law. Reveal unusable blocks as well, drawn from the true law. The mixture is a proof device, with unlimited local computation in the communication comparison. It is never supplied to the printed reader. It preserves the exact table law independently of $P$. A small uncharged variation error per tested $`u,V`$ would have to survive exponentially many choices.

## Identical hidden questions even at different shifts

It would be unsafe simply to declare the signed challenges identically distributed. For example, the prescribed ordering gives different blocks different sets of split positions. Here is a reduction to exactly the same question on every retained block.

In the simulated component, sample the public data before drawing the private strings $`A_i,B_i`$. This is possible because the published parities, exposed terms and maps were sampled independently of the private plant. Given these data the sign at each candidate winning cell is specified by the evaluation above. Even conditioning on all the public choices except the row coefficients on the one-hot indicators, the squared sum of the $`q^2`$ signs has expectation $`q^2`$. Distinct cells have different one-hot vectors. No indicator coefficient entered the choice of hidden terms or the probability of using the component.

Except with probability at most $`4/q^2`$, there are at least $`g=\lfloor q^2/4\rfloor`$ cells of each sign. Otherwise reveal the entire block. When there are enough, take the first $g$ cells of each sign and retain the private plant if it lies in this list. This happens with probability $`2g/q^2`$, since in the component the plant is uniform independently of the public choices. On a miss reveal the block. On a hit the remaining cells have independent null inputs that can be drawn publicly. Relabel the hidden cells in order by sign. Both sides know this permutation. Now the question is the same Boolean function on
```math
                  J'=2g(D-3)=\Theta(q^2 d/r)
```
indices in every retained block. The unique common one has positive sign on the first half and negative on the second, regardless of the other bits.

The proof of [the total communication bound](the-traffic-between-halves-of-a-planted-address.md#low-cost-forces-insensitivity-on-a-random-set) applies to this fixed balanced sign list as well. Its only use of random character orthogonality was the expected absolute sum on a uniform set of $H$ places. For the balanced list the second moment is $`H-H(H-1)/(J'-1)\le H`$, by sampling without replacement. Thus for $a$ retained blocks the XOR correlation is below $`2^{-a}`$ at sufficiently small total communication compared with $`aJ'`$, with no round cap.

In the random ordering, before applying the size test, the retention experiments are independent over blocks. The global ranks within bins are sampled afterwards using public coins. In the prescribed ordering at least $`B/3`$ blocks are usable, and the experiments are independent there too. In either case at least $`B/3`$ independent opportunities have retention probability at least $`1/8`$ each for large $k$. Conditional on the retained indices and the public choices, the hidden inputs at those indices are independent with the identical law just proved. The chance of $`a\lt B/64`$ is at most $`e^{-B/192}`$ by the binomial lower tail. For example the mean is at least $`B/24`$, and the threshold is at most three eighths of that mean.

## Price on the true readings

On the event $`a\ge B/64`$, we have $`aJ'=\Omega(L/r)`$. In the two-trial simulation the separate output cost $`m k^{O(1)}`$ is $`o(L/r)`$. Also $`r^2=o(L/r)`$ since $`R^3=o(L)`$. Thus if
```math
             T\le 10^{-5}rL/p,\qquad
             S\le c_1 pL/r^2                                     \qquad (2)
```
with $`c_1`$ sufficiently small, total communication fits the bound. All bits visible on the special slots in $u$ are computable by Alice. All those in $V$ are computable by Bob. This follows from the local invertible maps, including the two appended coordinates per cell. They can compute every other slot publicly. The prescribed path indicator and the actual mask are part of each tested output. Even when the shifts and the geometric marks are known, the protocol never needs the identity of a hidden winner.

For each $`u,V`$, multiply the tested score by the assignment to that choice, also requiring the size test on random bins. Take the real-minus-substituted expectation $`\Delta_{u,V}`$ at fixed old input, wiring and ordered, binned slots, averaging measurement and algorithm coins. The two trials for its square use the **same** such data. The product of the two bounded response factors in [the parent expansion](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md#the-price-of-seeing-the-entire-measurement-print) is an allowed protocol output, with known inactive signs absorbed. The sign of the uniform row on the old solution is exactly the product of the balanced signs on the retained blocks times those known signs. Consequently
```math
 \mathbb E \Delta_{u,V}^2
       \le 2^{2(26k+h+j_0)}\big(e^{-B/192}+2^{-B/64}\big)
```
where $`2^{j_0}`$ bounds the number of physical correction codes and $`j_0=O_h(k)`$. This uses the whole correction table, prefix offsets and copies. The direct test with the proposed address before reading also works, with one empty code. In either case the count of candidate assignments is at most $`r2^r`$. Sum the square roots and, for the uniform order, add at most $`2r e^{-L/(8r)}`$ for the size failure. Since $`B=4096R`$ and $`k=o(R)`$, this gives $`o(m^{-2})`$. The [comparison at the sufficient constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) requires a difference of order $`\sqrt k/m`$ on the averaged signs including all promise failures. This excludes (2).

A reader with $`T\lt L/5`$ cannot reach the second of two coarse bins under the size test. Use $`r=2`$, take that bin as $u$ and the first as $V$, without any trajectory assignment. Bob can simulate the entire reader. All the plant and likelihood arguments still apply and there is no state transfer. This gives the first bound of (1) at all space sizes.

Finally set $`W=\max\{S+1,pL/R^2\}`$ and $`x=\sqrt{pL/W}\le R`$. If $`x=O(p)`$, the first bound implies $`T=\Omega(xL/p)`$. Otherwise, reducing $`c_1`$ below one, take the largest dyadic $`r\le\sqrt{c_1}x`$. When $`x\ge256p/\sqrt{c_1}`$ this has $`r\ge128p`$, meets the state inequality in (2), and forces $`T=\Omega(xL/p)`$ too. This proves (1).

## Two heads that actually find the two words

Use the prescribed bin order. At the start of the exterior put, in block and term order, the defining ternary of each product, namely $`\neg X_\ell\lor\neg Y_\ell\lor C_\ell`$ with $`C_\ell`$ the product. This specifies an order of ordinary input clauses only. Within-clause literal permutations and consistent name renamings and flips are arbitrary. The standard arity and list length suffice to parse the layout. Indeed the number of table clauses $`2Bdq^2`$ equals a constant times $`2^{2k}/k^5`$ with relative error $`o(1)`$, since $`d/B=4k`$. Consecutive lengths have ratio tending to four. Try $k$ up to a constant times the bit length of $L$ and require the table count to be within, say, one tenth of $L$ from below. The correct large size is unique, and the remaining prefix is the exterior. A length-counting pass and a rewind are allowed.

Save the exterior and make a pass over the table. The role of each slot is known from its rank in the specified order. Its common name with the corresponding header clause is precisely the operand. The table forces a one if its literal is opposite to the header literal, and zero otherwise. The other two names give the signed active indicators by negation. Recover the name for a row index by intersecting these pairs as the other index varies. Store their signed lists, using only $`O(Bq\log L)`$ bits. The reader can now decode a visited table bit without the unsigned name map.

Consider the $`r^2`$ ordered pairs of coarse bins. For each pair read the left slots in the first whose right mates are in the second, then the right mates. Every bin contains $`R/r`$ fine bins. For each ordered pair of fine bins exactly $`B/R`$ blocks have the corresponding shift. Thus a coarse pair needs only $`Bdq^2/r^2`$ bits for the left entries. Index them by their known ranks, using enumeration locally if necessary. This works also when both coarse bins coincide.

For each block, maintain the XOR of the binary cell indices on terms with product one, and a parity count. The count is odd and the XOR equals the winning cell because every other cell contributes an even number of ones. These accumulators fit in $`O(B\log L)`$ bits. The first head stays at the current first bin, rescanning it as needed. The second visits the full sequence of second bins for that first bin. A rewind between sequences costs $`O(L)`$. This costs $`O(rL)`$ total moves, including the first head's rescans. Total state is $`O(L/r^2)`$, including the saved exterior. At $`r=R`$ two synchronized heads can instead visit each ordered fine pair in step, reading the two relevant slots at matching block, cell and replica offsets. They can skip the other shifts. This saves the bitmap at this endpoint.

Rescan to load the registers for the computed winning cells. Verify the one-hot choices, product and prefix gates. Use the [ordinary signed completion](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md#a-one-pass-control-without-a-chart) on the saved exterior, trying both signs of each name for the guard and branching on a remaining array cell. In these trials require the already read old indicators and registers. A complete pair solving the exterior with these readings can be checked against the whole table by one final pass, since the table uses only those readings. Output a separating coordinate. Reject malformed structure or an overflow to a fair parity under fixed polynomial caps on name counts, memory, moves, local time and random bits. On this prescribed family the reader succeeds with certainty. Even a unit-cost random access reader can pair the slots directly without these sweeps. The control makes no claim to the same upper bound under a hidden uniform shuffle.

## Checks

The [direct replay](../experiments/splitting_the_old_product_across_moving_heads.py) enumerates all 20,160 invertible four-dimensional maps. It checks the dual orbit and 108,000 constant-pattern readings. At $`d=D=5`$ the largest density ratios at cell products zero and one are $`44/35`$ and $`124/105`$. A four-cell block allows component mass at most $`4501875/10562816`$, strictly below one half. Thus even the component probability used in the proof needs its size hypothesis. The replay checks 48 head schedules and 1,078 coarse choices for the shifts. One permanently parked introduction can meet all 63 other bins in a separate control.

With `--print` the reduced signed compiler uses 120 old positions and 496 old rows. At four shifts the two-head comparison reads winning cells $`0,0,2,2`$ in the prescribed order. Both physical words are recovered and checked on all 2,242,291 clauses with 552,240 names. The harness takes the correct guard and padding trial and fixes the small address. These tests do not simulate the growing likelihood bound. [Three Lean steps](../lean/UnvisitedBinPairsOfTheSignedTable.lean) for the bin choice, prefix coefficients and shared pattern passed Lean 4.19 at trust zero with only standard axioms. The orbital argument, communication reduction and asymptotic comparison are handwritten.
