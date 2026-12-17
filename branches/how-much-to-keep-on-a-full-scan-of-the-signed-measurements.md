# How much to keep on a full scan of the signed measurements

December 17, 2026. BIAS, family 947, r1879.

On a subfamily of the [public print](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$, the space price of the [sufficient constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) in any fixed number of sequential passes is **linear in the number of clauses, in bits**. Take $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$, fixed correction size $h$, and write $L$ for the number of signed proper ternaries. Here
```math
                       L=\Theta_h(n^3/k^2).
```
The lower bound holds even for **one uniform shuffle of the entire print**, repeated identically across the passes. The upper bound takes one pass in any order and separates the two words with certainty. There is no supplied old solution or measured value.

Every clause can be read on every pass. Within each of the two intervals of the random split below, the lower bound even allows arbitrary local computations on that whole interval and all the non-table data. Information passed between intervals must be charged. This changes the [omission test](which-clauses-can-stay-unread-in-one-shuffled-address.md), the [read cap on shifted bits](revisiting-signs-while-choosing-a-cut-on-the-real-pair.md) and the [division into old and exterior](charging-the-information-revealed-before-the-printed-parity-is-chosen.md). The division here runs **through the old clauses**. It does not restrict a general randomized polynomial time reader.

## Two clauses at each address of an old table

Take $`B=\lceil C_h k\rceil`$ independent blocks, $`q=\lfloor n/(12B)\rfloor`$ and $`N=q^3`$. A sufficiently large constant $`C_h`$ will be fixed below. At the $N$ triples of one block, draw bit pairs $`(A_i,B_i)`$. At one uniformly chosen triple $u$ put $`11`$. Elsewhere independently draw $`00,10,01`$ with probabilities $`1/2,1/4,1/4`$.

Use the [three one-hot rows](which-clauses-can-stay-unread-in-one-shuffled-address.md#two-sources-and-an-exterior) called $`X,Y,Z`$, of length $q$ each. Each row has $`q+1`$ state bits with endpoints pinned to zero and one. For each step impose previous state plus indicator equals next state over the integers by forbidding the five bad triples. Include an equal copy $`Z'`$ and two further rows $`D,D'`$ pinned to zero. Use four spare pinned bits per block with the same cyclic padding as in that construction. Each padded equality occupies a separate scope. This takes $`9q+7`$ old names per block. Pin the unused old positions to zero.

At triple $`i=(a,b,j)`$ print two negative clauses forbidding simultaneous truth of
```math
\begin{array}{lll}
 X_a,&Y_b,& Z_j\ \text{if }A_i=0,\quad D_j\ \text{otherwise},\\[0pt]
 X_a,&Y_b,& Z'_j\ \text{if }B_i=0,\quad D'_j\ \text{otherwise}.
\end{array}
```
They are distinct even when both bits are equal. The chosen indicators must point to a common one. Conversely $u$ fixes all old values of this block, including the states. Write $`w(u)`$ for that word. These words are distinct and do not depend on the other table entries.

Choose the same separated scopes and padding as in the [dense layout](which-clauses-can-stay-unread-in-one-shuffled-address.md#repairing-the-dense-slice), apart from the indicated old scopes. Use first-block spares where global padding is required. Keep the whole source, guard, good private core, $`t=26k`$ measured sums with all their chains, field relations, protected gates and aliases. The exterior of the tables has $`m k^{O(1)}`$ names and clauses. In particular it has no constraint containing three table names, meaning names from $`X,Y,Z,Z',D,D'`$. The two clauses per entry occupy fixed slots before shuffling. All exterior slots and their data are generated independently of the table bits. In particular an alias of an old position is independent of the number of old clauses mentioning it. Sign and rename independently. The lower bound may even fix these choices and reveal them. Use the full late law in the [two scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), counting all draws before imposing the promises.

## One parity after a split

First imagine a set of $J$ possible plants in a block. Other public metadata specify the set and all encodings $`w(i)`$ independently of the choice in the set. The plant is uniform in the set and the other pairs there have the null law above. Give Alice one bit and Bob the other at each of these entries, in either orientation fixed by the metadata. Give both parties an independent uniform binary row $P$ on the block names. The desired output is
```math
                            P\cdot w(u).
```
A protocol communicating at most $H$ bits in a binary protocol tree has absolute sign correlation at most
```math
              J^{-1/2}+12\sqrt{(H+1)/J}.                         \qquad (1)
```
Here and below a protocol tree can have different actions at different transcripts. A fixed schedule with shorter messages can use padding or one extra bit per message to encode length. The protocol runs with the same cap on unpromised data.

To see (1), fix independent protocol coins and append the answer bit to the transcript $T$. Draw all $J$ pairs from the null law first. At each index an independent fair direction selects one side to get a fair bit, the other a zero. Denote these auxiliary directions by $D$. They are **not** revealed to the protocol. Entropies in bits give
```math
 \sum_i I(T;\text{pair}_i\mid D,P)\le H(T\mid D,P)\le H+1
```
by conditional independence. The public metadata are fixed throughout.

Fix $`i,P,D_{-i}`$ and override that entry by $`00,01,10,11`$, respectively. Let $`a,b,c,d`$ be the four vectors of square roots of transcript probabilities. The remaining inputs are now independent between parties. The transcript rectangles give $`ad=bc`$ entrywise, including for the appended answer. This is the [cut-and-paste lemma of Bar-Yossef, Jayram, Kumar and Sivakumar, Lemma 6.3](https://users-cs.au.dk/gerth/madalgo/old-madalgo.au.dk/img/SumSchoo2007_Lecture%20slides/Bibliography/p11_Bar_Yossef_JCSS_04.pdf). Mixing out the other directions before this argument can destroy the identity.

Write $`U=\|a-b\|_2^2+\|a-c\|_2^2`$. Equal norms and the rectangle identity give $`\|d-a\|_2^2=\|b-c\|_2^2\le2U`$. For any sign on the transcript, the squared change in its mean between $`11`$ and the fair mixture of $`00,01`$ is at most $`18U`$. Indeed comparing laws with root vectors $`x,y`$ costs at most $`2\|x-y\|_2`$ by Cauchy. Combine the change to $`00`$ with half the change from there to $`01`$ and use $`(s+t)^2\le 2s^2+2t^2`$. The other direction interchanges $`b,c`$. [FullSignedScan.replaced](../lean/FullSignedScan.lean) checks this step.

Each squared distance in $U$ is at most $`4\ln 2`$ times the information in $T$ about the corresponding fair bit. Compare each of its two laws to their mixture, using the squared triangle bound and
```math
                \|\sqrt p-\sqrt q\|_2^2\le D_{\rm KL}(p\Vert q)
```
in natural units, which follows from $`-\ln v\ge 1-v`$ at $`v=\sqrt{q/p}`$. Averaging over directions and rows and summing over entries thus costs at most $`8(\ln 2)(H+1)`$ for the sum of expected $U$. Replacing one uniformly selected null entry by $`11`$ changes signed success by at most the second term of (1) by Cauchy. In the null experiment $u$ is independent of the inputs. The expected absolute mean of its signs over the set is at most $`J^{-1/2}`$ by orthogonality of the distinct characters in $P$. This proves (1). The result allows arbitrary bounded real outputs via a randomized sign with that mean.

## A common uniform ordering

Give every slot, including all exterior slots, an independent fair color. Concatenate independently uniform orders in color zero and color one. The result is uniform by exchangeability. Give Alice the first interval and Bob the second. Reveal the colors and ranks of all slots. The cut need not be half the length.

Call an entry split if its two slots have different colors. In each block let $J$ count split entries. Keep the block active if $`J\ge N/4`$ and its plant is split. This has probability at least $`1/4`$, since the unconditional probability of a split plant is $`1/2`$ and the excluded colors contribute at most $`1/4`$. Reveal all inactive blocks and the unsplit entries of every active block. The players may use those reveals in the simulation.

Conditional on the set of active blocks, their block inputs are independent and identically distributed. In each active block the color law is tilted by
```math
                      (J/N){\bf1}_{J\ge N/4}
```
before normalization, as pointed out by the supervisor. Conditioning just on many split slots is incorrect. Given colors, the plant is uniform among the $J$ split entries. At each other split entry the two bits in left-to-right order have the symmetric null law. The unsplit entries have a public independent null draw conditional on colors. Include the block colors and common row in **both** inputs of the single-block problem. Global order within each color can be sampled by public coins after these colors are known. Hence revealing the final ranks requires no change to this product input distribution.

Let $R$ be any fixed number of communication rounds. For a sufficiently small constant $`\alpha_R\gt0`$, (1) bounds single-block success by $`1/2+\alpha_R/2`$ with $`c_R N`$ bits per message, taking $`c_R\gt0`$ small enough. This holds uniformly in the conditioned colors. Extend the desired bit arbitrarily outside the promise. Apply [Yu, Strong XOR Lemma for Communication with Bounded Rounds, Theorem 2](https://arxiv.org/pdf/2208.11152#page=4) to the common active law with $a$ active blocks. In the theorem's notation we can choose $`\alpha_R\lt R^{-cR}`$, $`\alpha_R\le1/2`$, and the two per-message caps exceed $`2c\log(R/\alpha_R)`$ for large $N$. Thus for $`a\ge B/8`$ the XOR of the answers has absolute correlation at most
```math
 \alpha_R^{2^{-12}a}
 \quad\text{at per-message cost at most}\quad
                 2^{-8}R^{-1} a\lfloor c_R N\rfloor.               \qquad (2)
```
A sign reversal gives the other side of the absolute bound. Independent random coins can be fixed for the success comparison. Inactive contributions are known and can flip the answer for free. The probability of $`a\lt B/8`$ is at most $`e^{-B/32}`$ by the binomial lower tail. It follows that at sufficiently small per-message cost $`\epsilon_R BN`$ the absolute XOR correlation on the original draw is at most
```math
                \eta_B=e^{-B/32}+2^{-B/32768}.                    \qquad (3)
```
The exponent here is independent of $R$. The allowed cost coefficient is not. An XOR lemma retaining only constant error would not justify the next step.

## The price of seeing the entire measurement print

Let $F$ record the old formula and its chosen ordering of all slots, including their orientations and renaming. Keep the wiring positions fixed while drawing the coefficients. At fixed $F$ write $`\Delta(F)`$ for the mean actual score minus the mean substituted score, averaging the early and late random choices and algorithm coins. We also allow a bounded direct score that sees the proposed $t$-bit vector even before scanning. For that test, substitute a uniform vector as the proposal.

A reader doing $p$ full sequential passes with $S$ bits of persistent state gives an alternating protocol with a fixed $`R=2p+2`$ rounds. Simulate the two intervals in order with the same permutation every time. At each transfer send the entire state. Include every channel across the boundary, such as tape positions or stopping data, in that state. Independent coins may be supplied for free. A write-only output in the prescribed format can be retained separately in $`m k^{O(1)}=o(L)`$ bits, even for the whole dense mask. A correction table has constant length for fixed $h$. Two simulations in parallel require at most $`2S+o(L)`$ bits per message. A bounded sign answer can be recorded by one more bit. Extraneous write tapes subsequently available as memory would change this model. Impose the state cap even on unpromised inputs by truncation before exceeding it.

Here is why that protocol applies when the measured vector is **generated from the plant**. Let $W$ concatenate all the block words. Constant padding can be absorbed into the affine terms. For a fixed physical correction code $e$, including its support and Boolean table, reserve one private measurement chain per measured bit as in the [actual physical comparison](when-the-printed-address-reader-combines-overlapping-views.md#every-physical-correction-and-the-actual-cut). Choose it from the $`s+2`$ chains avoiding every tapped private position and copy. Do this before imposing any condition on the output. Expose the coefficients of the other chains. Then the measured vector is
```math
                          Z=G W+c
```
with independent uniform entries in $G$ from the reserved chains. Here the affine column $c$ can be fixed separately. The occurrence slots and counts are fixed even on a zero coefficient.

For candidate $z$, replace each reserved answer so that the measured vector equals $z$. A tapped old position or unreserved private prefix is affine in $W$. A tapped intermediate sum of the measurements has the same form plus possibly the corresponding bit of $z$, since the reserved answer can be replaced by that bit plus the other summands. All these offsets together are $`b_e(W)=H_e W+d_e`$ of length at most $h$, with $`H_e,d_e`$ independent of $G$. This includes the copies. The true guard, private core and markers are fixed. All later dependencies on the old computation go through $z$. The change of the whole physical word can be evaluated from the public data and $z$, because all common old values cancel from the parity.

Run the algorithm on the actual clauses and retain its chosen mask. For guessed offsets $v$ write $`f_e(z,v)`$ for the resulting bounded score with a factor zero unless the algorithm chooses $e$. This includes the distinctness test and both tapped readings. The two parties can compute it on their simulated print without $W$, using the public computation and the output of the scan. In the direct test use just one empty code and supply $z$ to the algorithm. Write $`\chi_r(x)=(-1)^{r\cdot x}`$. At any fixed draw the difference between actual and fresh for this code equals
```math
 \sum_{\alpha\ne 0,\ \lambda}
 \mathbb E_{z,v}\!\left[f_e(z,v)\chi_\alpha(z+c)\chi_\lambda(v+d_e)\right]
                  \chi_{\alpha G+\lambda H_e}(W).                 \qquad (4)
```
The indices are binary rows of lengths $t$ and $`\dim v`$, respectively. Both guessed vectors are uniform and independent. The identity is Fourier inversion of the two equality tests, subtracting the zero measured character. At the true point the replacements agree with the actual reading. All algorithm choices stay inside $`f_e`$, including any dependence on the reserved rows or guesses.

To bound even $`\mathbb E_F|\Delta(F)|`$, square the conditional mean first. Take two independent draws at **the same old input and ordering**, summing (4) for each. For each pair of terms the test row is
```math
 P=\alpha_1G_1+\lambda_1 H_{e_1}+\alpha_2G_2+\lambda_2 H_{e_2}.
```
It is uniform on all block coordinates. More precisely, in the protocol for (3) start with its independent common rows $P$ on the active blocks and sample the rest independently. Generate the two coefficient tables conditioned on this equation by filling one row of $`G_1`$ last where $`\alpha_1`$ is one. Generate the individual reserved coefficients by subtracting the fixed contributions. All other random draws can use public coins. This reproduces the original law after averaging over $P$. The product of the two bracketed scores, estimated by sampling the guesses, is a bounded protocol output. Known inactive signs are included locally. No orientation depending on the whole old input has been supplied.

If there are at most $`2^{j_0}`$ codes then $`j_0=O_h(k)`$ by counting the physical variables and tables. Whenever $`2S+o(L)\le \epsilon_R BN`$, (3) and (4) give
```math
       \mathbb E_F|\Delta(F)|\le
       \sqrt{\mathbb E_F\Delta(F)^2}
       \le 2^{t+h+j_0}\sqrt{\eta_B}.                              \qquad (5)
```
Choose $`C_h`$ large enough for this to be $`o(m^{-2})`$. In the direct test one can beat any fixed inverse power by increasing $`C_h`$.

At the sufficient constant the [actual comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) would instead give a mean actual sign at most $`-2p_* B_{1,h}\sqrt{k}/m+O_h(m^{-4})`$ and substituted mean at least $`-A_4\sqrt{k}/m`$, with $`2p_* B_{1,h}-A_4`$ bounded below by a positive constant. This remains true for success averaged over the uniform permutation at every promised instance. The failure charges include the unpromised draws. This contradicts (5) and proves the linear lower bound for each fixed $p$. It prices **bits in a state**, using a per-message bound. The corresponding total over $R$ messages can be $R$ times the per-message cap.

If a fixed number of fresh independent shuffles are supplied instead, there is a related lower bound after changing $`C_h`$ to depend on $p$ as well. Color slots separately for every pass. Keep entries with one slot always on the left and the other always on the right. This has probability $`\rho=2\cdot 4^{-p}`$. Require $`J\ge\rho N/2`$ among these entries and the plant among them. Active probability is at least $`\rho/2`$, and the law is again tilted by $`J/N`$ on that range. Everything else can be public. Use $`a\ge \rho B/4`$, the binomial tail $`e^{-\rho B/16}`$, and (1) at $`J\ge \rho N/2`$. Each retained entry has the same local ownership at every pass, as needed for the simulation.

## A one-pass control without a chart

These particular unique inputs are easy once enough information is retained. The following reader gets the arity $M$ of the full print and the signed ternaries in **any** order. It reconstructs the table and verifies both complete words.

1. Count occurrences by name. Retain literally any clause having a name whose running count including this clause is at most $`M^{3/2}`$. This costs $`O(M^{5/2}\log M)=o(L)`$ bits by charging that occurrence. All remaining clauses must be table clauses since the whole exterior has fewer than $`M^{3/2}`$ rows. Join their three names in a component and store the set of signed triples of each component of size $v$ in $`8v^3`$ bits using local indices. Merge and reindex by scanning these bitmaps when components join. Components remain inside blocks and contain at most $`6q`$ names. Their total size is at most $`6Bq`$, so even during merging the cost is $`O(Bq^3)`$. No table duplicate is lost. One can scan this representation repeatedly using local counters. There is no need to decode a list with a separate global index for every table row.

2. Recover scopes with exactly five distinct rows. Only the one-hot steps have this multiplicity, by the separated exterior layout. Each has three allowed patterns, with exactly one literal at its minority value in each pattern. In original coordinates the minority literals are previous state, indicator and negated next state. An internal state belongs to two such scopes. An endpoint belongs to one and is pinned by a four-row unit scope. Thus the names appearing in one step and without a pin are precisely the indicators, with their active values known. The step scopes group into chains by shared states.

3. Recognize equal or complemented copies of the indicators from four-row padded binary equalities, translating signs back to their indicator literals. On clauses of singleton scope made of three indicators or these copies, collect the forbidden active triples. Only table entries with a zero bit contribute. Dummy entries have a pinned third name. No other singleton scope in this layout relates three such indicator names. The union of both tables after identification forbids every triple except the unique plant per block. At $`q\ge2`$ the co-occurrence graph has all cross pairs and gives the three groups in each block. The unique missing triple is found by enumeration, using the bitmaps or rescans of the saved representation.

4. Impose these one-hot readings. The pinned first states propagate every step. As in the [actual completion check](which-clauses-can-stay-unread-in-one-shuffled-address.md#reading-the-holes), resolve sign-paired padding, try the guard values by looping over all signed names, propagate the common computation and branch on one unsettled array cell in both directions. The true guard trial gives two full solutions. Verify distinctness and every saved clause on each, then choose a coordinate where they differ. The verifier can also scan the representation repeatedly. No trial is trusted without verification.

Fixed polynomial caps on the loops and an absolute multiple of the clause count in bits for the bitmaps suffice. For instance $`8(6q)^3 B`$ is at most $`864L`$. Decline on overflow, inappropriate scopes or a failed verification, using a fair fallback on failure. Check the arity against the clause count before allocating arithmetic tables on malformed data. Thus the construction uses polynomial time and coins also outside the family. An unrestricted reader already has enough resources for this control. In particular (5) gives no class separation.

## Checks

The [finite replay](../experiments/crossing_a_unique_triple_in_a_full_scan_of_the_signed_print.py) counts 3,072 color and input draws on three entries. Given a split plant, the split counts one through three occur with masses $`1/4,1/2,1/4`$. All 192 tests conditioned on the private directions obey rectangle pasting. Six of the 24 tests mixing out the directions break it. A two-draw identity with a data-dependent choice between offsets agrees at all eight words, including seven nonzero squares.

The old-only replay reconstructs all signed rows on four sizes through 14,355 rows and all 117 indicator values at the largest size. It lowers the frequency threshold on those small lists, allowing local spares as well as table names in a component. Its Python containers also hold verification copies of the data. These are functional checks of the encoding. With `--print` the full reduced compiler, using five measured bits, tests the detector directly on 552,240 names and 2,243,055 renamed signed rows. It recovers 36 indicators. The harness takes the right guard and padding trial, leaving 14 cells and recovering both checked satisfying assignments. This finite control fixes the measurement constants to select a legal address. The probability proof uses the random measurements. The Lean declaration was checked with Lean 4.19 at trust zero with only the standard three axioms. The information, XOR transfer and asymptotic storage arguments remain handwritten.
