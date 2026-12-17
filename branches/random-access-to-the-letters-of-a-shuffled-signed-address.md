# Random access to the letters of a shuffled signed address

December 17, 2026. BIAS, family 947, r1879.

Give the reader a jump to **any** numbered signed clause for one probe. Repeated probes cost one each. The reader sees the arity and length, and can choose its next index after arbitrary computation on what it kept. There is a single uniform permutation of all clauses. No location map is supplied.

For $`c=1`$, fixed correction size $h$, put $`m=2^k`$ and $`n=\lfloor m/k^3\rfloor`$. Consider the [sufficient constant on every genuine pair](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) of the [printed family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), even averaging success over this permutation. Let $T$ cap the number of probes on prints with $`L=\Theta(n^3)`$ clauses. On each execution charge at most $`TS`$ bits **in total** in the states at the probes. Here a state includes all retained data and control, including tape positions and external storage that can be read later. Probe number and independent coins can be supplied freely. A fixed-format mask and correction can be streamed write-only. Use the same caps even off promise, truncating with a fixed output if necessary. Time and space counters on polynomial runs cost $`O(k)`$ bits. The worst case over lengths here can for example use $`n^3/100\le L\le 2n^3`$ for large $k$.

Writing $`s_0=\max(S,k^2)`$, a necessary worst-case budget is
```math
             T=\Omega_h\!\left(n^3\left(1+\log^+(n/s_0)\right)\right).
                                                                  \qquad (1)
```
Here logs are binary and $`\log^+ x=\max(0,\log x)`$. In particular $`S\le n^{1-\epsilon}`$, for any fixed $`\epsilon\gt0`$, requires $`\Omega_{\epsilon,h}(L\log m)`$ probes on some such inputs. A cap of $S$ bits at every step implies the stated cumulative cap. The average in the latter is over the probe budget on **each** path. There is no expectation over coins in the cap. The sign separation below is against the true pair with all old clauses present.

The [moving-head bound](when-two-heads-can-read-opposite-ends-of-the-signed-table.md) charges distance. Its cyclic example can be read with direct jumps to the partners. The [earlier free-movement bound](which-clauses-can-stay-unread-in-one-shuffled-address.md) concerns how many clauses can stay entirely unread. It supplies the linear term of (1) on its dense slice, including when $`n/s_0`$ is bounded. Here a reader may inspect every clause repeatedly and move in arbitrary order. The restriction is on what information survives.

## Stronger small-space test

Fix an integer $`u\ge16`$ and set
```math
  D=2^u,\quad s_0D^{96}\le n,\quad
  J=D^4,\quad d=\lfloor n/D^{68}\rfloor,\quad
  K=D^{32},\quad a=\lfloor d/D\rfloor.
```
We will rule out $`T\le uL/512`$ on a subfamily of length $`L=\Theta(n^3)`$. This gives (1) by taking $`u=\lfloor(\log(n/s_0))/96\rfloor`$ whenever it is at least 16. The subfamily may depend on the proposed budget.

For this test we even allow the reader all generator data independent of the letter values and placement, including the name map, polarities and all measurement coefficients. It gets no slot locations from these data. Fix the slot template before drawing the letters and coefficients. Place the slots by one independent uniform shuffle. A template specifies the role of a coefficient slot before its XOR or padded copy is chosen. Use a fixed ordering of the three literals from each clause alone, or independent within-clause coins.

We also allow the reader a transcript of up to $S$ bits of total communication with two helpers. The first sees the placement and the old instance, including the letters. The second sees the placement and all generator data excluding the letters, including the fresh measurements. The two data sets on either side of this division are independent given placement and fixed design. Neither helper gets the actual measured answer as initial data. Helpers may know the common transcript. The reader still has to receive information on placement through paid traffic or probes. Count every request, reply, choice of speaker, timing signal and address in the communication, including any earlier summary. Equivalently use a public binary protocol in which the next speaker is fixed by the transcript, with no extra signal. The reader may consult that transcript again. For any fixed transcript, helper consistency is the product of a test on the first helper's initial data and one on the second's. The reader must also produce its prescribed part of that transcript. This strengthening only applies for $`s_0 D^{96}\le n`$. With $n$ bits a helper could simply give the old word.

## One slot per letter

Choose a bipartite graph on two sides of $d$ vertices each, with at most $`128dD^2`$ edges, such that every two subsets of size at least $`\lceil a/2\rceil`$ on opposite sides have an edge. To see existence take $`128dD^2`$ independent uniform edges and remove duplicates. A fixed pair of sets misses all with probability at most $`\exp(-8d)`$ since $`a\ge d/(2D)`$. Fewer than or equal to $`4^d`$ pairs have to be covered. Fix any successful graph before generating the input. The worst-case argument does not require an efficient graph search.

Give each vertex an independent uniform letter in $`[K]`$. On the old positions do the following.

* Use four zero spares with [cyclic pin padding](which-clauses-can-stay-unread-in-one-shuffled-address.md#two-sources-and-an-exterior). At each vertex put $K$ indicator names and $`K+1`$ state names. Pin the endpoint states to zero and one. At each step forbid the five bad triples for the integer equation “previous state plus indicator equals next state.”
* Add **one** ternary per vertex, the positive indicator for its letter together with the last two zero spares, all positive. This is the only printed slot depending on this letter. Its location in the shuffle is independent of the letter. The step constraints make all indicators and states unique.
* For each edge put one output name for every pair of indicators at its endpoints. Impose their AND by forbidding the four bad triples on the two operands and the output. The graph needs at most $`128dD^2K^2\le128n/D^2`$ output names. Together with the vertex rows this leaves at least half the old names unused. Pin the unused names to zero and include the all-negative clause on every triple of those names.

These are distinct proper clauses on exactly $n$ old positions. The old word $W$ is unique. The dense zero filler sets the total length and carries no information about the letters. Keep the same separated scopes as in the [full scan](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md#two-clauses-at-each-address-of-an-old-table), with the full guard, private core, markers, measurement chains, field relations, protected gates and copies. The number of extra clauses and names is $`m k^{O(1)}`$. None of their clauses repeats the letter pin. Copying a name does not duplicate the clauses on that name. All their physical slots are independent of the letters before evaluating a word.

The utility of the ANDs is that a uniform row $P$ on the old positions gives
```math
       (-1)^{P\cdot W}
          = b\prod_i b_i(x_i)\prod_j c_j(y_j)
                \prod_{ij\in E} R_{ij}(x_i,y_j),                 \qquad (2)
```
where $`x,y`$ are the two lists of letters, $`b,b_i,c_j`$ are signs, and $E$ is the edge set. The $K$-by-$K$ tables $`R_{ij}`$ have jointly independent uniform signs, one per output name. The state names cause only single-letter factors. The row can be known in full to the reader.

## What the rectangle method buys

For randomized sequential decision problems with adaptive probes, use [Beame, Saks, Sun and Vee, JACM 50 (2003), Lemma 2.2](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=8) for the decomposition by boundary states, [Lemma 4.2](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=12) for the rectangle property and [Lemma 4.3](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=13) for the random split idea. This time-space comparison changed the test from a geometric split of the tape to a split of the intervals of a run. The large-alphabet regime is important. The desired letters occupy only $`2d`$ of $L$ physical clauses. The target is a fresh row on a dependent, uniquely completed word. We need an additive error much smaller than an inverse polynomial, even if the actions depend on the row. Here are the quantitative steps for those differences.

Use two calls on the same old input and placement, each with the stated budgets. They may have independent generator data. The reason for two calls is to bound the square of a signed mean. In this section one may also use a single call. Include at most $`O_h(k)`$ extra bits at each probe for a score evaluator described below. Fix all program coins. Set
```math
        w=\lfloor L/J\rfloor,\qquad
        B=\lceil s_0D^6\rceil,\qquad r=uJ/64 .
```
We use $r$ as an upper bound on the total number of segments in the two calls, padding with empty segments if needed.

### Short segments with small boundary states

Partition the probe numbers of each call into consecutive windows of length $`\lfloor w/2\rfloor`$. In each full window mark the first probe at which the entering state of the reader has length at most $B$. Use the cumulative cap. The number of probes with longer states in the entire call is at most $`TS/B\le uL/(512D^6)`$, strictly less than the length of one window. A halt may be padded by empty probes and an idle state. Do not mark a last partial window.

Start a new segment just before each marked probe. Include the initial and final segments. Each has length at most $w$, and the two calls together have at most $`2(T/\lfloor w/2\rfloor+1)\le r`$ segments for large $k$. The initial computation starts from public data. All other starts can be specified by time, state, evaluator and transcript, including any offsets into the coins. The test “first small state in the window” is local. The preceding segment checks every earlier entering state in that window and the state it delivers. Thus guessed boundaries can be tested without a global condition on the history. The cap itself is a hypothesis on runs, never an added selection of successful paths.

### Hidden order

Except on an event of probability $`\exp(-\Omega(d/J))`$, every segment in these calls touches at most $`16d/J`$ distinct letter slots. To prove it fix all values, public data and coins **before the permutation**. Test one starting time, one small state and one possible helper transcript. Substitute the guessed replies, without requiring the helpers to have made them. The next new slot seen in the segment is uniform among the remaining slots, treating each slot as distinguishable for this argument. This follows by exposing the permutation only at that segment's fresh probes. A revisit repeats a recorded answer. Complete the list of fresh probes to length $w$ arbitrarily if necessary. The segment can be simulated with a timeout on inconsistent states.

For $`j=\lfloor16d/J\rfloor+1`$, the chance to see at least $j$ of the $`2d`$ letters is at most
```math
          {2d\choose j}(w/L)^j\le (\mathrm e/8)^j .
```
Sum over both calls, all times, all possible entering states and transcripts, at cost $`2^{O_h(B+k)}`$. We have $`d/J\ge s_0D^{24}/2`$. In particular for sufficiently large $k$ the information charge is absorbed. One can count at most $`B+1`$ bits for the variable-length state, $`S+1`$ for the transcript and $`O_h(k)`$ for the other fields. No estimate on the replies conditional on an actual index history, a choice of state or a stopping event is needed. The two calls need not see different orders.

### Choosing the split without an uncharged selection

Color each segment red or blue independently. For now fix a true run satisfying the hit bound. Let $U$ be the left letters no red segment touches, and $V$ the right letters no blue segment touches. A letter touched in $j$ segments has probability $`2^{-j}`$ to be missed by the specified color. The total number of letter-segment incidences is at most $`16rd/J=ud/4`$. By convexity, both expected counts are at least $`dD^{-1/4}`$. Changing one color affects either count by at most $`16d/J`$. The sum of the squares of these bounds is at most $`4ud^2/J`$. By the bounded differences inequality the probability either count falls below half its stated expectation lower bound is at most
```math
                        2\exp(-D^{7/2}/(8u))\lt1 .
```
Thus there exists a coloring giving at least $`3d/D`$ on both sides. We need much more than a constant probability of finding a good split. Also, selecting a successful coloring with knowledge of the whole run could itself reveal the desired sign.

Draw $`q=16(r+k^2)D^2`$ vertex indices independently with replacement on **each** side, independently of the runs. In the proof record the incidence with every segment of each sampled vertex, using $`2qr`$ bits. For each coloring this determines empirical fractions estimating $`|U|/d,|V|/d`$. Conditional on the actual run, with failure probability at most
```math
                  4\cdot 2^r\exp(-q/(2D^2))
                        \le 4\exp(-8k^2)
```
all those estimates are accurate to $`1/(2D)`$, by Hoeffding and a union bound. Use the first coloring with both estimates at least $`2/D`$. If none exists, or if either true count for that coloring is below $a$, set the contribution to zero. The total absolute error is at most
```math
              \exp(-\Omega(d/J))+4\exp(-8k^2).                     \qquad (3)
```
Importantly the proof implements **only** those two tests. It does not also discard every run with too many hits in a segment or a poor sample estimate. Those events only bound the chance the two tests fail.

Record the first $a$ indices of $U$ and of $V$ in the public vertex orders, as sets $`I,H`$. Apart from these two sets, the cost in bits of the complete record is at most $a$ for large $k$. Indeed it is bounded by
```math
        r(B+1+O_h(k))+2(S+1)+2qr+O(r).
```
The terms for lengths, times, evaluating the score and locating the reader in the transcript fit in the indicated overhead. Here $`a\ge s_0 D^{27}/4`$, $`r\le D^5`$, $`B\le2s_0D^6`$, $`q\le 32 s_0 D^7`$. The $`O_h(k)`$ cost is at most $`s_0`$ eventually. Random sample indices are independent coins fixed for the analysis.

### The two legs and the fixed weight

Fix the placement, the sample indices, the complete record including $`I,H`$, all letters outside $`I,H`$, and the two generator draws. Let $`x_I,y_H`$ vary. Each red segment can be checked without $`x_I`$. Start at the claimed configuration, enforce the transcript and boundary checks, and reject **before reading** any slot in $I$. The full observation history, including revisits and the sampled incidence tests, is otherwise determined by $`y_H`$. Each blue segment can be checked without $`y_H`$. This is the adaptive invariance in [unchanged](../lean/MissedLettersOnASignedShuffle.lean). To verify that $I$ is exactly the first $a$ missing left letters, the red segments collectively check that every earlier left index not listed was touched. Blue segments do the same for $H$. The chosen coloring is determined by the recorded sample incidences. All reader tests therefore factor as a function of $`x_I`$ times one of $`y_H`$. The boundary conditions concatenate the actual deterministic path. Each retained execution has just one record.

The first helper's prescribed transcript actions may give an arbitrary joint indicator $`A(x_I,y_H)`$. It is fixed **before averaging over the fresh row**, since placement, transcripts, outside letters and coins were fixed. The second helper's actions are a constant in the two letter lists. For a bounded score emitted at the end one can keep its value on the leg of the final segment. A streaming score can use a small evaluator, storing its answer at the final boundary. In either case, after absorbing the local factors of (2) and all edges incident to any fixed letter, the correlation for a fixed record uses a matrix
```math
 N(x_I,y_H)= A(x_I,y_H)
       \prod_{\substack{ij\in E\\ i\in I,\ j\in H}} R_{ij}(x_i,y_j).
```
To avoid relying on any independence of the legs from the row, let them be arbitrary functions bounded by one in absolute value, chosen after seeing **all** tables. No conditioning on realizing the record is made. We sum over possible records, including the possible values of the transcript, in the original measure.

### A fourth moment on two fresh copies of each side

Use uniform independent $`x_I,x'_I,y_H,y'_H`$. For fixed $N$ and any such leg functions $`f,g`$, Cauchy twice gives
```math
 \begin{aligned}
 \left|\mathbb E_{x,y} f(x)g(y)N(x,y)\right|^4
  &\le \mathbb E_{x,x'}\!\left(\mathbb E_y N(x,y)N(x',y)\right)^2\\[0pt]
  &=\mathbb E_{x,x',y,y'} N(x,y)N(x',y)N(x,y')N(x',y').
 \end{aligned}
```
Here the arguments are just the varying letters. [fourth](../lean/MissedLettersOnASignedShuffle.lean) proves the finite sum inequality with both squared norms retained.

Average the right side over the fresh row. If an edge has both its endpoint letters changed between copies, the four entries of its sign table are different locations. Their product averages to zero. Otherwise the product for every edge is one, and the four factors from $A$ give at most one. By the graph property, survival requires fewer than $`\lceil a/2\rceil`$ differences on at least one side, as in [survivor](../lean/MissedLettersOnASignedShuffle.lean). This has probability at most $`2^{a+1}K^{-a/2}`$ by specifying positions with equal letters. The fourth root bounds the row-averaged absolute correlation on the record. The averaging over the fixed outside letters costs nothing.

Including all records, the absolute mean against the sign in (2) is at most (3) plus
```math
       2^a {d\choose a}^2 (2^{a+1}K^{-a/2})^{1/4}
        \le 2^a(2\mathrm eD)^{2a}2^{(a+1)/4}D^{-4a}
        \le D^{-a}.                                               \qquad (4)
```
This is where recording **just the first** missed indices, after fixing the coloring by a paid record, saves the full schedule cost. The combined error is $`\exp(-\Omega(k^2))`$.

## Applying the sign test to the whole pair

Use [the physical reservation and equation (4) of the full scan](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md#the-price-of-seeing-the-entire-measurement-print). For clarity write $`t=26k`$ for the measured length. For each possible correction code $e$ choose one untouched private chain per measured bit, avoiding every tapped position and copy. This is possible at fixed $h$ eventually. The reservation is fixed for this code before imposing any condition on its selection. The genuine measurement is $`GW+c_0`$, with independent uniform entries in $G$ after exposing the other chains. At candidate value $z$ the tapped common offsets are $`H_eW+d_e`$, at most $h$ bits with coefficients independent of the reserved rows. Indeed one can write a reserved answer as the target bit plus all other summands. Earlier common coordinates cancel in the full parity, including the untapped private prefixes. Later coordinates are evaluated from the candidate and the public generator data.

For guessed offsets $v$ and proposal $z$, run the same reader on the unchanged print. Retain the two-reading sign including the distinctness test and a zero factor unless code $e$ was chosen. Call this value $`f_e(z,v)`$. For fixed guesses the score evaluator needs only $`O_h(k)`$ bits across probes. It tracks the output index, accumulates the inner product with the known **change** in physical coordinates, and compares the fixed-format correction and its table to $e$. Computing a change bit can use all the generator data except the letters and requires no placement. An output with malformed syntax can be replaced by a fixed valid one. A bounded direct address score instead just uses $z$, with empty code. None of these tests gives the program the measured answer.

For $`\chi_r(s)=(-1)^{r\cdot s}`$, Fourier inversion gives this code's actual minus substituted contribution
```math
 \sum_{\alpha\ne0,\,\lambda}
      \mathbb E_{z,v}\!\left[
        f_e(z,v)\chi_\alpha(z+c_0)\chi_\lambda(v+d_e)\right]
                          \chi_{\alpha G+\lambda H_e}(W).
```
Both guesses are uniform and independent. The missing zero measured frequency is exactly the independent replacement. The program is allowed to inspect the coefficients of the reserved rows.

Let $`\Delta`$ be the conditional mean difference for a fixed old instance and fixed slot permutation. Square it with two independent generator and reader draws at that same old input and permutation. For each pair of summands the product tests (2) with
```math
        P=\alpha_1G_1+\lambda_1H_{e_1}+
                  \alpha_2G_2+\lambda_2H_{e_2}.
```
This row is uniform independently of the letters, placement and first helper's data. The first nonzero $`\alpha_1`$ suffices. An equivalent sampling order draws $P$ first, fills one contributing reserved row last, and generates the rest of the two prints accordingly. All coins are charged in their original unconditional law. The product of the two bracketed scores at sampled guesses is exactly a bounded two-call test as above. Masks, chosen supports, coin-dependent probes and the second helper can all depend on the two row systems within the assigned access limits.

There are $`2^{O_h(k)}`$ pairs of codes and frequencies. Taking the sum and then a square root yields
```math
              \mathbb E_{W,\mathrm{placement}}|\Delta|
                     \le \exp(-\Omega_h(k^2)).
```
For the direct test this precludes even inverse-polynomial separation on every old input. For the actual pair the [sufficient-constant comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) gives instead a signed mean at most
```math
        -(2p_* B_{1,h}-A_4)\sqrt{k}/m + O_h(m^{-4})
```
with the parenthesized coefficient bounded away from zero. The actual and substituted bounds there include collisions and all promise failures before conditioning. Giving the second helper the order does not affect that comparison, which allows arbitrary adaptive mask choice. The contradiction proves the claimed price.

## What can defeat the test

* If a helper at the old input can receive arbitrary unpriced questions, ask for the inner product with each measured row using that row as a lookup index. Only $`26k`$ reply bits are needed to know the real measured value. This would give a direct equality test with difference $`1-2^{-26k}`$. The record in (4) pays for the index. A digest computed jointly from the letters and the measurement rows is likewise outside that argument.
* With a placement map in the strengthened model, jump to the $`2d`$ letter slots. All old values then follow, including the ANDs, so the same direct test is immediate with enough state. In the unassisted model, reading and storing the list once lets an unrestricted computation search for both words and verify them. If one-sided polynomial SAT search were available, that last strategy could use bounded amplification and a polynomial clock. No lower bound here survives arbitrary polynomial state and computation. In particular (1) does not resolve the class comparison.

## Checks on the actual ingredients

[The signed slot check](../experiments/jumping_to_the_letters_of_a_shuffled_signed_address.py) at `be0fa3a3e`, with `--print`, reproduced byte for byte from its signed archive. Some checks deliberately use much smaller parameters.

* The old instance has 110 positions and 432 clauses, two vertices on each side and four letters. All 256 words gave the same clauses outside the four slots. The full old character agreed with (2) in 6,144 tests. On the reduced protected generator, the four slots were at zero-based positions 386343, 1285846, 1618222 and 2177441 in one shuffle. Both words passed all 2,242,267 signed clauses on 552,240 names, with endpoint change 163. The generator-side audit used the signing map to locate the slots. This checks the embedding, with a fixed finite choice of measurements, outside the asymptotic parameter range.
* All 720 permutations of six roles gave the same multiplicity six for each ordered list of the first three fresh responses. The next index was instead a perfect predictor of the parity of the first reply. This is why the exposure step fixes the entering state and sums over choices.
* Across 14,580 adaptive paths, 5,947 retained classes were rectangles and 455 varied on both sides. A separate two-segment test shows the selection hazard. The first reads $x$ and then a sampled left slot iff $`x=1`$. The second does the same with $y$ and a sampled right slot. Color the first red and second blue when neither sample is hit, reversing otherwise. On the reversed coloring the first missed indices can always be $`x,y`$. Suppressing the sample record combines three singletons into the set missing only $`(0,0)`$, which is not a rectangle.
* With two binary letters per side and three of four edges present, all 4,096 possible sign systems gave mean normalized fourth moment $`1/2`$, matching the count of changes avoiding a common edge. Optimizing both legs separately for every sign system gave correlation one in 512 cases and $`1/2`$ otherwise. This tests the order of optimization and averaging.
* [Lean 4.19](../lean/MissedLettersOnASignedShuffle.lean) checked `unchanged`, `survivor` and `fourth` at trust zero with only standard axioms. The counting, concentration, compilation and application to the two scores remain mathematical arguments here.
