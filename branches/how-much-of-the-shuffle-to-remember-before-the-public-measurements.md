# How much of the shuffle to remember before the public measurements

December 17, 2026. BIAS, family 947, r1879.

A reader of one signed list may decide which clauses to skip using the values at every earlier inspection. How much does a summary prepared **before** the measurements help? On a family of genuine prints we can price the summary to lower order terms, even with a polynomial clock on the construction. Knowing the old signs as well as their placement changes the leading term by a factor of two.

## Cost on one list

Take the [actual generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$, $`m=2^k`$ and old arity $`n=\lfloor m/k^3\rfloor`$. Write $`N,L`$ for the physical arity and number of clauses. Take $`q=2^{\lfloor3k/5\rfloor}`$, $`\mu=k^2`$, and require at least
```math
                   R=k\lfloor kL/q\rfloor
```
distinct slots to stay unread on **every** execution. This gives $`qR/L=\mu+o(1)`$. The source below has a table of $`q^3`$ proper clauses, one active sign for each of $q$ table outputs, and fixed additional circuitry. The measured word includes all its wires.

Fix the placement and signing before the measurement coefficients. Here placement includes the public design with the plan of the slots, the correspondence of the names, polarity flips and within-clause permutations. A slot for a measurement step can be specified before deciding whether it prints an XOR or a padded copy. A summary writer can see this placement and knows which $q$ slots will contain the active clauses. It has two possible interfaces.

* With **placement alone** it has no information about those $q$ values. Inactive signs can be known.
* With **old signs** it knows these values too. It can preprocess the whole old input, including all consequences of the signs.

Use a single message of at most $b$ bits prepared by this writer before the independent fresh measurement rows. Neither the summary nor the choice of a codebook is allowed to see those rows. Shared randomness is independent of the generator and old signs. Give the reader only the message, public coins, arity, list length and ordinary adaptive access to entire signed triples in this **one** order. The reader may repeat any inspection. It learns neither the hidden addresses nor the positions to inspect except through the paid message and these operations. The word lengths and all rounding below may be computed using $k$, included in the message if necessary.

Let $`\log`$ denote binary logarithm, $`\ln`$ natural logarithm. Define
```math
 \begin{aligned}
 b_P&=k^2\log e-2k\log k+2k(1-\log e),\\[2pt]
 b_J&=\tfrac12 k^2\log e-2k .
 \end{aligned}                                                   \qquad (1)
```
The minimum message cost for the [sufficient constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) on every promised input of this family is
```math
 \begin{array}{ll}
 b_P+O_h((\log k)^2)&\text{with placement alone},\\[2pt]
 b_J+O_h(\log k)&\text{with old signs}.
 \end{array}
```

The lower bounds allow arbitrary computation, $h$ physical taps in the correction, and all-time access to the measurements themselves. Below the stated intervals, the average absolute difference of the two expected signs is $`o(\sqrt{k}/m)`$ on a random placement and uniform active signs. The upper bounds produce ordinary parities on **every** promised print in the family, including any allowed ordering, with advantage growing relative to $`\sqrt{k}/m`$. They use the stipulated prior, with polynomial costs for both parties. This prior is additional information supplied by a writer who knows the slot plan. A polynomial reader can simply inspect every clause without an omission requirement. These prices do not imply an unrestricted lower bound.

## A word whose helpers can survive deletions

Use the [dense table](which-clauses-can-stay-unread-in-one-shuffled-address.md#two-sources-and-an-exterior). Two rows of $q$ pinned bits, with one bit set in each, select one pair. For every pair and every output forbid the conjunction of those two pins being one and the output differing from its prescribed table value. Only the $q$ clauses at the selected pair prescribe values. Call their vector $v$. All entries are single signed proper ternaries. Insert the following circuit **inside** the old formula and pin leftovers. Its definitions do not disclose the active signs.

Regard $v$ as the coefficients of $X$ of degree below $q$ in the binary polynomial ring in one indeterminate. Include separate named outputs for every coefficient of
```math
                  X,X^3,\ldots,X^{2p-1},\qquad p=k^6.
```
Use complete XORs, copies, pins and ANDs. This elementary version of the [odd-power independence calculation](a-request-for-the-measured-address-at-every-storage-deficit.md#a-moment-bound-on-any-fixed-set) uses no large finite field. For multiplication split at half the padded length and use the low product, high product and product of the sums to recover the two cross terms added together. The shifts and additions cost linear size, hence each multiplication at length $`O(pq)`$ takes $`O((pq)^{\log 3})`$ bits of circuitry. Computing all powers by successive multiplication and copying their outputs fits since
```math
                   p(pq)^{\log 3}=o(n)
```
by $`(3/5)\log 3\lt1`$.

For every AND create two definitions on the same fresh output. For one definition use the inputs, for the other use two fresh copies of them. A definition on $`i,j,w`$ is the clause requiring $w$ when both $`i,j`$ are true and the two implications from $w$ to its inputs, each with both signs of the padding variable. Distinguish repeated inputs first. This uses only constant overhead. The table, gates and unused pins determine a unique solution. All copies contribute to the measurements. The old sign at an active table entry occurs at a single slot even if its output is used many times.

Use the separate exterior scopes in the [earlier omission proof](which-clauses-can-stay-unread-in-one-shuffled-address.md#repairing-the-dense-slice). Each large pin, copy and XOR has its own four rows. No new AND uses a padding name as an operand. Use fresh pinned constants if necessary. No scope of a new AND is a four-row scope. Outside the table there are $`m\,k^{O(1)}`$ clauses. We have $`N=m\,k^{O(1)}`$ with $`N\ge m`$, and $`L=q^3+O(m\,k^{O(1)})`$. The measurement coefficients do not affect the lengths. Placement in the lower bound is a uniform shuffle independent of all old and fresh bits. We can take the signs of names fixed independently of the old signs. All prescribed layouts in the upper bound may use arbitrary renaming and polarity.

## Large residual cells cannot favor the genuine answer

Give the reader all data except the physical locations and the hidden signs, preserving access to the single list. More precisely, disclose all independent generator data without the position permutation, or anything recoverable from them and the fixed inactive data. Never disclose locations of active or inactive clauses for free. Analyze the reader after padding to exactly $`L-R`$ different inspected slots. Pad any short summary to $b$ bits.

For a fixed permutation, measurement draw, exterior data and tapes, partition selectors by the actual summary and transcript. In the analysis we can use the full permutation. Each cell consists of the selectors with the given summary that agree on the inspected active values. This follows by replaying the inspection rule, even if the requested indices themselves reveal information about the measurements. Under uniform $v$ the conditional selector is uniform in its cell. Write $C$ for the reached cell and $A$ for the number of active entries not inspected. In the placement-only case $`|C|=2^A`$.

First control very large $A$. Run the reader with a fictitious fixed summary at fixed exterior, measurement data, tapes and old values. At every first visit the reply comes from a uniformly remaining label under a uniform shuffle. Extend to the fixed budget. This is a statement about the stream of replies on that simulated run, without conditioning on indices or on stopping. Thus the number $`A_0`$ of active entries among the last $R$ labels is hypergeometric. It satisfies
```math
 \Pr(A_0\ge a)\le \binom qa (R/L)^a\le(e\mu/a)^a .
```
Union over the $`2^b`$ possible summaries, discarding the constraint that each would be reported. For $`b\le2\mu`$, the event $`A\gt 20\mu`$ costs $`o(m^{-10})`$. This holds even if the true summary uses the signs.

We next need a simultaneous bound on data still compatible **after** adaptive inspections. Write $`D(F)`$ for the difference of expected actual and fresh signs at the same old formula, including the random order. Insert the fixed orientation $`\sigma(v)=\mathrm{sign}(D(F))`$. Fix a selector $`v_0`$, the placement and all premeasurement data. For $`A\le20\mu`$ there are at most
```math
                   \sum_{j\le20\mu}\binom qj=2^{O(k^3)}
```
possible cells through $`v_0`$. Each is obtained by choosing the missing active sites, fixing the other signs from $`v_0`$, and imposing the actual summary at $`v_0`$. The summary is frozen prior to the fresh draw. There is no need to take a union over all selectors or over the order of requests.

For each proposed action fix the mask restricted to the changing array and the entire correction code. This gives at most $`2^{O_h(k^4)}`$ actions, since all other parity terms cancel. Use the [reservation for the actual physical taps](what-one-observation-of-the-measured-signs-costs-after-adaptive-reading.md#long-requests-with-a-small-reply). In each measured bit keep the constant and the coefficients on the separate power outputs fresh on one chain avoiding those private taps, with all other coins fixed. At selector $v$ the full sign at a proposed address $z$ is a fixed function $`f_v(z)`$ for this action. Indeed unreserved taps are fixed there or determined by an offset plus a proposed bit. Later uses of the old computations have zero raw coefficients, their downstream effects entering only through the measured address. Include the full-hit test. Different actions can require different freezes.

For any at most $`2p`$ distinct selectors the actual addresses $`Z(v)`$ are independent uniform. The constant eliminates odd dependencies among the evaluation columns. An even dependency forces the corresponding odd power sums to vanish. Squaring gives every lower positive power sum through $`2p-1`$. Over the fraction field the Vandermonde matrix on these distinct polynomials contradicts this, using the constant for power zero.

For any fixed cell through $`v_0`$, the centered variables
```math
        Y_v=\sigma(v)\left(f_v(Z(v))-2^{-26k}\sum_z f_v(z)\right)
```
are bounded by two with independent moments through $`2p`$. Apply the [fixed-action moment bound](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md#all-cells-of-a-fixed-partition). Equivalently, for independent draws use the exponential chord bound and integrate the resulting Gaussian tail, then expand the $`2p`$-th moment to use only $`2p`$-wise independence. For a large absolute $`c_0`$,
```math
  \Pr\left(\left|\sum_{v\in C}Y_v\right|\gt c_0\sqrt{p|C|}\right)
                       \le 2^{-p}.
```
Union over the cells and actions, integrating each separate freeze and then over $`v_0`$. This does not condition on a cell being selected. Averaging on the true cell now gives
```math
   \mathbb E_v |D(F)| \le c_0 k^3\,\mathbb E |C|^{-1/2}+o(m^{-4}).
                                                                    \qquad (2)
```
The unused $`o(m^{-4})`$ absorbs the large-omission event and the moment failures. The orientation is attached to an **expected** gap and need not be computed by the reader.

## The count for two kinds of summaries

For $`0\le z\le1`$, the hypergeometric law above gives
```math
 \mathbb E z^{A_0}
  \le (1-(1-z)R/L)^q
  \le \exp(-(1-z)\mu+o(1)).
```
For example, sample the $q$ active positions without replacement. Write each factor as $`z+(1-z){\bf1}_{\rm inspected}`$ for a fixed set of $`L-R`$ positions and expand. The probability all $j$ selected positions are inspected is at most $`(1-R/L)^j`$.

For placement alone take $`g_+=\lceil 2k+20\log k\rceil`$, $`z=g_+/\mu`$. If $`A\ge g_+`$ then $`2^{-A/2}\le 2^{-g_+/2}`$. If $`A\lt g_+`$, multiply this upper estimate by $`z^{A-g_+}`$, valid since $`z\lt 1/\sqrt{2}`$. Union by fictitious summary as before. Therefore
```math
   \mathbb E |C|^{-1/2}
   \le 2^{-g_+/2}\left(1+2^b z^{-g_+}\exp(-(1-z)\mu+o(1))\right).
```
The binary cost corresponding to the second term in parentheses is
```math
   (\mu-g_+)\log e+g_+\log(g_+/\mu)=b_P+O((\log k)^2).
```
This proves the desired small bound in (2) below $`b_P-C(\log k)^2`$ for sufficiently large $C$.

With old signs, reducing the missing count by the summary length would lose the leading constant. Instead, at fixed public data and **fixed placement**, the sum over selectors of $`1/|C|`$ equals the number of occupied transcript cells. For each fictitious summary the unrestricted transcript cells have sizes $`2^{A_0}`$ with their respective omission counts. Imposing that this summary is reported shrinks each such cell, possibly emptying it. It creates no extra cell within it. This is [replay](../lean/PrefixCostOfTheMissingSigns.lean). Therefore, averaging the count on the original law gives
```math
        \mathbb E|C|^{-1}\le2^b\mathbb E2^{-A_0}
                    \le 2^b\exp(-\mu/2+o(1)).
```
Cauchy in (2) proves the required estimate below $`b_J-C\log k`$. Both contradictions to the sufficient constant use the [same transfer](which-clauses-can-stay-unread-in-one-shuffled-address.md#an-untouched-measurement-for-each-possible-correction) with the public test failures included. A guarantee on every promised order would apply in particular to the uniform order used here.

## Fitting the omission plan in the message

Use shared independent coins. Take
```math
      g=\lfloor2k-16\log k\rfloor,\qquad \nu=g/k,\qquad a=R/k .
```
We will leave $g$ active signs to be listed later. In the placement-only case call every active slot free. There are no forbidden slots. In the joint case independently mark each physical variable name with probability $`2g/\mu`$, and assign each name an independent fair default bit. A mark on a table output makes its active slot free. An unmarked output whose default differs from its actual signed value makes its active slot forbidden. The preprocessor can compute these comparisons from the active signs and the placement. All other slots are neutral. The reader itself can reproduce the marks and defaults by physical name.

Partition the $L$ physical slots uniformly into $k$ batches with sizes differing by at most one. The selected path will omit exactly $a$ positions per batch, no forbidden position, and exactly $g$ free positions in all. The choice is based only on these categories and the public random data. In the joint case use the same default at a name regardless of the batch of the corresponding slot. The reader need not identify which batch lost which active entry.

For a uniform omission of $a$ slots in batch $i$ let $`p_i(j)`$ be the probability to omit $j$ free and zero forbidden slots. Let $`L_i,F_i,D_i`$ be the batch, free and forbidden sizes. At all batches simultaneously, except with probability $`o(1)`$, the quantities $`aF_i/L_i,aD_i/L_i`$ are within $`k^{-8}`$ of the following means $`\lambda,\xi`$ respectively.
```math
\begin{array}{c|ccc}
 &\lambda&\xi& z\\[2pt]
 \text{placement}& k &0&g/\mu\\[2pt]
 \text{joint}&2\nu& k/2-\nu&1/2
\end{array}
```
Indeed the global counts have independent categories across the active names. Within a batch sampling without replacement gives variance at most the mean conditional on those counts. The factor $`a/L_i`$ is $`O(k^2/q)`$, so Chebyshev and a union suffice. Zero counts in the placement case are exact.

On this event, uniformly through $`0\le j\le g`$,
```math
 \begin{aligned}
 p_i(j)&=\binom{F_i}{j}\binom{L_i-F_i-D_i}{a-j}\big/\binom{L_i}{a}\\[2pt]
       &=(1+O(k^{-4}))\,e^{-\lambda-\xi}\lambda^j/j!\\[2pt]
       &=(1+O(k^{-4}))\,M z^{-j}P(j),\\[2pt]
 M&=\exp(-\xi-\lambda+\nu),\qquad P(j)=e^{-\nu}\nu^j/j! .
 \end{aligned}                                                    \qquad (3)
```
For the second line use falling factorials. The first factor $`(F_i)_j(a)_j/(j!(L_i)_j)`$ differs relatively from $`(aF_i/L_i)^j/j!`$ by $`O(k^2/F_i+k^2/a)`$. The remaining product has terms $`1-(F_i+D_i-j)/(L_i-j-r)`$ for $`0\le r\lt a-j`$. Its log is $`-a(F_i+D_i)/L_i`$ up to $`O(k(a+F_i+D_i)/L_i)`$, exponentially small. The errors in the means can be raised to the needed powers here since $`j\le 2k`$ and $`\lambda`$ stays above one. The last line uses $`z\lambda=\nu`$.

Define
```math
    w=-\log M+\nu\log z,\qquad
    d_i=iw+O(1),\quad 0\le i\le k ,
```
rounding cumulative lengths to integers, starting at zero. For example approximate $w$ to within $`1/(4k)`$ by a rational and floor its multiples. These computations are polynomial. For positive rationals one can remove powers of two, then sum the series for $`\ln x`$ in powers of $`(x-1)/(x+1)`$ on $`[1,2]`$ with geometric tail. Here $`w=\Theta(k)`$ on both laws. The rate identity is
```math
      kw=
      \begin{cases}
         (\mu-g)\log e+g\log(g/\mu)=b_P+O((\log k)^2),\\[2pt]
         (\mu/2)\log e-g=b_J+O(\log k).
      \end{cases}                                                 \qquad (4)
```

### The path and its probability

The full tree would cost far too much. Use a leading path as in [Addario-Berry and Reed, equations (10) and (25)](https://projecteuclid.org/journals/annals-of-probability/volume-37/issue-3/Minima-in-branching-random-walks/10.1214/08-AOP428.pdf). The rotation and second moment method apply here with two explicit barriers. We verify the estimates directly because the batch laws vary, the increments can be forbidden and independence of a whole generation is unavailable.

A node at depth $i$ is a string of $`d_i`$ bits, descending by prefix. Its value is a uniform subset of $a$ slots in batch $i$. Apart from key ties treated below, require independent randomness across depths and pairwise independence across distinct nodes of the same depth. A path reaching depth $i$ is retained only if no forbidden slot has been omitted and the cumulative free counts $`s_j`$ satisfy, for $`1\le j\le i`$,
```math
             j\nu\le s_j\le\min(g,j\nu+\lceil k^{3/4}\rceil).
```
Thus at a leaf the count is exactly $g$. Let $X$ count retained leaves before imposing a computation cap.

By (3), on any specified path the probability of an admissible count sequence through $i$ is within a factor $`1+O(k^{-3})`$ of
```math
           M^i z^{-s_i}\prod_{j=1}^i P(s_j-s_{j-1}),\qquad s_0=0 .
```
The factor after multiplying by $`2^{d_i}`$ is therefore within fixed positive constants of $`z^{i\nu-s_i}`$ times the Poisson product. At depth $k$ the exponent is zero. A sum of $k$ independent Poisson counts of mean $`\nu`$ equals $g$ with probability $`\Theta(k^{-1/2})`$ by Stirling. Given this total, the counts are occupancies of $g$ independent uniform balls in $k$ boxes. With probability $`1-o(1)`$ all their centered partial sums have magnitude below $`k^{3/4}/3`$, by the binomial tail bound and a union. Rotate just after a minimum of the centered partial sums. The lower barrier holds and the upper deviation is at most twice the previous maximum absolute deviation. Since the total is $g$ and the increments are nonnegative, the other upper cutoff also holds. Rotation invariance gives conditional probability at least $`(1-o(1))/k`$ of a retained path. Consequently $`\mathbb E X=\Omega(k^{-3/2})`$.

Given a winning leaf and its own draws, group the other leaves by length $i$ of their common prefix in **batches**. For each such leaf the draws after the fork have the original law independent of the winning leaf. They need a sum of $`g-s_i`$ with no forbidden hits. Summing over the at most $`2^{d_k-d_i}`$ choices costs at most
```math
          O(1)\,2^{d_k-d_i}M^{k-i} z^{-(g-s_i)}
                      = O(1)\, z^{s_i-i\nu}\le O(1).
```
The last step uses the lower barrier. There are $k$ possible forks. Thus $`\mathbb E X^2\le O(k)\mathbb E X`$, giving success $`\Omega(k^{-5/2})`$ by Cauchy. This last implication is [enough](../lean/PrefixCostOfTheMissingSigns.lean).

### The clock and the common tape

The upper barrier bounds the expected number of retained prefixes at any one depth by $`O(1) z^{-\lceil k^{3/4}\rceil}=2^{o(k)}`$, using the same count and summing the Poisson probabilities. Expand all children only of retained prefixes. There are $`2^{O(k)}`$ children per node. Stop with failure if more than $`2^k`$ retained prefixes would be expanded. Markov charges only $`2^{-k+o(k)}`$ on the balanced batches. Neither the lower barrier alone nor an index whose length is only polynomial guarantees this time bound. The cap holds on every input and every tape.

There is no need for an exponential shared tape in $`d_k`$. At each depth use a separate random binary affine map of the node bits for each slot in that batch, returning a $`k^3`$-bit sorting key. The $a$ smallest keys determine the subset. Discard nodes with ties. All keys at two different nodes of the same depth are pairwise independent in the required sense, since the two augmented input vectors are independent and each output bit has separate coefficients. Thus the two **vectors** of keys are independent. On any path a tie costs at most $`k L^2 2^{-k^3}`$, and even a union over all nodes is negligible. Use independent keys of the same length for the batch division, declining on ties. Round the free-class probability to this precision as well. These changes cost $`o(k^{-10})`$. Current formula sizes give $`2^{O(k)}`$ total work and coin bounds for one capped tree.

On the same batches try $`k^4`$ independent trees and report the first win. With probability $`1-o(1)`$ there is one. Use $`O(\log k)`$ bits for its index and a success flag. Send its $`d_k`$-bit leaf. The reader can recompute just the prefix nodes, concatenate their omitted sets and skip exactly those $R$ positions. The tree and its selection finish before any measurement is exposed to the writer.

## Reading the remaining signed triples

A winning path by itself is not enough. The skipped positions could also break the source and array computations. Use the following checks before sending success. They involve **placement**, not the fresh coefficients.

* Leave more than half the clauses at each heavy table name. The table names will then have degree above $`N^{11/10}`$, and all other degrees are smaller. This uses $`q^2=\Theta(m^{6/5})`$ and the total exterior count.
* In each four-row block of a pin, copy or XOR, allow at most one deletion. Reserve four slots per raw step whether it will be a copy or an XOR. Allow at most one deletion among the ten clauses defining any doubled old AND. Require that at most one row is lost from each guard implication to be used below, counting its two padding signs as a block. Keep both private and marker implications, including those of the private gate outputs, under this rule. Check also the alias implications or enforce the complete four-row block for an alias.
* Allow no losses among the $`k^{O(1)}`$ positions of the field power constraints, remaining late computation and array relations outside the long affine chains and copied names. It is harmless to protect extra groups of polynomial size in $k$. The other private clauses at guard zero will already be satisfied.

Here the table incidence test holds except with probability $`o(1)`$. To see it separately, there are only $q$ active labels. Among neutral positions the selected omissions are exchangeable within each batch, conditional on the batches, categories and success. Indeed all public keys for one slot across the tree can be permuted along with that slot. Selection, pruning and the computation cap use just categories and counts. Order the tree by its binary prefixes. Do not stop according to the time to evaluate a slot. The number of neutral positions in each batch is at least $`L/(2k)`$ for large $k$. Thus for any neutral slot the conditional chance of deletion is $`O(\mu/q)`$. Each heavy name has $`q^2`$ table clauses. For a simultaneous bound, even all active deletions combined contribute at most $q$ of them. The probability of deleting at least $`q^2/3`$ specified neutral slots is at most $`(O(\mu/q))^{\lfloor q^2/3\rfloor}`$ by exchangeability within the batches jointly. One can union over all subsets of the incident table clauses and all $`3q`$ names.

Every exterior slot is neutral. For two specified exterior slots the deletion probability is $`O((\mu/q)^2)`$, including the case of distinct batches by the same symmetry. The remaining check failures therefore have probability
```math
   O\left(m\,k^{O(1)}(\mu/q)^2+k^{O(1)}\mu/q\right)=o(1).
```
This is why the table exponent is greater than one half and the added products have two definitions. Decline to a fair mask on any failed check. The reader can keep at least $R$ slots unread on failure too.

The writer also sends the orientation of the guard and a public hash of the ordered pair of physical names for guard and implication pad. In the retained clauses this pair occurs together at least $`m/1000`$ times by the surviving private implications. The number of possible ordered pairs with so many occurrences is polynomial in $k$, since each pair occurs together in at most $q$ table rows and the entire exterior has $`m\,k^{O(1)}`$ clauses. Use $`O(\log k)`$ bits for an independent binary affine hash, with the constant sufficiently large. Test uniqueness among these frequent pairs. Ambiguity gives a fair mask and costs $`o(1)`$ probability on each fixed print. This step avoids an unverified guard guess in a sampler that might otherwise have negative bias when guessing incorrectly.

Now use the [exterior repair](which-clauses-can-stay-unread-in-one-shuffled-address.md#repairing-the-dense-slice) without any map of which rows were deleted. In particular on a scope with three remaining forbidden vectors, restore the fourth by their binary sum. Resolve padding. Set the signed guard false and set the remaining literal true in the surviving clauses carrying the guard positively and the implication pad in either orientation. As in that repair, these constraints set the private names, gate outputs and markers to the required zero readings. The private contradiction is disabled, even when one of its clauses is lost. The two rows of table pins propagate. At each heavy output a retained active clause fixes the true value.

With placement alone at most $g$ heavy names can now be missing values. With old signs use the shared default for an unsettled unmarked heavy name. Every such default is right by exclusion of the forbidden slots. At most $g$ unsettled marked names remain, because each would have to lose a free active clause. Neither the marks at the uninspected slots nor their identities have to be sent. The reader tests the marks at the physical **variables**.

List all assignments to these remaining names. The correct assignment is in the list. For each trial the old computation propagates, including ANDs because one whole definition survives and the copies have been restored. Propagate all the common gates. With those gates fixed the [array constraints](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions) fix every pairwise relative reading between the remaining unsettled array sites. Branch on one remaining site, if any, and propagate both ways. Retain distinct nonzero complete-word differences. Failed trials are ignored. This never needs a proof that the guessed table values satisfy deleted rows. Any difference obtained under the checked conditions comes from the actual array grammar at some formal address. In particular its diagonal maps to $`J_z`$ in the [original high groups](a-prescribed-public-advantage-without-a-known-word-or-address.md#late-coefficients-and-promise). The map exists even if the reader has not found those groups. On a promised input there is no zero sum of three listed differences. For different root labels this follows from the high-vector condition. A repeated label leaves the remaining nonzero vector in that projection.

Let $`\mathcal L`$ be this list without duplicates, $`T=|\mathcal L|`$. Check the no-triangle condition explicitly. Take $`a_0=\lceil\sqrt T\rceil`$ and the [square law](a-prescribed-public-advantage-without-a-known-word-or-address.md#late-coefficients-and-promise) on ordinary parity masks $`\omega`$, with density proportional to
```math
                \left(a_0-\sum_{d\in\mathcal L}(-1)^{d\cdot\omega}\right)^2.
```
The coefficient on each listed difference is $`-2a_0`$ before normalization, and the mass is $`a_0^2+T`$. Thus the conditional excess is $`\Omega(T^{-1/2})`$ at **every** listed difference. Use the first power of two at least $`(a_0+T)^2`$ as a rejection envelope and $`O(T)`$ trials for at least half success. Decline to a fresh fair mask on overflow, an empty list or a failed check. The true difference occurs on every checked successful path for a promised print. Since $`T\le2^g`$, the unconditional excess is $`\Omega(k^8/m)`$, larger than the sufficient scale. This reasoning needs the prior and this particular source. It does not give a reader on all unique old inputs.

The tree search, name hashes, incidence counts, at most $`2^g\le m^2`$ completions, checks of every triple of differences and all sampling calls have polynomial clocks. Check header consistency and cap all loops and dimensions in the explicit list length, including list entries, $N$, $m$, key lengths and requested sample counts, before any unsupported allocation. Decline before allocating an oversized malformed arity, returning the empty mask if necessary. On the family, whenever the reader declines it returns a genuinely fair mask. In particular use the same arity check as in the [earlier inspection test](which-clauses-can-stay-unread-in-one-shuffled-address.md#repairing-the-dense-slice). No time or random-bit bound depends on eventually seeing a favorable leaf.

## Scope of the checks

The [finite counts](../experiments/covering_missing_signs_in_a_common_clause_order.py) use all $`5040`$ shuffles of seven labels, five active values, three inspections and four fresh modes affecting subsequent indices. On the uniform law the reciprocal cell sizes averaged $`17/112`$ on each fixed fictitious message, $`37139/215040`$ on the placement summary and $`263231/645120`$ on the joint summary. The two-bit replay bound was $`17/28`$. The reader sees only the message and the queried values. The first two messages here are different rules with different access to prior data.

A separate tree has four batches of $`64`$ positions, $`16`$ omitted per batch and a target of six free omissions. In the placement test each batch has $`16`$ free slots. In the joint test each has $`12`$ free and two forbidden slots. Exact first and second moments by a backward recurrence agreed with summing paths and counting descendants after each possible fork. The second moment lower bounds on success were $`0.0373998`$ and $`0.0455866`$, rounded. On $`1024`$ shared affine tapes there were $`43`$ and $`46`$ successes respectively. The finite tree uses its exact truncated count law to round budgets. These runs do not estimate asymptotic constants.

The [old-gate and reading check](../experiments/reading_a_measured_pair_from_a_list_of_unassigned_signs.py) checks all $`39202`$ nonempty subsets through size eight on four-bit polynomials. The `--print` test uses two selected output bits as the coefficients of $`a+bT`$, whose cube uses the product $`ab`$. All single-clause deletions in the two AND definitions preserve that product when the inputs are fixed. The full reduced print uses $`552240`$ names and $`2288793`$ signed clauses. Remove one defining product clause, several private and affine rows and either two or three active clauses, for ten or eleven deletions. As in the parent reduced check, use a degree band suited to the small layout, and pad the first six field-bit products separately. A fixed mark rule and deliberately chosen deletions cover two marked values and one correct unmarked default in the joint trial. The guard and pad were identified with a finite 32-bit hash. A shorter 20-bit check had failed the uniqueness test. The asymptotic construction declines on ambiguity. In both trials four completions give distinct differences, using $`26`$ sites in total. Exactly one trial pair coincides with the two independently verified full words up to order. The normalized square law cuts each with probability $`3/4`$, before bounded rejection. This checks the physical restoration at prescribed positions. The random tree was tested separately.

The two finite [Lean inequalities](../lean/PrefixCostOfTheMissingSigns.lean) passed on Lean 4.19 at trust zero with the standard three axioms. Signed archive replays were identical. The simultaneous estimates, rate, clock and transfer from repairs to the promised pair are mathematical arguments. The obstruction concerns a charged summary given before fresh rows and a fixed number of omissions. Giving an index after the measurements for free, or allowing the reader to inspect every printed clause, lies outside it.
