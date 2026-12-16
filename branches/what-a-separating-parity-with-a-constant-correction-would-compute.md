# What a separating parity with a constant correction would compute

**BIAS · r1866 · independent reconstruction, 16 December 2026.** I used the [review question](../metrics/proof-reviews.md#december-16-review-questions) and register. I recorded the construction at 01:43 UTC, the equality variant at 01:47 and the initial search by 01:51, before opening the proof or discussing its rationale with its author. The corresponding [target](https://github.com/amcnamara/__research/blob/1cc189a1d1723d016062ba010816c093bdd8d45f/branches/two-public-words-with-a-local-correction-to-the-cut.md) is r1855. The independent argument below is conditional on obtaining the cut.

## What must be uniform

One randomized polynomial procedure sees just a proper ternary formula, with three distinct variable names per clause. On every sufficiently large formula of length $L$ with exactly two satisfying **full** assignments, it separates those two with probability at least $`1/2+L^{-c}`$ for a fixed $c$. Decreasing the margin this way accommodates any fixed inverse polynomial. A counted output, on the entire assignment cube, has form

```math
f(z)=\langle p,z\rangle\oplus g(z|_S),\qquad |S|\le k .
```

Here $k$ is constant. All choices, including $p$, $S$ and the table, can depend on all printed bits and on the same random tape. Repeated positions cause no problem. A decision tree of fixed depth on the assignment also works by taking the union of all its possible addresses as $S$ for that tape. A truth table with arbitrarily many input-dependent positions does not follow from this observation.

**Claim.** This suffices for one uniform randomized search algorithm on SAT with a polynomial clock on every run, no false witness and success at least $`1/2`$ on every satisfiable input. Conversely, such search supplies the stated cut if any parity mask is allowed. Find and check a first assignment, exclude it and find a second. On success use a differing coordinate. A fixed number of repetitions suffices. I make no converse assertion for a separate prescribed Hamming weight on $p$. The forward argument allows all weights.

Use a fixed clock and check explicit output syntax. On a timeout or parse failure substitute the zero cut. Even an expected polynomial bound on promised calls suffices by Markov truncation with a small fraction of the margin. All constants can depend on the hypothesized machine, clock and exponents, never on advice at an input length. An arbitrary uniform parity separates any two distinct words with probability exactly $`1/2`$ by toggling its coefficient at a differing address.

**If only a circuit is returned.** Polynomial evaluation on arbitrary words also suffices. For each address take the derivative $`f(z)\oplus f(z\oplus e_i)`$. If constant, put that bit into the parity. Nonconstant derivatives occur only in $S$, and each of their values has mass at least $`2^{-k}`$ on uniform inputs. Compare to the value at zero using independent samples. With $`O(2^k\log(M/\eta))`$ trials per address the probability of any misclassification is at most $`\eta`$ on a conforming cut of arity $M$. After removing the constant derivatives, the residual is unchanged under all those single-coordinate flips. Its complete table follows by setting those positions to zero and varying the rest. Substitute zero if more than $k$ positions remain. This construction always outputs a cut of the declared form. The guarantee on all cube points matters here. Take the total loss from extraction and clocks at most a quarter of the margin.

## Two extensions without a visible switch

Start from a circuit with one satisfying input $w$. It is enough to handle this promise by the isolation argument below. Include a constant one coordinate in $`w'=(w,1)`$. Write $n$ for the input description length before the new construction. For each of $m$ tags draw $h$ independent uniform binary rows of length $`|w'|`$, independently across tags, and compute

```math
x_{it}=\langle R_{it},w'\rangle,\qquad
d_i=[x_i=1^h],\qquad
v_{ij}=[x_i=x_j].
```

Only the $x$ and $v$ values are computed in the formula. For each pair of distinct tags compute bitwise equality and its prefix conjunctions. Do not put $d$ on any wire. Use free variables $`a_i`$ and just these additional requirements, with both orders on every pair,

```math
a_i\Rightarrow x_{it},\qquad
\neg v_{ij}\lor\neg a_i\lor a_j .
```

Each tag that can be one has the all-ones string. All such tags are interchangeable under the equality tests, so the only extensions are $`a=0`$ and $`a=d`$. Both work, including comparisons between two inactive tags. They coincide precisely if $`d=0`$. Every other position agrees between the extensions.

These are actual proper clauses and parsimonious gate encodings. Force three pad bits to zero by forbidding each other triple. Pad shorter clauses by distinct fresh-to-the-clause positive zero bits. First remove repeated literals and tautologies, and encode deterministic gates by excluding every inconsistent local tuple. If needed copy equal inputs to distinct names by equivalence. Give each mask row the same fixed slots for copies of the selected input bits or zero and for an XOR chain. Its intermediate positions depend on that row and $w$ only. A variable input layout can instead be padded to those slots. Each comparison coordinate depends only on the bitwise differences of one pair of complete row strings. Use direct ternary clauses above, with no gate mixing a tag and another variable. Force the old circuit output true. All gate names are fixed before sampling, even with a zero mask. Padding or unused source variables must not create free auxiliaries.

Take $`h=2k+4`$ and $`m=2^h(bc+4)\lceil\log_2(n+2)\rceil`$ rounding constants upwards. A sufficiently large fixed $b$ bounds the new length by $`n^b`$ for all large $n$, since changing the constant multiplying the logarithm leaves the polynomial exponent unchanged. The printed length tends to infinity. Put $`\epsilon=n^{-bc}`$. Independently fair real mask answers give

```math
\Pr[d=0]=(1-2^{-h})^m\le e^{-m/2^h}\le\epsilon/8.
```

On that event the clocked procedure may do anything. The real separation test nevertheless has mean at least $`(1-\epsilon/8)(1/2+3\epsilon/4)\ge1/2+\epsilon/2`$ for large $n$.

## A different comparison for each address set

Fix one possible normalized correction set $S$. Let $T$ consist of the mask rows with a slot in $S$, including final answers but excluding comparison circuits. Thus $`|T|\le k`$. Put in $B$ all indices of directly addressed tags, the first indices of $T$, and both indices of each addressed comparison. Then $`|B|\le 2k`$.

For every matrix and tape, score zero unless the selected set is exactly $S$. Otherwise test separation using the actual common values at selected source and mask positions, computing selected comparison positions and the two tag vectors from the supplied array of answers. Parity outside the tags cancels. The procedure sees the unchanged printed formula throughout, even when the supplied answers are artificial. The score uses the same returned cut at both points.

In the comparison experiment keep answers on $T$ real and replace all other answers by independent fair bits. Fix the entire matrix and tape. The cut selection is now fixed. Condition on all differences between the strings indexed by $B$. This fixes every viewed comparison. In each column that contains no frozen bit, flipping the entire column within $B$ preserves those differences and is a measure-preserving involution. Independent such flips give a uniform orbit on at least $`h-k`$ free bits of each specified index in $B$. Consequently

```math
\Pr[\exists i\in B:\ d_i=1\mid\text{differences}]\le 2k\,2^{k-h}\le 1/2 .
```

The sign of agreement from the correction and the parity **inside** $B$ is positive whenever all those tags vanish. Its conditional mean is nonnegative. Outside $B$, tags are independent Bernoulli variables with parameter $`2^{-h}`$, independent of this conditioning. The remaining parity contributes the nonnegative factor $`(1-2^{1-h})^\ell`$ for $`\ell`$ selected coefficients there. So the comparison score is at most half the probability of selecting $S$. In particular this conclusion holds even when the addresses depend on the very rows later resampled by the decoder.

Sum these unconditional masses over the $Q$ possible sets, where $`Q\le(M+1)^k`$. The comparison experiments differ, but the selection probabilities still sum to one. Some fixed $S$ has real minus comparison score at least $`\Delta=\epsilon/(2Q)`$. No sampling conditional on a rare selector output is required.

## Turning the gap into a public test

Try all candidate sets. For each, freeze fresh uniform $`R_T`$. For the good set, with probability at least $`\Delta/2`$ the gap given these rows is at least $`\Delta/2`$, since the gap is at most one. Try all guesses for the selected common source and mask wires and the final answers on $T$. There are at most $`2^{2k}`$ guesses. At least one stays correct across all further resampling, since the old circuit and these rows are fixed. No guess of an entire auxiliary assignment is needed.

Call the remaining row matrix $A$ with $`p=mh-|T|`$ rows. Let $`D(A,y)`$ be the expected zero-or-one score of the clocked procedure with synthetic remaining answer bits $y$ and the guesses just described. One sample uses one fresh tape. At the good choices

```math
\mathbb E_A D(A,Aw')-\mathbb E_{A,y}D(A,y)\ge\Delta/2.
```

On a uniform challenge $z$, draw $`u\in\{0,1\}^p`$ uniformly. At zero return a fair sign. Otherwise sample $A$ subject to $`u^TA=z`$ by filling one selected row last. Draw a uniform $y$. Return $`(-1)^{u\cdot y}`$ on score one and a fair sign on zero. Averaging over $z$ restores uniform $A$ for each nonzero $u$. The correlation with $`(-1)^{z\cdot w'}`$ is

```math
2^{-p}\sum_{u\ne0}\mathbb E_{A,y}D(A,y)(-1)^{u\cdot(y+Aw')}
=2^{-p}\big(\mathbb E_A D(A,Aw')-\mathbb E_{A,y}D(A,y)\big).
```

The loss is polynomial since $`p=O_k(\log n)`$ for fixed clock and margin. This is the matrix trick of [Goldreich and Levin, Lemma 4 and its proof](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=5), here used pointwise. Their [Lemma 1](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) gives the list step. These are the author's posted text of the [STOC 1989 result](https://www.wisdom.weizmann.ac.il/~oded/gl.html), **ESTABLISHED**. No conjecture about one-way functions is used.

For an explicit clock let $`\rho=2^{-p}\Delta/2`$. Draw $r$ independent uniform challenge shifts with $`2^r-1\ge4|w'|/\rho^2`$, taking the least such $r$. Enumerate all guesses of the hidden signs on the shifts. For each coordinate use all nonempty subset sums shifted by its unit vector, multiply fresh predictions there by the products of the guessed signs and take a majority. With correct guesses, after multiplying by the true coordinate sign the votes have mean at least $`\rho`$ and are pairwise independent because distinct nonzero binary subset vectors are independent in pairs. This analyzes the correct list entry over unconditioned random shifts. Its failure probability is at most $`1/4`$ by the variance bound and a union bound. Check every resulting witness, even for a wrong set or guess.

Repeat whole frozen-row trials polynomially many times. For isolation, if a circuit has $N$ accepting inputs, try every width from one up to the input arity plus one. At a width with $`2N\le2^j\lt4N`$ the expected surviving count $`\mu=N2^{-j}`$ lies in $`(1/4,1/2]`$. Independent uniform affine rows give a second factorial moment at most $`\mu^2`$, hence singleton probability at least $`\mu-\mu^2\ge1/8`$. The reduction may visit every width without knowing which was good. This uses [Valiant and Vazirani, 1986, Lemma 2.1, Theorem 2.3 and Corollary 3.4](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=4), **ESTABLISHED**, in affine form by adjoining a constant one. Check against the original SAT instance throughout. Repetition gives the claimed probability. Exhaust finitely many small inputs, with any needed fixed padding before the reduction. All branches, including every failed isolation and all malformed replies, have polynomial cost.

## Initial independent comparison

I searched for partial solutions, Hamming approximation of witnesses, isolating one or two solutions, diverse SAT, adaptive leakage of a hard-core predicate, separation by a random parity, explicit affine witness isolation and two-point pruning. My initial assessment before consulting r1855 follows.

* The isolation and Fourier/list steps above are known. Neither begins with a separator on a formula containing its own auxiliary gates. Partial solution recovery such as [Gál, Halevi, Lipton and Petrank, Theorem 1](https://csaws.cs.technion.ac.il/~erez/Papers/partial.pdf#page=4) starts with correct witness bits. The cut supplies no such bits. Conversely a verified full witness or an efficiently recoverable partial solution on every promised input can be used to build a cut, with a second solution obtained by exclusion when the recovery applies to those instances too.
* [Dell, Kabanets, van Melkebeek and Watanabe, Theorem 3.4](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf#page=22) (31 December 2012 manuscript, [2013 journal version](https://www2.cs.sfu.ca/~kabanets/Research/isolation.html), **ESTABLISHED**) uses a randomized polynomial-size circuit transformation. Unique-witness retention $`p_1`$ and probability $`p_2`$ of failing to retain both on a doubleton must give $`p_1+p_2/2`$ above one by an inverse polynomial. Choosing the side of the cut fairly gives $`p_1=1/2`$ and $`p_2=(1+s)/2`$ at separation probability $s$, never strictly enough. The conclusion and converse are nonuniform. A polynomial-size SAT decider would supply perfect separation with advice.
* [Ben Daniel, arXiv:2609.29302v1, Propositions 3.10 and 3.11](https://arxiv.org/pdf/2609.29302v1#page=9) (24 September 2026, [ECCC TR26-246](https://eccc.weizmann.ac.il/report/2026/246/) posted 11 October) uses global pruning. A common success above $`3/5`$ by an inverse polynomial on one and two solutions suffices. Its $`1/2`$ threshold there needs four-solution inputs as well. For the lines test without a guarantee on the larger population, the required pair threshold for fixed $N$ is above $`N/(2(N-1))`$. A vanishing advantage over half need not cross it. Growing the tag universe changes the length charged to the guarantee. I do not infer impossibility of other uses of that argument.
* [Ben Daniel, arXiv:2610.11432v1, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/2610.11432v1#page=2) (8 October 2026) charges success by witness arity but needs explicit affine filters on all nonempty affine solution sets. Neither the arbitrary local nonlinear correction nor its doubleton promise supplies this. Both 2026 comparisons are **EXTERNAL-PREPRINT**, comparison only, with no verification of their proofs here. Their nonuniform conclusion cannot be silently used as a uniform search procedure.

No independent construction of a useful separator follows. Priority is open.
