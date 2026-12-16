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

Only the $x$ and $v$ values are computed in the formula. For each pair of distinct tags compute bitwise equality and its prefix conjunctions. In this first construction no wire records $d$ or any single activation bit. Use free variables $`a_i`$ and just these additional requirements, with both orders on every pair,

```math
a_i\Rightarrow x_{it},\qquad
\neg v_{ij}\lor\neg a_i\lor a_j .
```

Each tag that can be one has the all-ones string. All such tags are interchangeable under the equality tests, so the only extensions are $`a=0`$ and $`a=d`$. Both work, including comparisons between two inactive tags. They coincide precisely if $`d=0`$. Every other position agrees between the extensions.

These are actual proper clauses and parsimonious gate encodings. Force three pad bits to zero by forbidding each other triple. Pad shorter clauses by distinct fresh-to-the-clause positive zero bits. First remove repeated literals and tautologies, and encode deterministic gates by excluding every inconsistent local tuple. If needed copy equal inputs to distinct names by equivalence. Give each mask row the same fixed slots for copies of the selected input bits or zero and for an XOR chain. Its intermediate positions depend on that row and $w$ only. A variable input layout can instead be padded to those slots. Each comparison coordinate depends only on the bitwise differences of one pair of complete row strings. Use the direct ternary clauses above, with no gate mixing a tag and another variable. Force the old circuit output true. All gate names are fixed before sampling, even with a zero mask. Padding or unused source variables must not create free auxiliaries.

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

The loss is polynomial since $`p=O_k(\log n)`$ for fixed clock and margin. This is the matrix trick of [Goldreich and Levin, Lemma 4 and its proof](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=5), here used pointwise. Their [Lemma 1](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) gives the list step. These references are to the authors’ posted text of the [STOC 1989 result](https://www.wisdom.weizmann.ac.il/~oded/gl.html), **ESTABLISHED**. No conjecture about one-way functions is used.

For an explicit clock let $`\rho=2^{-p}\Delta/2`$. Draw $r$ independent uniform challenge shifts with $`2^r-1\ge4|w'|/\rho^2`$, taking the least such $r$. Enumerate all guesses of the hidden signs on the shifts. For each coordinate use all nonempty subset sums shifted by its unit vector, multiply fresh predictions there by the products of the guessed signs and take a majority. With correct guesses, after multiplying by the true coordinate sign the votes have mean at least $`\rho`$ and are pairwise independent because distinct nonzero binary subset vectors are independent in pairs. This analyzes the correct list entry over unconditioned random shifts. Its failure probability is at most $`1/4`$ by the variance bound and a union bound. Check every resulting witness, even for a wrong set or guess.

Repeat whole frozen-row trials polynomially many times. For isolation, if a circuit has $N$ accepting inputs, try every width from one up to the input arity plus one. At a width with $`2N\le2^j\lt4N`$ the expected surviving count $`\mu=N2^{-j}`$ lies in $`(1/4,1/2]`$. Independent uniform affine rows give a second factorial moment at most $`\mu^2`$, hence singleton probability at least $`\mu-\mu^2\ge1/8`$. The reduction may visit every width without knowing which was good. This uses [Valiant and Vazirani, 1986, Lemma 2.1, Theorem 2.3 and Corollary 3.4](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=4), **ESTABLISHED**, in affine form by adjoining a constant one. Check against the original SAT instance throughout. Repetition gives the claimed probability. Exhaust finitely many small inputs, with any needed fixed padding before the reduction. All branches, including every failed isolation and all malformed replies, have polynomial cost.

## Initial independent comparison

I searched for partial solutions, Hamming approximation of witnesses, isolating one or two solutions, diverse SAT, adaptive leakage of a hard-core predicate, separation by a random parity, explicit affine witness isolation and two-point pruning. My initial assessment before consulting r1855 follows.

* The isolation and Fourier/list steps above are known. Neither begins with a separator on a formula containing its own auxiliary gates. Partial solution recovery such as [Gál, Halevi, Lipton and Petrank, Theorem 1](https://csaws.cs.technion.ac.il/~erez/Papers/partial.pdf#page=4) starts with correct witness bits. The cut supplies no such bits. Conversely a verified full witness or an efficiently recoverable partial solution on every promised input can be used to build a cut, with a second solution obtained by exclusion when the recovery applies to those instances too.
* [Dell, Kabanets, van Melkebeek and Watanabe, Theorem 3.4](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf#page=22) (31 December 2012 manuscript, [2013 journal version](https://www2.cs.sfu.ca/~kabanets/Research/isolation.html), **ESTABLISHED**) uses a randomized polynomial-size circuit transformation. Unique-witness retention $`p_1`$ and probability $`p_2`$ of failing to retain both on a doubleton must give $`p_1+p_2/2`$ above one by an inverse polynomial. Choosing the side of the cut fairly gives $`p_1=1/2`$ and $`p_2=(1+s)/2`$ at separation probability $s$, never strictly enough. The conclusion and converse are nonuniform. A polynomial-size SAT decider would supply perfect separation with advice.
* [Ben Daniel, arXiv:2609.29302v1, Propositions 3.10 and 3.11](https://arxiv.org/pdf/2609.29302v1#page=9) (24 September 2026, [ECCC TR26-246](https://eccc.weizmann.ac.il/report/2026/246/) posted 11 October) uses global pruning. A common success above $`3/5`$ by an inverse polynomial on one and two solutions suffices. Its $`1/2`$ threshold there needs four-solution inputs as well. For the lines test without a guarantee on the larger population, the required pair threshold for fixed $N$ is above $`N/(2(N-1))`$. A vanishing advantage over half need not cross it. Growing the tag universe changes the length charged to the guarantee. I do not infer impossibility of other uses of that argument.
* [Ben Daniel, arXiv:2610.11432v1, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/2610.11432v1#page=2) (8 October 2026) charges success by witness arity but needs explicit affine filters on all nonempty affine solution sets. Neither the arbitrary local nonlinear correction nor its doubleton promise supplies this. Both 2026 comparisons are **EXTERNAL-PREPRINT**, comparison only, with no verification of their proofs here. Their nonuniform conclusion cannot be silently used as a uniform search procedure.

No independent construction of a useful separator follows. Priority is open.

## A shorter proof even with a named activation bit

I [froze the preceding argument](https://github.com/amcnamara/__research/blob/cd6f1e7694217776ebd0342a00b0446f79ab5172/branches/what-a-separating-parity-with-a-constant-correction-would-compute.md) before reading the target. Comparing the arguments led to the following simplification. It **removes** the random field tables, rank event and concentration step of r1855. It also removes the need to conceal individual activations as in my first proof. It cannot produce an advantage from the public clauses.

Let $`K\ge1`$ bound the number of positions in the correction. In this section $p$ denotes the activation probability. Set $`r=\lceil\log_2(2K)\rceil`$, $`p=2^{-r}`$ and $`m=2^r(bc+4)\lceil\log_2(n+2)\rceil`$. As above, round constants upwards. For each tag $i$ and each $`1\le t\le r`$ take $`K+1`$ independently masked answers. Compute their XOR $`X_{it}`$ and now give the activation $`d_i`$ its **own** AND gate. Use these constraints with no other wire depending on a tag,

```math
 d_i=\bigwedge_{t=1}^{r}X_{it},
 \qquad a_i\Rightarrow d_i,\qquad
 a_i\land d_j\Rightarrow a_j\quad (i\ne j).
```

Produce all individual mask circuits before computing any XOR between different masks. Every later common position depends only on the answers of one tag group. The tags are still exactly zero or $d$. On a unique payload the collision probability is $`(1-p)^m\le\epsilon/8`$. On a nonunique payload two different full assignments might both use zero tags. We will never rely on a relation between their values.

**Exposure.** For each possible full set $S$, freeze the mask rows whose private wires are in $S$. In each XOR block choose one row outside those frozen rows, for instance the first. Compare the true values of just these designated answers to independent synthetic bits. This is an analytic comparison on the same tape and the same actual printed instance. For a fixed matrix and tape, each $`X_{it}`$ is now fair and all are independent. Every selected prefix *within one mask calculation* stays real. A selected prefix in the subsequent XOR calculation, or an AND intermediate, is recomputed in the synthetic comparison.

At most $K$ groups are touched by selected tag or common positions, including the exposed mask wires. Condition on all additional bits except the designated synthetic bits. On the touched groups the agreement sign can depend arbitrarily on their whole arrays. If their tags vanish it must be one, because the two inputs agree there. The probability of any such activation is at most $`Kp\le1/2`$. This proves nonnegative mean **without conditioning on later gate values**. The parity on other tags contributes an independent nonnegative factor as before. The synthetic inequality is pointwise for each actual matrix and tape. Only now average with the indicator that the procedure chose $S$. Responding to all the gates of an inspected group is harmless in this step.

**Uniform cost when support varies.** For fixed $K$ the matrix decoder in the first proof applies to all $`rm`$ designated bits. Here is a sharper count using the one-row replacement idea of r1855. Order the designated rows separately for each $S$ and replace their answers one at a time. Write $`Q\le(M+1)^K`$ for the number of possible sets, and $`\beta`$ for the absolute difference of real and synthetic separation probabilities. Some choice of $S$ and step has absolute difference at least $`\gamma=\beta/(Qrm)`$, **including** the indicator of selecting $S$. Freeze all other mask rows and previous independent replacement bits. The signed conditional difference has absolute value at least $`\gamma/2`$ with probability at least $`\gamma/2`$ since it is in $`[-1,1]`$.

For each value of the one challenge bit, guess just the activation vector and values at the $S$ positions for the zero-tag extension. Changing to the second extension flips precisely the guessed active tags, giving the other $S$ values. The two guessed data blocks have at most $`2(m+K)`$ bits in total. For the true guesses these data do **not** vary with the remaining challenge row. Its private mask circuit has no position in $S$, and its downstream effects use only the substituted bit. In particular there is no need to guess every intermediate masked answer. The same assertion would fail if the chosen private row had a copied prefix classified as a later gate.

For each proposed uniform row $u$, run the actual clocked procedure on the resulting formula with fresh coins. Output zero on an address mismatch. Otherwise compute the two separation indicators $`D_0,D_1`$ using that one cut and the two guesses. Return $`(D_0-D_1)/2`$. Its correlation with $`(-1)^{u\cdot w'}`$ at the correct guesses equals the one-step conditional difference. Indeed evaluation on the true bit minus evaluation on a fresh fair bit is the signed half difference. Use both signs with the list procedure above. Try all address sets, all steps and all guesses, with $`O(1/\gamma)`$ repetitions of the frozen experiment to reach constant success. The time is polynomial in the formula size, the inverse gap, $Q$ and $`2^{m+K}`$ for enumerable cuts. The implicit normalization can use exact finite differences of order at most $`\max(1,K)`$ as in r1855 at cost $`M^{O(K+1)}`$.

Thus the search takes $`n^{O(K+1)}`$ time for inverse-polynomial gaps, including when the bound is $`K=O(\log n)`$. Indeed $`m=O(K\log n)`$, and a polynomial length bound with fixed exponent $b$ holds throughout that range. If the guarantee uses $`K(L)\le C\log_2 L`$, choose $`K=\lceil Cb\log_2 n\rceil`$ first. The constants from $b$ do not change the length exponent. This gives polynomial time for fixed support and only a quasipolynomial bound at logarithmic support. The conclusion for fixed support is unchanged. The example also explains the effect of a new gate naming the OR of all tags. That one position distinguishes the extensions automatically on this family and violates the single-group wiring condition.

### A collision control for the receiving algorithm

A sufficient test for the constructor in r1863 is a guaranteed inverse-polynomial absolute gap from the synthetic experiment **on each unique payload**, averaging over masks and tapes. An unconditional separation probability above half by an inverse polynomial on those draws is sufficient, counting collisions as failures. No observation oracle for this gap is supplied. To use the weaker average premise one needs a fixed usable lower bound on the gap and a specified family at polynomial length.

The distinction from averaging only over the two-word draws matters. The parity of all tags, with no use of the payload, has conditional separation

```math
 \frac{1-(1-2p)^m}{2(1-(1-p)^m)}
 =\frac12+\frac{(1-p)^m-(1-2p)^m}{2(1-(1-p)^m)} .
```

For fixed $p$ and $`m=\Theta(\log n)`$ this excess is inverse polynomial. Yet its true and synthetic unconditional scores are equal. At each fixed printed pair this deterministic test is either always right or always wrong. The per-formula promise of r1855 avoids the trap because its margin is specified before choosing $m$ and the collision loss is made smaller than that margin.

## What survives review of r1855

**Uniform implication sustained.** I also checked the [original argument at 1cc189a1d](https://github.com/amcnamara/__research/blob/1cc189a1d1723d016062ba010816c093bdd8d45f/branches/two-public-words-with-a-local-correction-to-the-cut.md) on its own construction. Here the following paragraph uses its notation, where $k$ is the tag width and $h$ the constant correction bound.

1. At the true address the $`k-1`$ augmented rows are independent uniform. Their coefficient rank is full with probability $`\prod_{j=2}^k(1-2^{-j})\gt1/2`$, by bounding the product below by one minus the sum of losses. Giving deficient systems score zero requires rank at candidate addresses only. All named products and running XORs after the coefficients are linear combinations of the products within a single row. A parity on common calculation wires disappears from the two-word score.
2. For $e$ independent exposed rows, the unexposed rows must complete a basis of the orthogonal hyperplane of the kernel direction $d$. The completion count does not depend on the nonzero direction in the exposed kernel. For each completion the independent remaining right sides and a fair choice of endpoint give the uniform point of the exposed solution coset. This justifies taking the ordered point independently of the unexposed coefficient rows conditional on $d$. If the inspected coefficient rows are dependent full rank is impossible.
3. A nontrivial product test has a coefficient on one row outside $`\{0,d\}`$. A uniform completion forces its mean sign to vanish unless the other rows span a subspace killed by that functional. In the quotient of dimension $`k-e-1`$ there is at most one such hyperplane among $`2^{k-e-1}-1`$. In the remaining directions all products contribute sign one. The eligible supports lie within single classes of equal columns. Summing the autocorrelations over each resulting subspace is nonnegative by coset squares. Removing zero costs one diagonal per class. These are exactly the two losses in (1) of the original.
4. Freeze generators of the exposed rows for a **fixed** address set, cut and early guesses. Polynomial interpolation gives simultaneous independence up to $`8k`$ distinct field arguments on the other rows. The centered moment bound counts only tuples without singletons. Its base-two exponent is at most $`-3k^2+O_h(k\log k)`$, from $`N\ge2^{k+1-h}`$ completions and tolerance $`2^{-k/8}`$. The effective dense coefficient array has at most $`k^2`$ bits including exposed products. With the correction address lists, tables and frozen guesses this leaves the stated union error for large $k$. Thus even a procedure examining all generator coefficients is covered. A dependence on private intermediate values not captured by those lists would break this step.
5. The hybrid uses the indicator *inside* the difference on the remaining uniform row. All other answers and selected early bits admit one fixed set of guesses for all row queries because the inspected early rows are omitted. Its threshold $`\epsilon/(4Am)`$ pays for all $A$ candidate early sets and $m$ possible replacements. There are polynomially many guesses because the number of remaining other bits is logarithmic in the source arity and the number of selected bits is fixed. This is the same conditioning principle as the independent reconstruction. The polynomial field construction and pair distribution differ.

**Off-promise behavior sustained.** Use one clock for calls including preprocessing, proposal generation, reconstruction and any evaluation on arbitrary assignments. In the optional conditional-mean version of r1855, Markov's inequality on full-rank draws bounds average timeout loss by $`\epsilon/8`$ at cap $`\lceil8H/\epsilon\rceil`$. This leaves expected agreement sign at most $`-7\epsilon/8`$ after counting deficient draws as zero. This version requires the stated bound on the complete proposal under that law. A cost measured only on successful or genuine assignment evaluations is insufficient. One can instead use a deterministic worst-case clock. Syntax fallbacks and bounded loops work even when an unpromised input would hang. Verify every candidate on the original clauses. Reconstruction by algebraic normal form is exact on the stated whole-cube promise. If an unspecified representation need only *exist on the two answers*, every division of that pair is already affine there. That weakening says nothing about the evaluations needed here.

**The signed consequence is a separate, positive verdict.** Grant the [original binary public layout](https://github.com/amcnamara/__research/blob/f22aa1956a8be7f165e39f23770ecb37a05e765a/branches/one-witness-from-the-average-over-forced-histories.md#one-activated-input), with the arity and two ordered offset lists, as specified in [the reader](https://github.com/amcnamara/__research/blob/8f26a52579c763bad6711f56e7a9bd87ae4a1e20/branches/a-signed-public-answer-without-knowing-the-selector.md#public-interface-and-comparison). Scan the old-name triple slots and signs against disabled offsets. The fixed gates introduce no additional clauses supported entirely on three old positions. Regenerate and check both lists, including marker bits. Read the two width fields and impose just the activated rows, retaining the special width-zero rule and every constant bit. This takes polynomial time. A syntactically invalid request can receive a fair response.

Use the verified search on the recovered source with those affine rows, leaving the answer unconstrained. Internal hash trials are fresh and do not alter the public law. Amplify until success is at least $`2/3`$ on **each** nonempty bucket. On success compute the requested power tag, mask and polarity, extend the signed instance and check the actual selected list. On failure use a fresh fair reply. For a forced history every verified word has the correct bit. Thus its signed correlation equals the probability of success, at least $`2/3`$. Dead and flexible buckets still have polynomial running time. The reader never tests whether a history is forced. This implication uses the prescribed layout. It does not reconstruct an arbitrary concealed matrix presentation or apply the original cut to the larger verification word.

Since the search gives one-sided randomized SAT decision, the class consequence under the cut hypothesis is $`\mathrm{NP}=\mathrm{RP}`$. The hypothesis remains open. There is no deduction from the external premise $`P=BQP`$ alone. The unconditional route through this result would additionally need to remove the randomness.

## Reconciliation with earlier results

I repeated the search for corrections, later versions and direct uses of Goldreich–Levin in two-witness pruning after the independent freeze. I compared the author's citations, the [ECCC release of the September paper](https://eccc.weizmann.ac.il/report/2026/246/), the two arXiv versions cited above and the project archive by the terms *correcting a parity*, *explicit affine witness isolation*, *separating two witnesses* and *junta*. I did not find a published direct implication with these uniform and proper-input guarantees. This is a finite search. **Priority remains unresolved.**

**Known or immediate.** The pointwise Fourier/list conversion and isolation are the established components identified above. Goldreich–Levin Theorem 1 itself is about a padded hard-core predicate. Its Lemmas 1 and 4 give the usable calculations once the distinguisher can be simulated without the missing payload. A list decoder does not supply that simulator. Similarly the [14 November 1997 Gál et al. manuscript](https://csaws.cs.technion.ac.il/~erez/Papers/partial.pdf#page=4), Theorem 1, requests $`N^{1/2+\epsilon}`$ jointly extendible variable values in an encoded CNF of $N$ variables. It gives no means of extracting them from a bit dividing two words. I use that manuscript only for comparison. The converse from verified SAT search to a cut is immediate by two calls with verification and amplification. Exclusion of the first word can be imposed by a clause circuit with deterministic auxiliary extension. Only original differing bits are needed for the output.

**Incomparable promises and resources.** A promised cut can act as a circuit-pruner on doubletons. Compile the circuit into proper clauses with unique extensions, then evaluate the resulting cut on the extension of each candidate and intersect its chosen side with the original acceptance condition. Compiling with a fixed polynomial overhead preserves an inverse-polynomial margin. This observation does not grant another witness count. Even mixing fair orientation with retaining everything with probability $t$ gives the Dell et al. quantity $`1-(1-s)(1-t)/4\le1`$. In the other direction an arbitrary pruning circuit may evaluate an arbitrary Boolean function of the candidate. Its affine-plus-small-correction representation is missing.

In the [September paper, Theorem 3.8](https://arxiv.org/pdf/2609.29302v1#page=8), the regional tests hardwire other witnesses as advice. Proposition 3.10 specifically needs, for fixed $N$ and inverse-polynomial $`\eta`$,

```math
 p_2+\frac{(N-2)^2}{2N(N-1)}p_N
 \ \ge\ \frac{N}{2(N-1)}+\eta ,
```

where here $`p_j`$ denotes singleton success at population $j$. The two-word promise alone supplies no term for $`p_N`$. Proposition 3.11 has the other thresholds above. [Theorem 3.13 and Corollary 3.14](https://arxiv.org/pdf/2609.29302v1#page=10) use a constant guarantee $`\epsilon`$ on nonempty affine sets through $`2^{\lfloor 2/\epsilon\rfloor}`$ solutions, or on all such sets. In particular this does not remove the need for more populations at a guarantee just above half. The [October paper, Theorem 8.2](https://arxiv.org/pdf/2610.11432v1#page=14) makes the resource exponent uniform in the construction parameters. Its promise-unique decider still has advice. Lemma 9.1 transfers it to SAT circuits. Theorem 1.1 assumes explicit affine filters with success at least $`2/n^{j/(j+1)}`$ for fixed $`j\ge1`$ on all nonempty affine inputs of large arity $n$. SAT circuits in the reverse direction can hardwire a perfect isolator via search. These comparisons separate the *guarantees*, with no claimed complexity-class separation.

**Local predecessors.** The [unrestricted pair test](https://github.com/amcnamara/__research/blob/c94d045725b4573211b45e8dcb8cb6c731dfc00a/branches/how-well-can-an-arbitrary-filter-separate-two-witnesses.md) uses other witnesses as advice. The [uniform training result](https://github.com/amcnamara/__research/blob/36daa0783918701cf9bfb85a125e7b5813f01b1d/branches/training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md) controls total variation under a circuit's own output law. Missing every preimage of an output of mass $`2^{-n}`$ can cost only $`2^{-n}`$ in that distance, while the accuracy budget is charged in unary. In either direction a promise of arbitrary retention and a promise of a bounded correction are different. Verified SAT search suffices for the pair *operation*, and gives the decision circuits, without establishing a converse from joint statistical approximation on rare outputs.

**Strict extension of a named local test.** The [single-parity construction at 58fa396c5](https://github.com/amcnamara/__research/blob/58fa396c5c621f7ebea783a3ea79c05174cc2579/branches/a-single-parity-separating-two-hidden-public-words.md#the-physical-mixed-gate-control) already has a three-position nonlinear counterexample to its dummy comparison. On its tag-width-five test, the quadratic bit succeeds on $`800/1024`$ true pairs against $`544/1024`$ dummies. A nonlinear monomial on two independently variable coordinates cannot equal a parity on the full cube, by its nonzero second difference. Thus the class of permitted returned functions has strictly enlarged, at the same uniform search conclusion. This is a change of admissible input to the reduction. At the level of existence, successful search also supplies simple parity cuts. I do not claim strictness over the earlier *separately assumed bounded decomposition* test. A gate address can select a mask-dependent prefix parity, for which that decomposition was not supplied.

## Verification boundary

[HiddenEqualityCut](https://github.com/amcnamara/__research/blob/cdbd3f5615641797b79d15621fde562c251d97f8/lean/HiddenEqualityCut.lean) verifies the finite parts. The [search capture](../metrics/lean-search-benchmark/captures/a-correction-that-reads-differences-between-hidden-rows.json) asked for difference observations. The retrieved common-pool coefficient and sign-distance identities lack a selectable, arbitrary function of the touched tags. The checked $`\mathrm{comparison}`$ allows the full array on that group. Set its visible hit predicate to equality with zero after translating the target. For the first construction use the free columns for the group alphabet and the fixed columns for eligibility. For the shorter construction use the $r$ XOR answers, fixing the other raw answers in each block. This change of variables is bijective on the designated answers. Every selected common intermediate is then a function of the corresponding group array. Outside that group sum only over parity-selected tags.

The declarations `twoExtensions` and `visibleGate` characterize the two logical tag systems. `comparison` proves the nonnegative agreement sum. `selectedGain` uses separation minus agreement, reversing this sign. It proves the unnormalized Fourier gain for a selector depending on all data, including the tape. Use full synthetic arrays with unused positions ignored to give every set the same sample space. Summing over unused positions multiplies both sides equally. The exact clause compiler, identification of independent letters, row simulator, cost, list recovery, machine clock and signed printer remain mathematical links. This is **partial** Lean coverage.

I replayed [the new checks](https://github.com/amcnamara/__research/blob/66b057e328bd1a191e56fd79dfea4c22bfaf3755/experiments/checking_a_cut_with_its_activation_bits_in_the_clear.py) in a clean archive of `66b057e32`. The small proposal takes only the supplied clauses and a coin. It enumerates the three source and three tag bits and propagates in a known layout. Its dense coefficient array and addresses use all clauses. The bounded pilot leaves the growing construction open.

* The 93-position proper inputs give 296 pairs over 512 layouts. All 8,649 ordered address pairs leave a designated answer in each XOR. On 1,536 choices there were 170 different full correction sets and 74 distinct early sets. The aggregate separation was $`37/64`$ against synthetic $`4975/24576`$. The maximum synthetic numerator was 28 over 64. Counting only noncollisions moved the *same* all-tag parity from $`7/16`$ to $`28/37`$, whereas a uniformly chosen parity stayed exactly fair on every pair. A cut using the OR of all three tags separated the real pair with all three active while its forced two-coordinate reconstruction failed.
* The signed exercise uses one controlled challenge row and exact small averages, then a shifted list and original verification. It tests all eight unique three-bit sources. In the first draft two satisfying full words were assumed to share the original word. A two-word source with both tags dormant exposed that error. The corrected pilot handles that promise using a differing original coordinate. Nonunique inputs never require that inference in the proof.
* On 288 signed histories with 271 physical positions, the direct pilot returned words on 96 of 148 forced histories. It missed 52 forced histories on which several words gave the same answer. Trying width-one rows, sufficient for this population bound of two, gave verified words on **all 148 forced and 26 flexible** histories. No word was reported on 114 empty histories. Repeated markers, out-of-range candidates and seven bad replies including a timeout sentinel were rejected. These finite checks cache repeated payloads. They leave the asymptotic success rate and enforcement of an untrusted clock to the written argument.
* At `1cc189a1d` I replayed [the original tests](https://github.com/amcnamara/__research/blob/1cc189a1d1723d016062ba010816c093bdd8d45f/experiments/check_a_corrected_cut_on_a_hidden_line.py) from a separate clean archive. They reproduce 2,520 completions, 1,966,080 coset tables, 16,256 implicit checks, 35,868 mixed evaluations and the four forced signed successes. The older parity test also exposed the larger 29,551-position layout. The unrestricted pair test checked all 8,128 address pairs at seven bits. The training replay checked 2,448 kernel cases.

For the Lean files I used Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and trust zero. The four new declarations and the original `LocalPairCut.nonnegative` and `LocalPairCut.charge` each printed only `propext`, `Classical.choice` and `Quot.sound`. Reproduce from the repository root with the existing sibling math environment.

```sh
for rev in 1cc189a1d 66b057e32
do
  tmp=$(mktemp -d)
  if [ "$rev" = 1cc189a1d ]
  then
    proof=LocalPairCut
    test=check_a_corrected_cut_on_a_hidden_line
  else
    proof=HiddenEqualityCut
    test=checking_a_cut_with_its_activation_bits_in_the_clear
  fi
  git archive "$rev" experiments "lean/$proof.lean" lean/lean-toolchain | tar -x -C "$tmp"
  python3 -B "$tmp/experiments/$test.py"
  (cd ../math && lake env lean --trust=0 -DwarningAsError=true "$tmp/lean/$proof.lean")
done
```

**Reopen** on a uniform construction of the promised cut, a proved nonzero gap under the charged synthetic comparison for every unique source, an actual adverse dependency in either reduction, or a cited prior yielding the same uniform guarantee without extra inputs. The alternative proof and the checks change the comparison. The operation in BIAS remains open.
