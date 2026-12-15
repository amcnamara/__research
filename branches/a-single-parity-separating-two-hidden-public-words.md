# A single parity separating two hidden public words

December 15, 2026. Family 947, BIAS, r1855. Here is a different sufficient operation for a **uniform** signed answer on [the original public trials](a-signed-public-answer-without-knowing-the-selector.md#public-interface-and-comparison).

Give a uniform algorithm a proper ternary formula with exactly two satisfying words. It sees every clause. Let it propose one affine bit of the entire assignment. Ask that the bit take different values on the two words with probability at least $`1/2+L^{-\nu}`$, for some fixed $`\nu\gt0`$ at every sufficiently large description length $L$. The algorithm need never give either value. It need never identify a surviving word. An independent uniform parity gives exactly half.

**Such a polynomial-time proposal algorithm would imply $`\mathrm{NP}=\mathrm{RP}`$.** In particular it would supply a signed reader even on rare positive inputs, with a polynomial worst-case clock including setup. Conversely uniform verified search immediately supplies proposals. Search for two words, excluding the first by a circuit once it is found, and use a coordinate of disagreement. Amplify the success of the searches to any fixed constant close to one. Fall back to a random parity on failure. This makes the stated advantage a target of the same strength at the level of existence. I have no such algorithm on all two-word formulas.

## Why this assumption

[Ben Daniel, September preprint v1, Proposition 3.11](https://arxiv.org/pdf/2609.29302v1#page=10) compares one and two witnesses using points and lines. [The October preprint v1, Sections 8 and 9](https://arxiv.org/pdf/2610.11432v1#page=14) charges advice in the affine-filter reduction and its SAT transfer. The [fixed-layout pair argument](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#a-direct-pair-argument) already gets a nonuniform consequence above one half on exactly two witnesses, with arbitrary retention circuits. The [uniform training argument](training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md) gives inversion averaged over a sampler's own outputs.

In the present argument both words have the **same unknown payload**. One affine bit cancels the common information. The separating direction of the proposal can be read on dummy assignments. To remove the proposal's dependence on the description, we sample descriptions conditional on one *known* row. The direction and the row need not be independent. We grant [Goldreich and Levin, Theorem 1 and Section 4](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) for heavy parity decoding, including their comparison with several hidden bits. No training examples, outside witnesses, fixed favorable tape or tests for uniqueness are needed here.

## The actual proper clauses

Start with a proper formula $F$ on $`n\ge3`$ positions with a unique word $x$. Write $`\bar w=(1,w)`$. Draw two independent uniform $`k\times(n+1)`$ binary matrices $A$ and $B$, including their constant columns. Introduce $k$ new primary bits $t$. Compute on the payload alone

```math
 a=A\bar w,\qquad b=B\bar w,\qquad b'=b+[a=b]e_0 .
```

Here $`e_0`$ flips the first position. The two choices are always different. Use the unit coordinate readings and the XORs of every two distinct coordinates. For each reading $f$ put $`T=f(t),P=f(a),Q=f(b')`$. Keep the two clauses

```math
 (T\vee\neg P\vee\neg Q)\quad\text{and}\quad
 (\neg T\vee P\vee Q).
```

They say that $T$ equals one of the two payload readings. These are the only comparisons between the blocks. There is no output bit saying which choice was made.

In detail, use a fresh bit even for a dot product that is a constant or a single literal. Use binary XOR chains, equality bits, their AND and the correction XOR. Each binary gate has distinct inputs. Impose its truth table by excluding wrong triples, or use the three usual clauses for AND. Pad short clauses in every sign on fresh-to-the-clause positions without adding variables. Pair readings on $t$ have their own pure XOR gates. A unit reading uses the tag bit directly. Every clause has three distinct names. All extra words are deterministic given $`(w,t)`$. With

```math
 N\le n+3k+2k\max(1,n-1)+3\binom{k}{2}
```

positions the construction fits a fixed polynomial description bound. In this count there are $k$ tag bits, at most $`2k\max(1,n-1)`$ bits for the dot products and $`2k`$ bits for equality and repair. There are at most a constant times the number of gates and readings in new clauses. One can sort and omit repeated clauses.

If $`t\ne a`$, take a coordinate $i$ with $`t_i\ne a_i`$. It must agree with $`b'_i`$. On any other coordinate $j$ differing between the two choices the pair XOR is fixed, so $`t_j=b'_j`$. On the remaining coordinates the unit tests suffice. Thus the only satisfying tags are $`a,b'`$. There is one proper assignment for each, including all auxiliary coordinates. The proof uses no structure of the unique original word.

## A public statistic on the proposal

Allow either explicit coefficients or a total evaluation procedure frozen by one tape. Require the affine property on **all strings** of the new arity. For the latter interface make $`k+1`$ evaluations with that same tape. Put zero on all common positions and fill the tag bits and their XORs as if the tag were zero or one of the $k$ unit vectors. Take differences from the zero reading to obtain $`c\in\mathbb F_2^k`$. Since only the tag block varies and its encoding is linear, the two true outputs differ by

```math
 c\cdot(a+b').
```

The algorithm and the dummy calls only use the constructed clauses and positions. The input may equivalently be supplied as the [signed public offset lists](a-signed-public-answer-without-knowing-the-selector.md#public-interface-and-comparison), using the original source names for the cut. The same reasoning allows a uniform public preprocessing operation tailored to this specific pair construction. Even supplying both matrices, the pure gates and their partition at that stage costs nothing hidden.

Choose $`k=\lceil C\log_2 n\rceil`$. The description length $L$ of the constructed instance, even counting the two public lists if used, lies between $n$ and $`n^g`$ for sufficiently large $n$ and a fixed $g$ independent of the constant $C$. To see this, use $`k\le n`$, canonical proper input without redundant clauses and the fixed polynomial layout. Choose a known inverse-polynomial advantage $`\epsilon\le n^{-\nu g}`$ and choose $C$ large enough that $`2^{-k}\le\epsilon/4`$. For example take $`\epsilon=n^{-\lceil \nu g\rceil}`$ and $`C=\lceil \nu g\rceil+2`$. The order matters. An exponentially small excess at large tag width would not suffice.

Include setup, random choices, parsing and the joint dummy computation in a known polynomial mean bound $H$ on this experiment. A total polynomial-time algorithm automatically qualifies. Stop the whole call after $`\lceil4H/\epsilon\rceil`$ steps and use zero direction on timeout or malformed output. This also works with just the average bound over the random matrices and tape for each unique $F$. There is no promise at all on other payloads. A clock on evaluations **only at satisfying words** would be insufficient. Calls never need to find or recognize such a word.

The chance of a lost success is at most $`\epsilon/4`$. Replacing $`b'`$ by $b$ in the analysis alone costs at most $`2^{-k}`$, even though the output was selected using the entire description. Hence for the capped result and $`D=A+B`$,

```math
 \mathbb E\,(-1)^{c\cdot D\bar x}\le-\epsilon .
```

The zero direction contributes nonnegatively. For some fixed nonzero $j$,

```math
 \mathbb E\,[c=j]\,(-1)^{j\cdot D\bar x}
 < -\rho,\qquad \rho=\epsilon\,2^{-k-1}.
```

There are only $`2^k-1`$ nonzero directions. This step freezes a candidate index inside the test, **without** freezing the proposal.

## Simulating the row and returning the signed bit

Sample $j$ uniformly from the $k$-bit strings, failing the attempt on zero. At a requested $`r\in\mathbb F_2^{n+1}`$ sample every row of $A$ and $B$ freely except the row of $B$ at one fixed nonzero position of $j$. Fill that last row by XOR so that $`D^\top j=r`$. This is exactly uniform on the fiber by the unique completion. With $r$ uniform, both whole matrices have their original independent law. The response is the bit $`[c=j]`$ after constructing the clauses and making the capped calls. It uses no hidden parity. The Walsh coefficient of its expectation at $`\bar x`$ is exactly the left hand side in the last display for that $j$.

Use [the shifted list with verification](when-an-unsigned-public-time-signal-gives-the-answer.md#paying-for-the-clock-and-returning-a-signed-answer) at threshold $`\rho`$ on this random bit. Use fresh coins for every call including repetitions. There are $`O((n+2)^2/\rho^2)`$ calls per attempt, by taking $`2^\ell-1\ge4(n+2)/\rho^2`$ with minimal $\ell$ up to one extra bit. At the correct guess of the $\ell$ parities, the shifted and unshifted votes recover all bits together with probability at least $`3/4`$. Pairwise independence suffices. Comparing signs with the unshifted vote handles a negative coefficient. The correct direction has sampling probability at least $`2^{-k}`$. Check the leading constant and every original clause for all candidates until success. This gives verified inversion on a unique payload, with polynomial cost and inverse-polynomial probability.

For the public request, read the two offset lists, check them and impose precisely its activated rows on the source, including their right sides. Use deterministic parity prefixes and pad all signs for narrow clauses as before. On this proper body with $l$ names choose a further uniform number of affine equations by drawing $`\lfloor\log_2(l+1)\rfloor+1`$ bits and declining if the number exceeds $`l+1`$. These are independent isolation coins. On $M$ survivors the width $`\lceil\log_2 M\rceil+1`$ has mass at least $`1/(2(l+1))`$. The mean count at this width is in $`(1/4,1/2]`$. Pairwise independence and subtraction of the expected number of ordered collisions give probability at least $`1/8`$ of a singleton. Every extra gate extends uniquely. The proper exit from this step is the payload used above. Small exceptional arities can be checked exhaustively. A cap and a final independent verification apply even on a nonunique or empty body.

All arities are bounded by known polynomials. Repeat sufficiently many times for success at least $`2/3`$ on any nonempty requested bucket. On success restore the original word, evaluate the actual power mask and polarity and check the full chosen signed extension. On failure toss a fair coin. On **every** forced history the signed correlation is at least $`2/3`$. This includes both signs and therefore the joint law with its extra mass at width zero. Flexible and dead histories also obey the polynomial cap. There is no need to query the original reader under a changed hash law. The alternative hypothesis here is a procedure on proper clauses which the construction may run afresh. The same isolation and verification starting from arbitrary proper SAT prove the one-sided class consequence. Derandomization for an unconditional equality with $\mathrm P$ is a further step.

## Which part of the proposal matters

An equivalent observable for the proof is the difference of two cuts on **candidate** tags. Write $`z=(a,b)`$ before collision repair, and let $`P_R(z,w)`$ be the separation indicator after repair, as a function of candidate tags and a candidate common payload. Here $R$ denotes the whole matrix pair and the capped tape. Use the pure tag gates at the two proposed tags. Fill the common names by evaluating their gates on $w$. Nominal candidates need not pass the mixed clauses. They are probes of a total cut.

For each fixed $R$ and $w$, independent uniform tags give mean separation at most $`1/2+2^{-k}`$. Indeed before repair this is $`2p(1-p)`$ for the density $p$ of the retained tags. Thus the gap of true tags over random ones at $x$ is at least $`\epsilon/2`$. The observation still suffices if after capping one has a known polynomial-length decomposition

```math
 P_R(z,w)=\sum_{i=1}^J F_i(R,z)G_i(w),
 \qquad |F_i|,|G_i|\le1,
```

with polynomial-time sampling of bounded responses of expectation $`F_i`$. The functions $`G_i`$ need never be evaluated and must be independent of the matrices and tape. Signed bounded coefficients with polynomial total scale just divide the advantage by that scale.

Indeed expand each $`F_i`$ on the $`2k`$ proposed tag bits. Subtraction of the independent mean deletes the zero mode. Some index $i$ and nonzero vector $`(s,t)`$ give absolute correlation at least $`\epsilon/(2J4^k)`$ between the Fourier coefficient of $`F_i`$ at that vector and

```math
 (-1)^{(A^\top s+B^\top t)\cdot\bar x}.
```

Simulate the coefficient by sampling independent tags and multiplying by their character. Fill a pivot as before, this time among both matrices. Try the polynomial number of indices and verify each candidate. In particular the common part may be any additive bit under XOR, even if its computation on the unknown word is difficult. More generally, constant ordinary **real** degree of the separation indicator in the original $n$ payload bits, after substitution of the common gates, suffices. Expand in the parity basis of that degree. Each coefficient is sampled on a uniform trial payload by evaluating the two proposed cuts. This example requires a bounded total implementation on those calls. Low degree just in the auxiliary coordinates is a different condition.

### An exact price for several affine rows in this test

A procedure may return a whole affine system, retaining words satisfying all rows. Restrict their linear parts to the tag encoding, and let $U$ be their span in $`\mathbb F_2^k`$, of rank $r$. If exactly one real word passes, some induced parity differs. Sample $c$ uniformly in $U$ including zero. Before collision repair,

```math
 \mathbb E_{c\mid U}(-1)^{c\cdot D\bar x}
   =[D\bar x\in U^\perp].
```

Subtract the contribution $`2^{-r}`$ of $c=0$. Averaging gives the preceding negative-coefficient argument if the probability of retaining exactly one on the pair experiments exceeds $`\mathbb E(1-2^{-r})`$ by a fixed inverse polynomial absorbing the repair cost. The statement uses the **capped** procedure or charges losses on both terms. For example with at most two rows a guarantee above $`3/4`$ by an inverse polynomial suffices. The threshold for this comparison is attained to within the collision cost by simply imposing $`t_i=a_i`$ on the first $r$ coordinates for any fixed $`1\le r\le k`$. It keeps the first word and separates with probability $`1-2^{-r}+2^{-k}`$. The unknown right sides are legitimate common names in these affine tests.

This gives an obstruction for this particular reduction with unrestricted cuts. On this family even the rule testing $`t=a`$ succeeds identically. It does not need to find $a$ from the public input. It reads the values on the word to which the cut is applied. Requiring an affine representation only on the two actual points imposes no restriction either.

## The physical mixed gate control

Write $`d=a+b'`$ on the hidden word. On general proper inputs, adding a single nonlinear product to the cut can already defeat the comparison on this family. The bit

```math
 t_0+t_1+t_1 a_0+t_1 b'_0
```

differs between the two words precisely when $`d_0\vee d_1`$ is true. Its separation probability is $`3/4+2^{-k}`$ for $`k\ge2`$. With zero common dummy positions the score becomes $`1/2+2^{-k}`$. On the [actual printed verifier](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py) even an **affine** bit of *all verifier positions* can perform the nonlinear test. The first binary field square allocates the two required products as named AND outputs. They exist even though symmetric cross products cancel in the square. The hypothesis concerns the proper **source** word, including every source auxiliary. It must not be applied to the larger verifier word in this way.

[The pilot](../experiments/check_one_affine_response_on_a_signed_pair.py) uses propagation on clauses sharing three names and chooses the first unresolved coordinate with an extra affine offset from fixed names. This is a restricted calculation, with no assumed success on hard instances.

- With three payload bits and tag width two, all $`16^4`$ matrix pairs give induced directions one and two on $`49\,152`$ and $`16\,384`$ cases. Their unnormalized signed sums before repair are both $`-16\,384`$. Both conditional row lists return the true word five. Independent tag tests at widths one through five check $`37\,448`$ possible tag settings against actual clauses. At width five, among $`1\,024`$ pairs the two-row and quadratic tests each score $800$, with dummy scores $400$ and $544$.
- On the supplied $`271`$-position outer trials, the two different singleton buckets and both polarities gave the four correct signed completions. Both empty trials and the two flexible trials took the fair fallback. One of $24$ seeded attempts with a fresh isolation and guessed direction verified a survivor. This is a program check, not an estimate of the guaranteed success.
- On $16$ proper source names and $`29\,551`$ verifier positions, both polarities at each of $16$ pairs of raw tag values retained both words. The four-name affine bit on the expanded verifier always separated them. Each of the $64$ words passed the actual signed check with $`114\,537`$ active clauses. The row here fixes an already true payload bit. These are specified histories, separate from the random matrix comparison.

[The construction and row sampler](../experiments/separating_two_public_words_by_one_affine_response.py) leave the proposal as an argument. [Lean](../lean/HiddenWordDifferences.lean) checks `onlyTwo` for the pure readings, common-bit cancellation, the finite negative-coefficient step and uniqueness of the pivot bit. The cost, program trace, probability estimates and class implication above are mathematical. Replay from the repository, with the pinned Lean 4.19 sibling and the standard axioms only.

```sh
python3 -B experiments/check_one_affine_response_on_a_signed_pair.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/HiddenWordDifferences.lean)
```

Producing a useful cut on all the required proper inputs remains open. This argument makes no priority claim or unrestricted lower bound.
