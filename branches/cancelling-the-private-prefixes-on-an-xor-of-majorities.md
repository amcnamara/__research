# Cancelling the private prefixes on an XOR of majorities

December 17, 2026. Family 947, BIAS, r1875. Compare the [genuine signed pair and the substituted score](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) at $`c=1`$. All raw measurements are independent uniform on **all old names**, including every gate used to compute a majority.

I get an unconditional obstruction for readers of limited binary degree in a collection of independent input signs. It leaves the running time and every other input dependence unrestricted. The degree required for the larger constant on every genuine pair is at least $`\Omega(\sqrt m/k^3)`$, even for an implicit evaluator tested on sparse dummy assignments. The proof uses the new XOR of majorities bound. The degree restriction is essential to the argument. The majority gates here can themselves be evaluated in polynomial time.

## The old source and access test

Use the [prescribed public sizes](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). Put $`R=k^2`$, and take $`\ell`$ odd of order $`m/k^6`$, with a small absolute constant. Put $R$ disjoint blocks of $`\ell`$ pins in the old formula. Write $Y$ for all their independent uniform signs. In each block compute the majority of the pinned bits and require the complete functional extension of every gate. For example use a binary counter of $`\lceil\log_2(\ell+1)\rceil`$ bits, adding one input at a time with XOR and AND gates, then compare the fixed threshold. Keep a separate old name at each final output. This uses $`O(R\ell\log\ell)`$ names. Set leftover old names to zero. Complete proper ternary padding uses all sign patterns of the extra arguments, so there are no choices added by padding. The constant in $`\ell`$ ensures that the construction fits $`\lfloor m/k^3\rfloor`$ old names. There is exactly one old word for every $Y$.

Now use the actual guard, measurements, address, protected gates and late randomness. Fix the ordering of names, polarity, and order within and among clauses independently of $Y$. This includes a random signed shuffle. Keep a common slot for every coefficient and prefix as in the generator. The measurement coefficients and late choices can be revealed in full. They are independent of $Y$. Only the original pin literals vary with $Y$, each as a bit or its complement. The full list is supplied as usual. No values of internal gates are supplied.

Fix any constant $h$. First consider a reader reporting the physical linear mask, at most $h$ position indices, and the Boolean table on those positions. Use a fixed encoding of the latter two with $`O_h(\log n)`$ bits, where $n$ is the number of printed names. Invalid descriptions may use a fixed fallback. The test is that for every fixing of the remaining data and reader coins, **each output bit**, as a function of $Y$, is a polynomial over the binary field of degree at most
```math
                         D=\lfloor\sqrt{\ell}/8\rfloor.
```
This need only hold on this family of prints. We include all trials used in the unconditional score calculation, without conditioning on the public tests passing. An error allowance is given below. Different coordinates, tapes, masks, public parameters and permutations may use unrelated polynomials. Intermediate computations need not have bounded degree.

For each such reader the signed difference satisfies
```math
   \left|\mathbb E S_{\rm act}-\mathbb E S_{\rm syn}\right|
       \le 2^{O_h(k)}(3/4)^{R/2}.                                      \qquad (1)
```
Here the signs are one for no separation, minus one for separation, and both trials use the earlier convention of scoring zero without distinctness of the ordered hits. The result averages over the old pins as well as all the original random choices. It bounds the absolute value **after** taking the signed average.

## A second measurement of the same bit

Grant [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, version 2, Theorem 1](https://arxiv.org/pdf/2609.28839v2#page=2) on the uniform cube. Write $`M(Y)`$ for the $R$ majority outputs. For any binary polynomial $f$ of degree at most $D$ and any subset indicator $v$,
```math
 \left|\mathbb E_Y(-1)^{f(Y)+v\cdot M(Y)}\right|
      \le (4D/\sqrt\ell)^{|v|}\le2^{-|v|}.
```
Freeze the blocks missed by $v$ and average afterwards. At zero use the bound one.

Allow any nuisance $`B(Y)\in[-1,1]`$. For a uniform binary $R$-vector $P$, let $`f_P`$ be an arbitrary family of polynomials of this degree. Then
```math
\begin{aligned}
 \left|\mathbb E_{Y,P} B(Y)(-1)^{P\cdot M(Y)+f_P(Y)}\right|^2
 &\le \mathbb E_Y\left(\mathbb E_P(-1)^{P\cdot M(Y)+f_P(Y)}\right)^2\\[0pt]
 &= \mathbb E_{P,P'}\mathbb E_Y
      (-1)^{(P+P')\cdot M(Y)+f_P(Y)+f_{P'}(Y)}\\[0pt]
 &\le \mathbb E_{P,P'}2^{-|P+P'|}=(3/4)^R .
\end{aligned}                                                        \qquad (2)
```
Independence of $B$ from $P$ is the entire point of the reservation. In particular one need not ask a random dense measurement to miss the intermediate gates. Their readings may have high degree in $Y$.

## From reported bits to the paired calculation

Use the [original signed score](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). Write $`t=b+l=26k`$ and $Z$ for the actual measured address of length $t$, consisting of the root and the varying low suffix. The markers vanish. For a **fixed** proposed support $J$ reserve an untouched chain in each of the $t$ measurements, before looking at the pin values or the coefficients. Avoid every chain touched at an internal gate, answer or copy by $J$. There are $`s+2>h`$ summands per measurement at large sizes. For each proposed $z$, solve for the reserved answers to make the address equal $z$. Use these answers in the summations and recompute downstream. At $`z=Z`$ this gives the actual word pair. Uniform independent $z$ gives exactly the synthetic score, since the map from replacement answers to the aggregates is a bijection for each fixed input.

Consider one possible encoding $e$ of the support and table, with linear mask $a$ still free to depend on the input. Write $`F_e(z)`$ for the candidate signed score including the indicator that this encoding was reported. The score is zero if the ordered hits are not distinct. On the other draws use the two candidate endpoint computations, including dormant and failed public trials just as in the signed estimate. For this encoding the difference is the expectation of
```math
  2^{-t}\sum_z\sum_{v\ne0}(-1)^{v\cdot(Z+z)} F_e(z).
```
This follows by expanding the indicator of equality. The expression is zero for constant fallback scores at nondistinctness as required by that convention. Sum over all encodings.

Fix $`e,z,v`$ and choose a coordinate where $v$ is one. Let $P$ consist of the coefficients of the **final** majority outputs in the corresponding reserved chain. Freeze everything except $Y$ and $P$. Their independence is unchanged. In particular do not restrict $P$ using a later success or validity test.

* The measured sign $`(-1)^{v\cdot Z}`$ is $`(-1)^{P\cdot M(Y)}`$ times a sign independent of $P$. This absorbs the coefficients of **all other old names** including intermediate majority gates, repeated inputs and the constant.
* All selected positions of the candidate pair are independent of $P$ for fixed $Y$. Before the reserved answer the unvaried summands have not changed. The answer now used in the sums is determined by $z$, the marker and those other summands. Thus even a tap on an intermediate sum after that answer is independent of $P$. Internal readings of the varied chain and its copies were avoided. The odd powers, auxiliary checks, further address rows, internal late gates and every array value depend on the candidate address and frozen choices. The correction sign with the specified table is part of $`B(Y)`$.
* The ordinary parity contributes $`(-1)^{a\cdot\Delta_z}`$. All positions common to the two words cancel. The physical change $`\Delta_z`$ on array positions is fixed independently of $P$ and $Y$, as is the distinctness convention. Thus this sign has an exponent of degree at most $D$. The input-dependent output mask is the one on the unchanged public instance.
* Expand the indicator that the reported description equals $e$ as the uniform average of all binary characters of the XOR with $e$. Each exponent is a linear combination of output bits and constants. Adding it preserves degree $D$. This step fixes the support in the proof and charges its dependence on the observed input.

The remaining sign $`(-1)^{v\cdot z}`$ is constant. Apply (2) and average the frozen choices. Summing the polynomial number of descriptions and the $`2^t-1`$ modes proves (1). The support can be chosen using the entire print. The event that a particular support was chosen was never conditioned on.

## Implicit evaluations and errors

The [implicit version](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice) needs the degree condition only on answers at fixed dummy words of weight at most $`\max(1,h)`$, with **one shared reader tape**. These answers give all coefficients up to that degree in the algebraic normal form on the word variables by linear combinations over the binary field. Their binary degree as functions of $Y$ is therefore still at most $D$.

Let $I$ be the union of variables in the reported nonlinear monomials. The event $`I\subseteq S`$ is the simultaneous vanishing of coefficients on every nonlinear monomial not contained in $S$. Its indicator is an average of parity signs of those coefficients, of total absolute weight one regardless of their number. Use
```math
 \mathbf1[I=J]=\sum_{S\subseteq J}(-1)^{|J|-|S|}\mathbf1[I\subseteq S].
```
The price per support is at most $`2^h`$. With $I$ fixed each correction sign at prescribed local bits is already a parity of coefficients. Alternatively fix the entire local table by the same character expansion. For $`|I|>h`$ use the zero cut. Its indicator is one minus the sum of the valid indicators. Only polynomial total weight is used. On a promised evaluator this is exactly its action everywhere. No test of the general promise was required.

A coupled replacement of the entire report, or of all needed dummy answers, with mean disagreement probability $`\eta`$ costs at most $`4\eta`$ in (1). On agreement the same signs and the same reservations are used. Individual errors can thus be union bounded over the bits or dummy calls. For instance probabilistic polynomial approximations at sufficiently small inverse polynomial error per bit suffice, provided the entire replacement is obtained by fixing independent extra coins and then has the required degree in $Y$. The error need only be paid once before expanding supports and modes.

## The absolute constant on the printed family

Apply the [simultaneous signed estimate](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) separately at each old source. It gives $`\mathbb E S_{\rm syn}\ge-A_4\sqrt k/m`$. If every sufficiently large promised print had the higher guarantee with constant $B$, then on actual trials
```math
 \mathbb E S_{\rm act}\le-2p_* B\sqrt k/m+O_h(m^{-4}).
```
Here $`p_*=(d)_r/d^r\ge p_0>0`$ is the distinctness probability. The upper bound charges failures on the original law, including the optional span check. Choosing $`2p_0 B>A_4+1`$ contradicts (1) even with $`\eta=o(\sqrt k/m)`$. Thus the larger constant requires a violation of this pin-degree test. The mean signed estimate does not bound the advantage of every legal print separately. The simultaneous smaller public guarantee is unaffected.

## A single prime power in the reporting circuit

One can allow each bit of the report, or each required dummy answer, a circuit on $Y$ of fixed depth $`b_0`$ with unbounded AND and OR, negations, and gates testing divisibility by one fixed prime power $`q=p^a`$. All other data and all coins can still be fixed first. For some $`\epsilon>0`$ depending on the depth, even size $`\exp(m^\epsilon)`$ per output cannot give the larger constant on all genuine prints.

Here it would be incorrect to assume that an arbitrary long parity has low degree over odd characteristic. Instead, for each fixed description, candidate and change, compute **the two Boolean indicators** that the description matches and the ordinary change parity is respectively zero or one. Their difference replaces the sign with its description indicator. The parity uses at most $`d(d+1)/2=O(k^4)`$ array positions, since aliases outside the array have no change. Compute this parity in fixed depth and polynomial size by grouping into sets of at most $k$ bits for a bounded number of levels. Use the full disjunction of matching assignments for parity on each group. For implicit evaluations the small monomial parities have constant size, the support tests are unbounded conjunctions, and the local correction has fixed size. A fallback on excessive support is also a fixed-depth test by the polynomial-size list of all allowed supports.

For either Boolean indicator use the polynomial approximation step of the [same preprint, Section 4.3](https://arxiv.org/pdf/2609.28839v2#page=20). For clarity, over the prime field, a gate for divisibility by $q$ has a fixed-degree Boolean polynomial. The elementary symmetric polynomial of degree $`p^j`$ gives digit $j$ of the Hamming weight in base $p$, as follows by expanding $`(1+T)^w`$ by digits at weight $w$. Require zero for the first $a$ digits using Fermat powers. For OR take $`r'`$ independent uniform linear forms, return zero just when all are zero, and use complements for AND. This is Boolean-valued on all Boolean inputs for each fixing of the tape and misses a fixed nonzero vector with probability $`p^{-r'}`$. With size $S$ and fixed depth $`b_1`$ after the conversion, degree
```math
     \bigl(O_q(\log S+k^2)\bigr)^{b_1}
```
achieves error at most $`2^{-k^2}`$ by a union bound on gates. Choose $`\epsilon`$ so that $`\epsilon b_1<1/2`$. The degree is then at most $`D/2`$ for large $k$.

Apply (2) to the sign of each approximating bit. The XOR of the two bits at $P$ and $`P'`$ has the Boolean polynomial $`a+b-2ab`$ of degree at most $D$ over this field. Theorem 1 applies to Boolean-valued polynomials over **every** field. Returning from signs to indicators costs just a constant and the approximation errors survive the polynomial-size sum. This proves the stated lower bound. Mixing unrelated moduli or using unrestricted threshold gates is not covered.

## Actual small signs and an illegal tap

The [paired calculation](../experiments/measuring_a_majority_twice_on_the_signed_address.py) uses the reduced generator with seed $400$ and signed shuffle $847$. Three old pins vary. The fourth position is forced by the six proper clauses for majority on three bits. Vary its coefficient in one private measurement of the first root bit. The other appearances of the majority, including the other summands, remain in the print. The two trial values of $P$ are a toggle of the initial coefficient, a uniform reparametrization.

All $16$ cases passed the complete check of both words against $4614869$ clauses on $1110940$ names. The ordered triples keep all but the twelve old pin clauses and four clauses of one measurement gate fixed. On all $32$ proposed addresses at each pin setting the comparison checked $9728$ common values in the old and first-measurement portion, including every subsequent sum of that measurement. The reserved answer itself differed at $128$ of the $256$ comparisons. In this control the gate adding the majority is last in its chain.

For opposite coefficients and all $256$ ordered pairs of affine phases, the eight-input cross sum was $4$ in $64$ cases, zero in $128$, and $`-4`$ in $64$. Illegally taking the extra sign of the reserved answer changes this to $8$ in $16$ cases, zero in $224$, and $`-8`$ in $16$. It cancels the entire majority factor. One actual numbered affine mask and a correction on two sites, with a choice among four eligible common taps, gave separation probability difference $`1/128`$ over the small trials. The program also computes this by all $31$ nonconstant address characters. This checks the sign, reservation and charged dummy formulas at small parameters. The asymptotic bound uses the cited theorem at growing block length.

The old word on this source is easy to obtain from its pins and gates when their wiring is known. The proof imposes no degree restriction in the published problem itself. In particular a general randomized reader could use threshold operations or evaluate the old circuit. There is no separation of complexity classes here.

```sh
python3 -B experiments/measuring_a_majority_twice_on_the_signed_address.py
```
