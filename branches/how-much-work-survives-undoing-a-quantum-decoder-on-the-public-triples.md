# How much work survives undoing a quantum decoder on the public triples?

December 16, 2026. QBIAS, family 947. In [the first public interference test](which-inverse-changes-the-answer-after-decoding-a-public-phase.md) the decoder was controlled by the received string. Here it can rewrite that string. It processes a prefix jointly, producing an **unrestricted coherent control record** plus a quantum register it can pass on. All later operations can use that control. We ask what happens when the decoder subtracts a guess and runs backward. Do we need to keep a large work register on the prefix, even with arbitrary processing of everything else?

**Answer in this model.** For a prefix of $`r=\lfloor k/10\rfloor`$ of the $k$ signed triples, if the passed register has polynomial dimension, inverse-polynomial verified probability on forced histories requires prefix residual dimension at least
```math
                         3^r/2^{O(\log^2 k)}.                       \qquad (1)
```
Taking only a clean prefix return uses dimension one. Its probability is charged before any conditioning on that return. Even if the passed register has $`o(k)`$ qubits, the dimension requirement is $`3^{r-o(k)}`$. No limit is placed on the number of prefix control bits, the suffix work or the computation time in this lower bound.

For polynomial passed dimension the possible saving in **bits** from storing a full prefix has order $`\log^2 k`$. We give a construction saving this order using a ternary covering code. It guesses the old label uniformly. Its inverse does a bucket search which we pay for by exhaustive enumeration. This settles a space comparison and leaves the polynomial-time operation open.

## The coherent experiment

Take the [original signed one-hot input](recovering-in-the-requested-one-hot-bucket.md) with all $`3k`$ names used. Each triple forbids the five wrong patterns by proper ternary clauses. In affine coordinates $`T=\mathbb F_2^2\setminus\{0\}`$ maps $`(u,v)`$ to literal truths $`(1+u,1+v,1+u+v)`$. The satisfying set in these coordinates is $`S=T^k=A\times B`$, split after $r$ letters. Write $`a=3^r`$, $`b_0=3^{k-r}`$, $`W=ab_0`$. The active equations become $`Hz=b`$ on the pair bits with independent uniform binary entries and a uniform adjusted right side. Set $`Q=2^m`$, $`\mu=W/Q`$ at width $m$. In the original signs and verifier always undo the affine relabeling.

Fix everything public except $b$, including the actual question mask and polarity. The decoder can use these fixed fields. Take the state
```math
 \frac1{\sqrt{QW}}\sum_{s\in\mathbb F_2^m,\ z\in S}
             \chi_s(b+Hz)e^{i\theta_z}|s\rangle |z,0\rangle,
             \qquad \chi_s(d)=(-1)^{s\cdot d}.
```
Here $s$ ranges independently over all $m$-bit labels, $z$ over $S$, and even the phases may use the fixed fields. At zero phases the data are easy to prepare. Apply Hadamards to $`\lceil\log_2 W\rceil`$ bits and mark numbers below $W$. Reversibly convert the good numbers to base three. Keep the herald, whose success costs at most a factor two. The impossibility test grants exact normalized input. The upper construction charges this herald.

Apply a quantum decoder $U$ to data and work, XOR a predicted label into $s$, and apply $`U^*`$. Keep all outcomes of the old label. A Walsh on the data would turn each $s$-input into the usual superposition of errors shifted by $`H^\top s`$. We absorb such basis changes into $U$. [Decoded quantum interferometry, version one, Definition 3.2 and Theorem 3.3](https://arxiv.org/pdf/2611.12718v1#page=21) gives a comparison under a successful block decoder with its prescribed check. Its local decoder results use other hypotheses. A dense public matrix and acceptance with the old label still present require a different test. [West et al., Theorem 1](https://arxiv.org/pdf/2612.07952v1#page=6) uses a Lie-algebra filter and does not supply the missing decoder of this finite binary orbit.

Fourier transform the old label, equivalently keeping it in that basis throughout the XOR. Each conjugate value $h$ applies
```math
                        V_h=U^* Z_h U
```
where $`Z_h`$ is the character of the guess. At right side $b$ the input on this branch is
```math
     W^{-1/2}\sum_{z\in S:\,Hz=b+h} e^{i\theta_z}|z,0\rangle .
```
The branch is unnormalized. A pass requires output $`z'\in S`$ with $`Hz'=b`$. Use such outputs to calculate the actual sign, failing fairly elsewhere. Verification, mask evaluation, phase, fresh coins and the entire inverse are charged for a sign reader. This bound on verified preparation does not presume that conversion of a general signed reader preserves the display.

## Where the memory is counted

On the prefix and local blank ancillas apply a unitary $F$, outputting a record $i$ in a fixed basis and a register of dimension $D$. All intervening actions may operate on the latter register, the suffix and all suffix work, controlled coherently by $i$, with arbitrary dependence on $h$. Return the register and apply $`F^*`$. This contains the displayed $`V_h`$ when $U$ first applies $F$, then acts on the rest controlled by $i$, and the prediction phase preserves $i$. No restriction on the record length means that it can even be copied into suffix work. It has to stay unchanged as a control through the intervening action. Additional prior entanglement across this split must be included in the model, for example by preparing both halves in $F$ and sending one in $D$. The suffix starts with its letter input and fixed local work. All operations can be specified separately for each fixed field tuple, without $b$.

For each accepted prefix word $`x'`$, count the part of the returned prefix work in any fixed subspace of dimension at most $R$. It may depend on $`x'`$ and the fixed fields but not on the measured conjugate value, suffix or right side. Take the entire prefix work for unrestricted acceptance, or dimension one for a clean test. We do not charge work erased before the return. A bound on convenient basis states drawn from a different subspace **after** seeing each history would not suffice.

Let $p$ be the success probability averaged over uniform $b$, including the return test. Ignore force to upper bound joint success and force. Compare the dephased experiment. Take uniform $`z=(x,y)\in A\times B`$ and independent uniform $h$. Run $`V_h`$ on the single column $`|z,0\rangle`$. Let $J$ be the chance of the return test and an output in $S$ satisfying $`H(z+z')=h`$. If $`X_c`$ denotes the number of inputs of syndrome $c$, then
```math
                     p^2\le \left(W^{-1}\sum_c X_c^2\right)J.       \qquad (2)
```
At each old syndrome $`c=b+h`$ and $h$, omit the common normalizer. Let $`p_i`$ be the passing squared norm from adding the $`X_c`$ columns with phases, and $`d_i`$ the sum of passing squared norms from the individual columns. By contraction $`p_i\le X_c`$, by Cauchy $`p_i\le X_c d_i`$, hence $`p_i\le X_c\sqrt{d_i}`$. Sum with common denominator $`WQ`$ and apply Cauchy again. The expectation over the public coefficients of the parenthesis in (2) is $`1+(W-1)/Q`$, by pair collisions. No decoder is applied to the input after conditioning on its success.

## Counting the possible changes

Suppose $`H_A`$, the part acting on the prefix, is injective. For fixed $`h,y`$, a legal suffix output $`y'`$ determines at most one change $`d=x+x'`$ by
```math
                   H_A d=h+H_B(y+y').
```
Let $`\mathcal D`$ be the set of changes allowed by some $`y'`$. Each fixed $d$ is in $`\mathcal D`$ for a fraction at most $`b_0/Q=\mu/a`$ of $h$, for any $y$.

At record $i$ write $`u_i(x)`$ for the norm of the passed register in that record on input $`|x,0\rangle`$. Write $`v_i(x')`$ for the Hilbert–Schmidt norm of the map from the selected output space at $`x'`$ through $F$ into that record. Thus
```math
           \sum_i\|u_i\|_2^2=a,\qquad \sum_i\|v_i\|_2^2\le aR .
```
Set both to zero outside the legal prefix. For each $d$, let $`m_{id}`$ be the operator norm of the intervening transformation on the passed register with input suffix $y$, projected on suffix outcomes giving change $d$. The dependence on $`h,y`$ is implicit. The output projections are disjoint, so
```math
            m_{id}\le1,\qquad \sum_{d\in\mathcal D}m_{id}^2\le D
```
by summing squared Hilbert–Schmidt norms.

Restrict the input amplitudes after $F$ to any chosen pairs $`i,x`$. Write $`u_i^0(x)`$ for the corresponding restricted norms and $`J_0`$ for their joint dephased passage, without normalization. Two estimates apply.

**Using the return.** At fixed $`x,y,h,d`$, test the projected output against its own unit direction. Pull that direction through $F$ on the prefix, keeping the entire joint suffix. Its record norms $`\beta_i`$ satisfy $`\sum_i\beta_i^2=1`$ and $`\beta_i\le v_i(x+d)`$. Indeed the local operator norm from that output space is at most its Hilbert–Schmidt norm, even tensored with the identity. The zero output costs nothing. Thus the squared norm is at most
```math
   \left(\sum_i \beta_i u_i^0(x)m_{id}\right)^2
   \le\sum_i v_i(x+d)u_i^0(x)m_{id}^2 .
```
Here Cauchy gives $`\sum_i\beta_i u_i^0(x)\le1`$ before replacing $`\beta_i`$. For $`c_i(d)=\sum_x u_i^0(x)v_i(x+d)`$, summing over $`x,d`$, applying Cauchy to $`c_i,m_{id}^2`$ and averaging over $`h,y`$ gives
```math
    J_0\le\frac1a\sqrt{\frac{D\mu}{a}}\sum_i\|c_i\|_2 .               \qquad (3)
```
If each $`u_i^0`$ has at most $K$ nonzero entries, the triangle inequality on translates gives $`\|c_i\|_2\le\sqrt K\|u_i\|_2\|v_i\|_2`$. Thus $`J_0\le\sqrt{RD\mu K/a}`$.

Without restriction [the fourth moment of this alphabet](which-inverse-changes-the-answer-after-decoding-a-public-phase.md#a-fourth-moment-for-the-actual-hash) gives $`\|c_i\|_2^2\le(7/3)^r\|u_i\|_2^2\|v_i\|_2^2`$, by Parseval and Cauchy on the two Fourier sums. In particular $`J\le\sqrt{RD\mu(7/9)^r}`$. The next estimate will bring the dimension in (1) much closer to $a$.

**Without looking at the return.** For each nonzero record put $`\pi_i(x)=u_i(x)^2/\|u_i\|_2^2`$, its posterior on a uniform prefix. For a fixed integer radius $`L\ge0`$ and positive threshold $`\tau`$, call a point light when its ball of radius $L$ in trit distance has posterior mass below $`\tau`$. Use $`\pi_i^0`$ for the restriction to these light points without renormalizing. For this part ignore the actual prefix return. Require only that $`x+d`$ be legal as inferred from the observed suffix. This condition is independent of the last prefix operation, so tracing the prefix kills cross terms between records. For
```math
        q_i(d)=\sum_x\pi_i^0(x)[x+d\in A],
```
the remaining probability is at most
```math
         \sum_i \frac{\|u_i\|_2^2}{a}
             \ \mathbb E_{y,h}\sum_{d\in\mathcal D} q_i(d) m_{id}^2 .
```
The number of changes legal for two specified words $`x,x'`$ is exactly $`a(2/3)^{\mathrm{dist}(x,x')}`$. Hence
```math
    \sum_d q_i(d)^2
     =a\sum_{x,x'}\pi_i^0(x)\pi_i^0(x')(2/3)^{\mathrm{dist}(x,x')}
     \le a(\tau+(2/3)^{L+1}).
```
As in (3), the light contribution is at most $`\sqrt{D\mu(\tau+(2/3)^{L+1})}`$.

There are at most $`\mathcal V/\tau`$ other points per posterior by summing the masses of all balls, where $`\mathcal V=\sum_{j=0}^L\binom rj2^j`$. Use (3) for these. Their amplitudes interfere with the light part. The triangle inequality on the direct sum of experiments gives
```math
         \sqrt J\le
            (D\mu(\tau+(2/3)^{L+1}))^{1/4}
             +(RD\mu\mathcal V/(a\tau))^{1/4}.                         \qquad (4)
```
[Lean](../lean/WorkAfterDecoding.lean) checks the scalar dephasing step, the dual-vector inequality and the posterior sum with the overlapping changes. The physical maps and counting estimates are inputs to those steps.

## The actual force price

Take $`r=\lfloor k/10\rfloor`$, allowing the prefix set to be selected using the public matrix. The proof works at any fixed smaller positive fraction too. Suppose the conditional verified rate is at least $`\delta`$, an inverse polynomial. Restrict to $`\delta/4096\le\mu\le4096/\delta`$ as in [the two-readout price](reversing-one-measured-tag-after-changing-the-public-right-side.md#why-there-is-enough-mass). These widths contain at least half the successful forced mass. The chance that any of these $`H_A`$ at a given width is noninjective is at most
```math
        Q^{-1}\sum_{j=1}^r \binom kj3^j ,
```
exponentially small even with the prefix choice. Use a union bound on kernel vectors. For instance the sum is at most $`2^k3^{k/10}`$. Average (2) at each width by Cauchy. The widths have mass at most $`5/q`$ each for the original $q$ on $`3k`$ names, and total forcing has mass at least $`3/(32q)`$. Thus somewhere on this band with injective prefix, $J$ must be inverse polynomial. Indeed this holds on inverse-polynomial mass of fixed fields. The fixed fields in the unconditioned experiment include the external mask and polarity. This reasoning does not replace the supplied constants by planted constants.

If $D$ is polynomial, choose $`\tau`$ a sufficiently small inverse polynomial and $L$ a sufficiently large constant times $`\log k`$ to make the first term in (4) smaller than half the required square root. Then $`\log_2\mathcal V=O(\log^2 k)`$, proving (1). With $`\log D=o(k)`$, take $`L=o(k)`$ sufficiently large compared with $`\log(Dk/\delta)`$ and $`\tau=(2/3)^L`$. The usual ball bound gives $`\log\mathcal V=o(k)`$, hence $`\log_2 R\ge\log_2 a-o(k)`$.

The estimate allows exponentially many nonzero entries of the received-state decoder. It does not count classical information copied to the suffix as a small message. It requires a fixed basis for the preserved record and no other route back before $`F^*`$. Unlimited processing interleaving both sides, or direct reuse of $b$ in the decoder, is outside (4).

**Separate block criterion.** At zero phases, guessing a uniform $s$ from its data state alone before XOR has success at most $`\sqrt{D\mu(7/9)^r}`$ in the same architecture when the guess is read in the control basis. Indeed the prefix probability of $i$ is
```math
           p_{i,s}=a^{-1}\left\Vert\sum_x \chi_s(H_A x) F_{i,x}\right\Vert^2 ,
```
where $`F_{i,x}`$ are the register vectors of norms $`u_i(x)`$. The character is uniform on the prefix dual. By expanding the squared norm twice and bounding each inner product in absolute value, the same fourth moment gives $`\mathbb E_s p_{i,s}^2\le(7/3)^r(\|u_i\|_2^2/a)^2`$. At this record the state for predicting $s$ lies in a space of dimension at most $`D b_0`$, even if more fresh work is used. The sum over $s$ of the conditional correct probabilities is at most this dimension by summing the traces of the measurement effects on that space. Cauchy and summation over $i$ give the bound. For full row rank this is block recovery of $`H^\top s`$. Its failure by itself gives no bound like (1).

## How a returned record can save bits

Give the prefix alphabet $A$ an efficiently indexed ternary cover of radius $L$. Write $`c(x)`$ for the chosen center, with an index stored in a blank binary register. By a [ternary Hamming code, Definition 3.2.1](https://hyperelliptic.org/tanja/teaching/CCI11/CODING.pdf#page=40) we can cover a block of length $`(3^j-1)/2`$ with one error at a saving of $j$ trits. Indeed take one representative per line as the check columns. A nonzero syndrome has a unique one-letter correction. For $`L=\lfloor\log_2 k\rfloor`$, use $L$ disjoint such blocks with largest $j$ fitting in $`\lfloor r/L\rfloor`$ each. Store other letters verbatim. Gaussian elimination indexes the codewords. Thus $R$ up to binary rounding is
```math
                  3^{r-jL}=3^r/2^{\Theta(\log^2 k)}.
```

Here is a decoder with $`D=1`$. Extend the center function arbitrarily to illegal letters. The prefix $F$ XORs the index into work and Walsh transforms the original $`2r`$ pair bits. Both the index and Walsh frequency $t$ are now the unchanged control record. The suffix, controlled by these, starts with $y$ and fresh work including a blank $m$-bit guess register. Use the following unitary $P$ controlled by the computational value $g$ of that register.

* At zero it is identity.
* Otherwise solve for any legal $`(z_A,z_B)`$ of right side $`g+H_A c(x)+H_B y`$, using a fixed default on failure. On the occupied blank-work inputs keep the old suffix, put $`z_B`$ in its place and apply phase $`\chi_t(z_A+c(x))`$. Compute the word reversibly from the old suffix and the controls, uncompute scratch and swap suffix registers. This specifies a unitary implementation with no erased input.

The suffix part of $U$ applies $`P^*`$ followed by a Walsh on the guess register. On prepared inputs it produces a uniform guess independently of the computation in $P$. After subtraction and reversal the corresponding action is $`P X^h P^*`$. At nonzero $h$, the last Walsh in $`F^*`$ produces
```math
                 x'=x+c(x)+z_A,\qquad y'=z_B .
```
The residual stores the XOR of the old and new center indices. At $`h=0`$ the input is unchanged. These are basis outputs, so at fixed $h$ the full images of distinct words are orthogonal basis labels up to phase. Consequently for success with the entire residual kept, the uniform-right-side experiment here is exactly the dephased one, even with a force constraint on the requested bucket.

To price the success use $`m=\lceil\log_2 W\rceil+2`$. Choose a uniform original $`(x,y)`$, an independent uniform desired word $`w\in S`$, and write $`d=x+c(x)`$ in pair bits. With probability at least $`(2/3)^L`$ the word $`w'=w+(d,0)`$ is legal. Over the actual matrix, when legal, both $`w,w'`$ are alone in their respective buckets with probability at least $`1-2\mu`$ by a union bound. This includes the case of coincident words. Set the requested bucket to $`Hw`$ for the count. If $`h=Hw+H(x,y)\ne0`$, then $P$ solves precisely the bucket of $`w'`$, and the output becomes $w$. If $`h=0`$, uniqueness gives $`(x,y)=w`$ already.

Return to uniform requested constants. For each fixed initial word and matrix the counted target words have distinct singleton buckets. Thus their fraction among all right sides is their fraction among words times $`\mu`$. The joint verified and forced mass at that width is at least $`\mu(1-2\mu)(2/3)^L`$ on normalized preparation. The width has probability at least $`1/(2q)`$ and total force probability is at most $`18/q`$. With the herald and a fair fallback at other widths and on failure, this is inverse polynomial on the original forced law.

This construction explicitly charges the residual. It also requires the **actual bucket solver inside the inverse**. Scanning all $`3^k`$ legal words with a reversible counter and a first-hit test suffices with polynomial workspace. One can also scan the affine slice by elimination. Charge all scans and uncomputation in both directions, even at dead histories. Neither clock is polynomial near the required width in general. No source witness or planted right side is given. Erasing the residual by taking it outside the test, or omitting the solver cost because it does nothing on blank guess inputs, would change the comparison.

## Direct checks

The [circuit and word replay](../experiments/retaining_work_after_quantum_decoding_of_the_public_triples.py) uses the signed triple chart and the two public trials.

* All 24 dense complex decoders on two and three letters agreed between the actual label XOR, reversal and direct conjugate columns, including every prefix and suffix outcome. The maximum absolute change in success on dephasing was about $`0.00606`$. Sixteen cases had injective prefixes. There were 224 numbered trial checks.
* On two letters with three independent rows, identity versus the search in $P$ gave the same prepared decoder, even in phase. With four prefix work values the full success changed from $`1/8`$ to $`7/8`$. Requiring clean prefix work left $`23/72`$ for the search. A single fixed center without work gave $`17/24`$. These are uniform right-side probabilities.
* On five letters one ternary Hamming block covers 81 prefixes by nine centers. The larger test sums the proved basis action without a dense unitary. Averaging the individual forced rates of nine full-rank examples at width eight, the exact prefix, cover and single center gave $`1,0.66375,0.32777`$, respectively. At width ten the samples deliberately have invertible pair-coordinate matrices, giving $`1,0.70370,0.36595`$. Neither sample is the unconditional width law.

This comparison does not rule out sufficiently large records, an efficient alternative to $P$, or circuits that produce an advantage without this verified decoding architecture.
