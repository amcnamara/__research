# Paying for interactive requests at the majority address

December 17 UTC · BIAS · r1877 · family 947.

A reader can preprocess all the old signs without a computational restriction, then consult that preprocessing interactively. The questions themselves may use **all** the signs and **all** the public measurement coefficients at once. On the [two real solutions](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md), under a degree test on the joint part of the computation, reaching the sufficient constant costs almost one communicated bit per independent majority output. This counts questions and answers together. The claim concerns the actual signed advantage averaged over the generator, including failures. With the wiring revealed, sending one bit per output plus the measured address length suffices on this subfamily.

## Data and costs

Set $`c=1`$, $`m=2^k`$ and $`t=26k`$. Grant [the independent majority construction](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#the-old-source-and-access-test) and its fixed slot order across all coefficient and pin changes. Use $R$ independent blocks of odd length $`\ell`$ with uniformly random old pin values $Y$, giving the $R$ majority bits $`M(Y)`$. The complete old word includes the functional extensions of those computations. The pin clauses have constant shape. One can fit any $`R\ell`$ up to a sufficiently small absolute multiple of $`\lfloor m/k^3\rfloor`$ by the [linear size addition construction](a-joint-sign-and-missing-row-views-of-the-genuine-address.md#the-combined-rule). The full signed chart uses all the original independent affine measurements including those of every helper gate. Fix all layout choices before the sampled data. In particular the proof permits signed permutations.

Use a binary protocol with a public tree of depth $C$ after fixing the shared data and all coins. The tree shape, including the identity of the next speaker at each node, is independent of the pins and the withheld coefficients. Charge all decisions conveyed by lengths, termination or failure. The old side can use everything except the coefficients at the $R$ final majority columns in the first $`h+1`$ private summands of each of the $t$ measurements, and the portions of the print encoding those coefficients. It can know $Y$, the entire unique old extension as a function of $Y$, and every other coefficient. Its calculation can be arbitrary. The joint side has the entire print, including the omitted coefficients and all of $Y$, and reports the cut. These grants include the generating layout for the lower bound. No trial may be omitted based on the public tests or promise. A procedure on the original promise still needs the specified uniform polynomial clock.

Describe a report by its effective array mask, the physical support of at most $h$ correction inputs and the table, resolving failures by the fixed convention. Ordinary linear positions off the array are common to both words. The support and table use $`O_h(k)`$ bits. First use this test on the joint side.

* Fix the reader tapes, every parameter other than $Y$, and a tape of **arbitrary** bits returned by the old side in succession. No consistency with $Y$ is required.
* Each bit of the complete virtual transcript, encoded injectively with the depth and padding included, and each bit of the joint report must be a binary polynomial on $Y$ of degree at most $D$. Only the resulting bits are tested. Their polynomials may vary with all the fixed data.

Let $`G(Y)`$ be the mean actual signed score minus the mean substituted score for the same procedure at those pins, using [the original signs and unconditional clocks](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). Pick the first common unused share index as detailed below. Put $`\rho=\min(1,4D/\sqrt\ell)`$. Then

```math
 \mathbb E_Y |G(Y)| \ \le 2(h+1)\, 2^{(C+O_h(k))/2} \left(\frac{1+\rho}{2}\right)^{R/2}. \qquad (1)
```

Allow a joint replacement with probability at most $`\epsilon`$ of changing the effective report on the original experiment. Add $`4\epsilon`$ on the right. This concerns the whole protocol on the real inputs. The replacement must pass the virtual test. One need not ask for correctness of the replacement on all hypothetical reply strings at once.

Thus for $`D=o(\sqrt\ell)`$ and $`R/k\to\infty`$ an inverse-polynomial mean gap with negligible error requires $`C\ge(1-o(1))R`$. This also holds for the sufficient constant at $`\epsilon=o(\sqrt{k}/m)`$ by the [actual and substituted bounds](recovering-the-old-word-from-shifted-address-pairs.md). Indeed these would require a gap of magnitude at least $`(2p_0B-A_4)\sqrt{k}/m-O_h(m^{-4})`$ after averaging, with $`p_0\gt0`$ and $`2p_0B\gt A_4+1`$. This comparison charges endpoint, distinctness and public test losses before any conditioning. The new limitation is on the joint computation with a paid old service. No such restriction is imposed on a general polynomial time reader.

## Coupling two runs with the same fictitious replies

Grant the [two-measurement step](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#a-second-measurement-of-the-same-bit) for a single joint output and credit the [earlier two mass bounds](a-joint-sign-and-missing-row-views-of-the-genuine-address.md#pair-the-coefficients-inside-a-fixed-request) for fixed requests determined by the public measurement and history. Here, even fixing the measurement and all old answers leaves the request list a function of $Y$. The request event cannot be separated from the pin average. For degree zero, the underlying problem is the classical [communication of inner product](https://arxiv.org/pdf/quant-ph/9708019v3#page=2). In positive degree the joint side can itself read every old input bit.

Consider an independent uniform selector $`P\in\mathbb F_2^R`$ fresh to the joint side, and the sign $`\chi_P(Y)=(-1)^{P\cdot M(Y)}`$. Fix all other data independently of $`Y,P`$. For now let the final joint output be a single sign. Each transcript $`\tau`$ ends at a leaf. Let $`b_\tau`$ be its number of old answers. For this path define

* $`A_\tau(Y)`$ as the indicator that the old side answers consistently at every one of its nodes,
* $`F_\tau(P,Y)`$ as zero unless all joint decisions agree with the path, and otherwise the final sign for this conversation,
* $`w_\tau=2^{-b_\tau}`$ and $`g_\tau(Y)=\mathbb E_P \chi_P(Y) F_\tau(P,Y)`$.

At fixed pins the inverse weights on old-consistent paths have sum at most $`2^C`$. One sees this recursively. A joint node sums the two prices below it, and an old node doubles the price of the child selected at those pins. A leaf costs one. For arbitrary $`|\sigma(Y)|\le1`$, weighted Cauchy gives

```math
  \left(\mathbb E_Y \sigma(Y)\sum_\tau A_\tau(Y)g_\tau(Y)\right)^2 \le 2^C\sum_\tau w_\tau\mathbb E_Y g_\tau(Y)^2 . \qquad (2)
```

The old consistency test has now disappeared on the right. Use **one common** independent fair tape of fictitious old replies for the two selectors $`P,P'`$. At fixed tape $b$ write $`T_b(P,Y)`$ for the resulting transcript and $`(-1)^{f_b(P,Y)}`$ for its answer. For each $`\tau`$, the fictitious answers allow it with probability $`w_\tau`$. The exact weighted sum on the right of (2), before the factor $`2^C`$, is therefore

```math
 \mathbb E_{b,P,P',Y}\ \chi_{P+P'}(Y) (-1)^{f_b(P,Y)+f_b(P',Y)} {\bf1}_{T_b(P,Y)=T_b(P',Y)}. \qquad (3)
```

Using independent tapes would square the weights. Fix $`b,P,P'`$ and average the sign of a uniform binary linear form on the difference of the two transcript encodings to implement the last indicator. For every fixed linear form the exponent contributed by this test and the two outputs has degree at most $D$. Use [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, version 2, Theorem 1](https://arxiv.org/pdf/2609.28839v2#page=2) after fixing the blocks missed by $`P+P'`$. The absolute pin average is at most $`\rho^{|P+P'|}`$, interpreted as one for no differences. Average over the independent selectors to obtain $`((1+\rho)/2)^R`$ in (3). This proves the communication bound for a single sign. The same proof holds for a zero or a sign when a zero is replaced by an independent fair sign and the virtual test holds at each fixing of the extra coin.

[Lean 4.19](../lean/TwoReprintsWithAdaptiveRequests.lean) checks the inverse weight recurrence, the weighted square step and averaging the same tape over the two runs. In `charge` the index is a pin setting and leaf, and the paired matrix includes the two majority signs. These are unnormalized finite sums over the rationals. All three checks used trust zero and only standard axioms. The protocol interpretation, the correlation theorem and the application to the signed words are mathematical arguments here.

## Which answers the reprint may change

For each possible correction support $J$, choose the **first** $`j\le h+1`$ such that no member of $J$ is internal to private summand $j$ in any measurement, or is its terminal or a copy. Such $j$ exists because each member excludes at most one index. This is a fixed plan, even though $J$ can depend on every input bit. Use this index in every coordinate of the substitution.

For each fixed index $j$ apply the [simultaneous translation identity](how-many-untouched-directions-the-true-address-needs.md#simultaneous-shifts-and-dependent-restrictions) only on outputs assigned to it. Use a uniform independent base coefficient array $Q$, a uniform $`a\in\mathbb F_2^t`$ and a uniform $`P\in\mathbb F_2^R`$. At every measurement $i$, add $`a_i P`$ to just the majority output columns in private summand $j$. The reader sees the reprint with coefficients $`Q'`$. For fixed $`a,P`$ this restores the full iid law. The old party sees identical data before any conversation.

Calculate $`S_g`$ for $`g\in\{0,1\}`$ using the report returned on the reprint. Set both scores to zero if that report is assigned elsewhere. Otherwise use the base terminals incremented by $`ag`$, recomputing all later gates. No selected position reads a varied summand before its use in the totals. A selected intermediate XOR of summands can be reevaluated from the base terminals and $`ag`$. The genuine shift has $`g=P\cdot M(Y)`$. Consequently

```math
 G(Y)=\sum_{j=1}^{h+1}\mathbb E\left[\chi_P(Y)(S_0-S_1)\mid Y\right]. \qquad (4)
```

Indeed, changing variables from $Q$ to $`Q'`$ after multiplying by the character leaves the actual minus the displaced score, on that bin of reports. The measurement shift $a$ is still uniform independent of the observed input and report, so the displaced terminals have exactly the stipulated uniform law. Summing the bins pays for the selected index without conditioning the coefficients on its selection. This restricted translation need not flip any bit at a particular $Y$. In that event the paired scores can still differ. The averaging argument uses translation of the coefficient array, which is always bijective.

To apply (2) to each of the two scores, freeze the base, layout, direction, late data, and tapes. Permit the following extra conversation **only for the bound**.

1. The joint side appends its support, local table and status to the conversation. The old side sees the fixed base in this analytic extension. On these messages it knows the bin, the base aggregate and which $h$ positions need their values returned. It can compute the agreement of the correction on the two candidate words, since any private gate inspected at an eligible support is unchanged and all later gates depend on the supplied shift and base. Send back the $t$ base aggregate bits and the correction sign, with a fixed number of status bits. Use dummies in the wrong bin. The added communication is $`O_h(k)`$ bits.
2. All ordinary-mask terms outside the array cancel. For each fictitious string of the added replies, the array difference is determined by the given aggregate, direction and late data. The terminal exponent is thus a fixed parity of joint report bits plus a constant. Return a fair sign on a status calling for zero. Use a total convention even on unachievable replies, decided from the fictitious replies alone. The added joint messages already occurred among the virtual output bits. The extended transcript can be encoded by concatenating the initial encoding, these messages and the extra reply bits. At a fixed old tape, if the original number of replies varies, use **a separate independent old tape** for the extension, so the extra old bits are constant. This gives the same leaf weights. The binary degree test is preserved.

Take $`\sigma(Y)`$ in (2) equal to the sign of $`G(Y)`$. Apply the bound to (4) and add the two signs per bin. This proves (1). Changing an effective report on the original input can change the difference by at most four, even if the reserved index changes too.

## Other joint computations

The following versions concern the same conversation bound.

**A fixed prime.** Suppose each virtual bit has degree at most $D$ as a Boolean-valued polynomial over $`\mathbb F_p`$ for fixed prime $p$. For odd $p$, require the same of each needed fixed parity of the reported array mask. Alternatively multiply the input degree by the number of array entries to obtain this latter test, since the sum modulo two of Boolean variables is a Boolean polynomial of at most their number in any field. Write $D$ for the resulting maximum. For the difference $x$ between transcript encodings over the field,

```math
 {\bf1}_{x=0}=\frac{p\,\mathbb E_r{\bf1}_{r\cdot x=0}-1}{p-1}.
```

The coordinates of $r$ are independent uniform field elements. The equality test uses a Boolean polynomial of degree at most $`(p-1)D`$ by the Fermat power. The two answer bits give a sign whose indicator of being negative has degree at most $`2D`$, using $`u+v-2uv`$ for binary sum. Multiplying this sign by the equality indicator gives a difference of two Boolean indicators of degree at most $`(p+1)D`$. For $`P\ne P'`$ the character has mean zero. Hence either indicator has correlation at most half the corresponding sign bound. In (1) use $`\rho=\min(1,4(p+1)D/\sqrt\ell)`$ and an additional factor $`\sqrt{(p+1)/(p-1)}`$ for the displayed identity. The equality test costs no degree per request bit.

**A path at a time.** Instead, test the extended computation from (4) as follows. For each fixed old tape and selector, require the indicators of each transcript together with each terminal sign to have degree at most $D$ over one common field. This permits arbitrary adaptive branching with cumulative degree $D$ along each path, including the terminal test. For fixed $`P,P'`$ the positive part of the integrand in (3) before multiplication by the majority character is the sum, over matching transcript and equal signs, of products of the two indicators. At most one term equals one for any pin setting. The result is Boolean even in positive characteristic. Opposite signs give the negative part in the same way. These two Boolean polynomials of degree at most $`2D`$ suffice, using $`\rho=\min(1,8D/\sqrt\ell)`$ in (1). No enumeration cost for paths enters this step. This hypothesis concerns the individual paths. It can be very different from testing a vector of low-degree bits. For example, reporting a whole block of pins needs only linear bits while its individual word indicators have full block degree.

**An explicit circuit case.** For a fixed speaking order let every outgoing bit on the joint side be computed directly from the pins, fresh data and preceding old answers by a fixed-depth polynomial-size circuit over AND, OR, negations and divisibility by one fixed prime power $`q=p^a`$. Both the prime $p$ and the exponent $a$ are fixed independently of input size. Allow polynomially many outgoing bits. In particular a request can depend on the full vector of pins. For a fixed fake tape of replies the virtual bits are precisely such circuits. Use the [Boolean polynomial approximation](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#a-single-prime-power-in-the-reporting-circuit) with error $`2^{-k^2}`$ per bit. Fix separate random coins for these approximants to define an entire replacement protocol. The first real error must occur at a computation on the original run, so the cost is at most the number of original bits times this error. Over $`\mathbb F_p`$ the divisibility test has degree at most $`(p-1)\sum_{j=0}^{a-1}p^j=q-1`$. With $q$ and the depth fixed, the resulting degree is polynomial in $k$, even allowing the parity of $`O(k^4)`$ array bits. Choose $`\ell`$ an odd integer of order $`k^u`$ with $u$ a sufficiently large constant, and $R$ of order $`m/k^{3+u}`$. The required communication is at least $`(1-o(1))R`$. Ordinary circuits interleaved with an arbitrary old service are allowed under the indicated virtual test. Running unrestricted computations on all data is outside it.

## How close this is on the instrumented family

With the wiring granted, send the $R$ majority bits and the $t$ base contributions of all columns outside the withheld set, including constants. These contributions can include all the internal gates of the counters. The joint side completes the sums with its withheld coefficients. It knows the measured address, so on a legal member it can compute the changed array entries and select one of the changed diagonal positions. Use a fixed output when the ordinary distinctness or endpoint condition needed by this calculation fails. For fixed replies it has no remaining pin dependence. This costs $`R+t`$ communicated bits. Evaluating the known acyclic gates, collecting all sums and reading the identified entries takes polynomial time and no rejection loop. This comparison grants the layout, and demonstrates the scale of (1) on that family. It makes no assertion about acquiring the layout on general inputs.

For the single character in (3), even the exponential dependence on the number of unsent bits in degree zero is attainable up to a constant factor. Send all but $n$ majority bits for $`n\ge2`$ even. Send one extra bit $`\sum_i v_{2i-1}v_{2i}`$ on the remaining bits $v$ and combine with the same quadratic on the corresponding selector bits. Summing $`(-1)^{xy+ax+by+ab}`$ on two fair bits $`x,y`$ has mean $`1/2`$ for every fixed $`a,b`$. By independence the signed correlation is $`2^{-n/2}`$. This concerns prediction of a single character and does not imply a cut with that gain.

An unrestricted reader of the signed clauses can also use the [public propagation control](how-the-real-pair-changes-on-twelve-signed-copies.md#control) on this subfamily. Collect complete paddings of the pins and the short clauses. Each complete gate propagates forward once its inputs are fixed, including every addition and comparison computing the majorities. Try each signed name as the guard set to zero, propagate through the equal readings, then try a differing array position with both values. The pair constraints determine the other differences on the successful branch. Verify both words on every printed clause before returning a difference. The polynomial scan needs no supplied numbering. This bypasses the degree restriction on the joint side.

## Checks on the original positions

The [finite calculation](../experiments/paying_for_both_sides_of_a_majority_reprint.py) uses four blocks of three pins, all $`4096`$ settings and all $`16`$ selectors. The first joint request is one pin chosen by a selector bit, toggled by another. The old side returns one or two majority bits depending on that request. The inverse weight sum is six with tree depth three. The signed mean is $`15/32`$. The weighted sum in (3) is $`15/128`$. Using independent tapes gives $`45/1024`$ instead. Of the $`1024`$ ordered selector and fake tape trials, $`512`$ have matching transcripts at exactly half the pin settings. The program checks the binary fingerprint and the affine correlation bound by exact enumeration. It also verifies the paired quadratic example through ten omitted bits.

For the signed check use the [short majority print](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#actual-small-signs-and-an-illegal-tap), varying **two** private coefficients of the final majority site at the first root bit. At the fixed seed and signed ordering, recover the three pin values and two coefficients from disjoint sets of twelve and eight varying clauses using the fixed template. The request sends the first pin plus the first coefficient modulo two. The reply returns the majority on request zero and the second pin otherwise. Reply one selects the first private terminal. Reply zero selects one of two old pins by the first coefficient. Correct diagonal mask $`22`$ by the AND of this selected reading with diagonal $2$, accounting for all sign changes.

Both words on all $`32`$ prints passed all $`4{,}614{,}869`$ ternaries on $`1{,}110{,}940`$ names. Here only the first root bit is resampled, keeping all other answers fixed. Actual and matched signs average $`1/8`$ and zero respectively. The bins reserving the first and second shares contribute $`3/16`$ and $`-1/16`$ to (4). Leaving this coordinate unchanged whenever the first share is inspected gives a substituted mean of $`-1/16`$. These are checks of signed arithmetic and adaptive selection at small size. Neither the fixed template nor the restricted reader bound supplies a uniform algorithm or separates complexity classes.

```sh
python3 -B experiments/paying_for_both_sides_of_a_majority_reprint.py --literal
```
