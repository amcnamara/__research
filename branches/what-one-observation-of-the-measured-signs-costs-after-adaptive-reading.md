# What one observation of the measured signs costs after adaptive reading

December 17, 2026. BIAS, family 947, r1879.

The [dense table](which-clauses-can-stay-unread-in-one-shuffled-address.md#two-sources-and-an-exterior) hides a random slice $v$ of $q$ independent bits in a uniquely satisfiable old input. Suppose the reader knows the layout and can inspect all but $`O(\log q)`$ bits **of its choice**, even after seeing the public measurements. In the original table it can often recover many measured bits exactly. It leaves unread positions with zero coefficient in all the desired rows. We add deterministic computations to the old input so that a single reliable observation can require a request of almost the entire old arity, even with a separately prepared store.

## Statement and scope

Take $`c=1`$, $`m=2^k`$, old arity $`n=\lfloor m/k^3\rfloor`$, fixed correction size $h$ and a fixed positive integer $a$. For a sufficiently small fixed rational $`\gamma\gt0`$ take $`q=\lfloor\gamma n\rfloor`$. We will give old formulas with $`q^3`$ table clauses and $`O(n)`$ additional clauses. Use the [genuine printer](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) and the original [unconditional signs](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). The extra computation is **inside** the counted old arity. Each measured bit still uses all the required public chains with their constants, prefixes, copies and zero-coefficient steps.

Grant the reader the entire layout and all the exterior data, including all measurement coefficients, late data, and even the inactive table entries. Only $v$ is withheld. Fix the reader and store coins first, independently of all fresh measurements. Take the selector vector uniform for the score comparisons. The reader may interleave the following operations with any computation.

* Read $`q-s`$ distinct bits of $v$ in any adaptive order, repeating freely. Here $`s=C_{a,h} k`$ is specified below.
* Get up to $`ak`$ further bits in response to requests of total cost $D$ bits. The store knows the whole old input, so can even know $v$ and the old solution. Full preprocessing time and storage before the measurements are free. All that it learns subsequently is in the charged requests. In particular it does not see which raw positions were opened unless told.

At any fixed padded response string there may be up to $`2^D`$ possible lists of requests, including timing or choices observable by the store. For each list the set of $v$ consistent with the store replies must be one fixed set, chosen before drawing the measurements. This joint catalogue can depend arbitrarily on the prior placement of the clauses. A free digest of the ordered old input counts only against reply length when it is returned unconditionally. A fresh-index-dependent digest is charged for that index. The model also allows requests using all the late data and all earlier answers. Contrast [the feedback bound for uniform old flips](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#two-budgets-and-a-choice-of-masks). Here a separate large flow of raw indices is free, $D$ can be linear in $n$ or larger, and the measured old word contains nonlinear gates.

The following statements concern readers with this interface.

1. Fix any $`0\lt\eta\lt1`$. For $`\gamma`$ sufficiently small depending on $`\eta`$, if $`D\le (1-\eta)n`$, the absolute signed gap, **after taking the two means for each old input**, has average $`o(m^{-2})`$. This holds for physical corrected parities and for direct bounded address scores. A request of $n$ bits suffices for a direct score with gap one on every input in this family.
2. For any fixed $`D/n=O(1)`$ and fixed small $`\gamma`$, the negative actual mean sign is $`O_{a,h,\gamma,D/n}(\sqrt k/m)`$. More precisely the constant is uniform for $`D/n`$ in any bounded interval. Only the total request cost matters here. An unbounded improvement factor would require this cost divided by the arity to diverge.
3. If $`D/n\to\infty`$, an ordinary parity attains an unbounded factor on this distribution, both in the actual mean and in the signed difference. It also works pointwise on a common subfamily passing additional public checks, losing $`O(m^{-3})`$ of the unconditional draws to those checks. The lower bounds still hold on the original experiment with those failures charged. The upper construction uses only polynomial computation, including making the store from these old clauses.

All negative bounds are on scores of the **reported outputs**, without a proof-complexity premise. The first excludes the sufficient constant, by the synthetic estimate and transfer. The second excludes a growing improvement and gives a bound depending on the request budget. A bound with a sufficiently small universal constant for every reader has not been proved. The reader of the entire input can always open the last $s$ bits. These results do not decide the class question.

## Mixing every possible set of unread bits

Set
```math
 u=(a+h+160)k,\quad s=64u,\quad \ell=4u,\quad
 d=\left\lfloor\sqrt{n-12q}\right\rfloor,\qquad 0\lt\gamma\le1/64.
```
Keep the two pinned one-hot rows, all $`q^3`$ clauses of the dense slice and $q$ output positions. The output bits $v$ have separate active clauses. Leave the inactive truth table fixed arbitrarily. Use spare names for pins. Add the following public gates with unique extensions. Their clauses are independent of the actual entries $v$.

We want four nearly uniform binary strings of length $`\ell`$ **on every coordinate subcube of dimension $s$**, with all remaining bits fixed arbitrarily. The compressed source below is binary. [Chattopadhyay, version 1, Theorem 4.1](https://arxiv.org/pdf/2612.20055v1#page=7) requires a sufficiently large field relative to the ambient dimension. Grouping the bits into letters would not give affine subsets over that field. Since the lower bound needs existence of fixed public gates, the following small random construction suffices.

* Hash each of the $q$ indices independently to one of $`\lceil\sqrt q\rceil`$ buckets in each of six independent tables. Take XORs within buckets. We can fix the tables so any $s$ columns of this binary linear map are independent. Indeed a dependency of length $`j\le s`$ must have even $j$. In each table equal bucket labels must pair up. For a fixed subset the probability is at most $`(j/\sqrt q)^{3j}`$ over all tables, counting at most $`j^{j/2}`$ pairings in each. Summing over at most $`q^j`$ subsets per size gives $`o(1)`$.
* Map those bits linearly to $`p=4sk`$ bits. A uniform binary matrix loses injectivity on some specified coordinate subcube only if it kills a nonzero image difference. There are at most $`q^s2^s`$ differences to check in total, with probability $`2^{-p}`$ apiece. Fix a successful matrix. Each remaining source has $`2^s`$ distinct images. There are at most $`q^s2^p`$ different image sets, including every affine shift.
* View the $p$ bits in a binary field of degree $p$. Evaluate one uniform field polynomial of degree less than $`2w`$, $`w=64k`$, and keep the first $`4\ell`$ output bits. At any $`2w`$ distinct points these are independent uniform strings by interpolation. For a fixed image set and output letter, the centered empirical frequency has $`2w`$-th moment at most $`(2w)^{2w}2^{-sw}`$. Expand the product. Singleton indices vanish, leaving at most $w$ different indices. Label the factors by at most $w$ classes and assign points to those classes. Each term is bounded by one. Thus the probability some frequency misses its uniform value by more than $`2^{-4\ell-3u}`$ is at most
```math
          q^s 2^{p+4\ell} (2w)^{2w}
                         2^{-sw+2w(4\ell+3u)}=o(1).
```
Fix such a polynomial once. The sum of absolute discrepancies is at most $`2^{-3u}`$ on every subcube. The degree, bit widths and all gates for this last step are polynomial in $k$. This argument does not need a uniform search for a successful polynomial. No conditioning on the measurement rows has taken place.

On two of the extracted strings use [Alon, Goldreich, Håstad and Peralta, Construction 3 and Proposition 3](https://johanhastad.se/almostindep.pdf#page=10). For binary field elements $`x,y`$ of degree $`\ell`$ take $`P_i=\langle x^i,y\rangle`$ in binary coordinates for $`0\le i\lt d`$, with $`x^0=1`$. Use the other two strings to form $`Q_j`$ independently in the ideal uniform comparison. For any nonzero selector, its parity on $P$ has sign expectation of magnitude at most $`\epsilon=(d-1)2^{-\ell}`$. The nonzero polynomial selected in the powers vanishes at at most $`d-1`$ elements. At every other element the average over $y$ is zero. The same applies to $Q$.

Keep every one of the $`d^2`$ bits $`P_i Q_j`$ as a distinct old position. The six bucket calculations use at most $`6q+O(\sqrt q)`$ gates, including empty buckets. The linear projection costs $`O(p\sqrt q)`$. The field strings use $`d\,k^{O(1)}`$ gates by repeated binary field multiplication. Together with $`3q`$ original names and $`d^2`$ final products this fits $n$ for large $k$. Use complete XOR and AND gates, distinct spare padding for short clauses, and pin leftovers. It is precisely the use of two shorter strings before taking products that permits a nearly full block of measured positions without paying a field multiplication per final bit.

## The price of a heavy parity

Let $S$ be the $s$ free indices of one subcube. In this section averages are uniform on that subcube. For a $d$-by-$d$ binary matrix $A$ put $`\psi_A=(-1)^{P^\top A Q}`$. In the ideal comparison, first average over $Q$. Unless $`A^\top P=0`$, this costs at most $`\epsilon`$ in absolute value. Expanding the indicator of that kernel into linear characters of $P$ gives probability at most $`2^{-\mathrm{rank}(A)}+\epsilon`$. Returning to the actual extracted strings therefore gives
```math
 \left|\mathbb E\psi_A\right|
    \le 2^{-\mathrm{rank}(A)}+2\epsilon+2^{-3u}
    \le 2^{-2u}
       \qquad\text{if }\mathrm{rank}(A)\ge3u.
```

Use the thresholds
```math
       \delta=2^{-ak-h-40k},\qquad \tau=2^{-40k}.
```
On an arbitrary subset $C$ of the subcube of density $`\lambda\ge\delta`$, let $f$ be any fixed function bounded by one. Call $A$ heavy if $`\left|\mathbb E_C f\psi_A\right|\gt\tau`$. This condition has probability
```math
                    \le 2^{-d^2+O(ud+u)}                       \qquad (1)
```
under a uniform matrix.

In fact choose a maximal list of heavy matrices with pairwise differences of rank at least $`3u`$. Orient their signs to have positive correlation. For a list of length $j$, Cauchy on $`f{\bf1}_C`$ and the sum of oriented signs gives
```math
        (j\lambda\tau)^2\le\lambda(j+j^2 2^{-2u}).
```
Thus $`j\le 2/(\delta\tau^2)`$. Each other heavy matrix differs from some list member by a matrix of rank below $`3u`$, of which there are at most $`2^{6ud}`$ by factoring through $`3u`$ coordinates. This proves (1). Importantly $C$ can be a consistency test for an arbitrary nonlinear reply history.

## Long requests with a small reply

Write $`t=26k`$. Fix an integer $`r\ge0`$ independent of $k$. Suppose that for some fixed $`\xi\gt0`$
```math
                 D\le (r+1)d^2-\xi n .                         \qquad (2)
```
For bounded $`D/n`$ this holds with some fixed $r$. For $`D\le(1-\eta)n`$ take $`r=0`$ and $`\gamma\lt\eta/24`$.

Pad to exactly $`q-s`$ different raw probes and $`ak`$ reply bits. For cell counting alone, freeze the tape and the public input other than $v$. At any history the raw observations fix a subcube. The remaining consistency condition there is the one for the actual request and reply strings. Indeed every selector in that intersection retraces the same path by induction over the transcript. The raw indices are not an additional message to the store. The number of resulting cells is at most $`2^{q-s+ak}`$ on this fixed public input, counting branches only on incoming bits.

Refine each cell for the actually selected physical correction. This is only for averaging. Use the [reservation on the actual names](when-the-printed-address-reader-combines-overlapping-views.md#every-physical-correction-and-the-actual-cut) separately for each possible correction code. In each of the $t$ measured bits reserve a chain whose private positions and copies avoid the correction. This is possible for all large $k$. When the proposed measured vector is $z$, set those reserved answers to produce $z$.

Each tapped old name or unreserved private name has a value depending on the selector but independent of $z$. A tapped prefix within the sum of the answers of a measured bit may include the reserved answer. Its value is a fixed offset depending on the selector, plus either zero or that bit of $z$. This follows by substituting the reserved answer as the target bit plus the other answers and marker. Keep the offsets and the values independent of $z$, at most $h$ bits altogether. The guard and private core at the true input are fixed. The field variables and later computations depend on the measured vector and public data alone, since all downstream raw coefficients on the old computations are zero. Copies follow their parents. Thus on a refined cell the whole score is a bounded function of $z$. The extra refinement costs a factor of at most $`2^h`$ in the cell count. The conditional probability that the true selector is in a refined cell of density less than $`\delta`$ in its subcube is at most
```math
             2^{q-s+ak+h}\,\delta\,2^{s-q}=2^{-40k}.
```

Now vary the measurements. For each candidate correction code keep fresh the matrices $`U_i`$ of coefficients on the product positions of the reserved chains, one $d$-by-$d$ matrix per bit $i$. Freeze the other generator inputs. These matrices are independent uniform, and the tapped offsets just described are independent of them. For fixed selectors the measured vector $`Z(v)`$ has entries
```math
              Z_i(v)=b_i(v)+P(v)^\top U_i Q(v)
```
in binary arithmetic. Each $`b_i`$ is fixed through the fresh draw. For any nonzero binary form $`\alpha`$ on the $t$ measured bits, its character on the measured vector thus has a fixed multiplier $`(-1)^{\alpha\cdot b(v)}`$ and uses matrix $`\sum_i\alpha_i U_i`$.

To control selection after this draw, fix the **true** selector $`v_0`$ first. The following list covers every possible refined cell through that point.

* At most $`\binom q s`$ raw subcubes, with outside bits taken from $`v_0`$. No ordering of these probes has to be paid again.
* At most $`2^{D+ak}`$ consistency sets from the charged lists of requests and their replies, all fixed jointly before the measurements.
* At most $`2^{O_h(k)}`$ correction codes and offsets, counting all physical names and tables. The freeze above is done afresh for each code. Never condition on the output having that code.

Consider any one resulting set of density at least $`\delta`$. The probability that $`r+1`$ specified linearly independent measured characters all have means of magnitude above $`\tau`$ on it is at most
```math
            2^{-(r+1)(d^2-O(ud+u))}.
```
Indeed their matrices are independent uniform by linear independence, and their multipliers are fixed even if different. Apply (1) to each. Union over the displayed list and at most $`2^{(r+1)t}`$ ordered tuples. Since $`\log_2\binom q s=O_{a,h}(k^2)`$, (2) gives failure $`2^{-\Omega_\xi(n)}`$. Integrate over the several freezes, and then over $`v_0`$. This estimate does not condition the matrices on their own protocol history. It would fail with a free measurement-dependent choice of the set called the prior digest.

At the actual refined cell and fixed new data let $`\pi`$ denote the measured-vector law of a uniform selector in the cell. This is the actual conditional law. Outside the two exceptional events, all its characters of mean magnitude greater than $`\tau`$ span a space $W$ of dimension at most $r$. Average $`\pi`$ over translations by $`W^\perp`$. This gives a probability measure which is a mixture of uniforms on affine cosets of codimension at most $r$. Its sum of absolute differences from $`\pi`$ is at most $`2^t\tau`$ by Fourier inversion. One must retain the **entire span**, since deleting all individually small coefficients inside the span need not preserve nonnegativity.

## Two consequences for the genuine score

For $`r=0`$, the approximation is uniform. The score on this uniform replacement is exactly the substituted mean for the refined cell. Thus the actual and substituted means differ by at most $`2^{-14k}+O(2^{-40k})`$ after averaging. For the absolute value **per old input** one can orient the difference by any sign of the old input fixed in advance. Use that sign also in the fixed multiplier for each nonzero character in (1). Fourier inversion of this signed measure gives a constant term equal to the mean orientation on the cell. The signed uniform replacement carries just that same term. The preceding proof then gives the same bound.

For a direct address score given the proposed vector $z$ before any probe, run the argument separately for each $z$. One can compare its weighted mass there to the uniform mass with the orientation retained. Fourier inversion bounds the error at that point by $`\tau`$ on a good cell. Even summing the exceptional probabilities over $`2^t`$ proposals costs only $`O(2^{-14k})`$ overall. In the other direction the request consisting of the $n$ linear coefficients of a measured bit gets its dot product with the old solution in one reply. Append the known constant. Returning one for equality to that candidate bit and minus one otherwise gives true mean one and fresh mean zero. The store reads the pinned slice and evaluates the deterministic old gates. No unknown solver is used.

For general fixed $r$, we must allow a mixture selected using **all late randomness**. Grant the [weighted comparison for physical parities](how-many-old-bits-can-be-omitted-before-the-signed-measurements.md#revealing-the-low-data), equations (3) and (4), with the [failure accounting for multiple tests](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#choosing-a-corrected-physical-parity). Apply those estimates to each **fixed** uniform coset and each fixed choice of the at most $h$ offsets. Any tapped early reading is the corresponding bit with its known dependence on $z$. Such fixed readings satisfy the late comparison because they depend only on the measured point and early data. The touched-site rules, untapped protected shares and the condition of no correction on a miss are unchanged. In particular there is no data dependence on the high matrix in this application before taking the simultaneous bound.

There are at most $`(r+1)2^{(t+1)r}`$ cosets to check including all choices of the equations. Constant multiples in the parent estimates absorb this number and all profile choices with failure $`O_{r,h}(m^{-4})`$. The high-label moment has order $`\Theta(k)`$, so increasing its multiplier by a **constant depending on $r$** suffices for this union. There is no union over $`2^D`$ late tests. For the uniform coset, denote its full measure by $p$ and its root marginal by $`p_0`$. Then
```math
 \|p\|_2\le2^{(r-t)/2},\qquad
 \|p_0\|_2\le 2^{r/2}/m,\qquad
 \|p_0\|_\infty\le 2^r/m^2 .
```
Outside the failure event the negative mean sign on every such coset is at most
```math
 O_{r,h}\left(k^2\|p\|_2+\sqrt k\,\|p_0\|_2+
                    k m^{1/2}\|p_0\|_\infty+m^{-3}\right)
       =O_{r,h}(\sqrt k/m).
```
By convexity this holds for the selected mixture. The errors for passing from the actual conditional score to that mixture have smaller order. Average the conditional score, charging all failures on the original law. This proves the second assertion. It does not claim a constant uniform in growing $r$.

## The reverse comparison at a growing budget

Let $g$ be the largest even integer at most $`\min(\sqrt{k},D/n,ak)`$. With a supplied computable budget and $`D/n\to\infty`$, this tends to infinity. Send the $g$ coefficient rows of the first $g$ root bits. Use $g$ replies and include the known affine constants on the receiving side. This uses at most $`gn`$ request bits regardless of which old entries were opened. The remaining root bin has size $`N'=2^{2k-g}`$.

Use the [balanced calibration](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights) on the characters for this bin, known from the supplied layout and exterior. As in the [bin comparison](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#one-question-attains-the-root-term), take the desired coefficient to be zero for every outside root. In detail, compute the balanced density using only the bin characters and the parent even power $`2j`$, $`j=\Theta(k)`$, with $`4j+2\le T`$ in the parent's notation. The square root parameter is $`\sqrt{j N'}`$, integral as $g$ is even. Use the coefficient errors of **all** the characters, including those outside the bin, in the square correction. Pair and triple orthogonality on the full mask set makes the repaired outside coefficients zero. Use fair fallback on a failed test or excess random draw.

The ideal pairing calculation still holds since $`N'`$ is exponentially large. For each outside character, the ideal signed weight is zero by independence. In the second moment the two weight polynomials with the two tested characters use at most $`4j+2`$ distinct roots in any term. The [balanced covariance argument](one-public-parity-law-with-equal-gain-at-every-legal-address.md#why-balanced-masks-suffice) bounds the expected sum of mass and coefficient squared errors for this one bin by
```math
        (2^{2k}+1)2^{8j+1}(M+1)(2/C)^k ,
```
where $`M,C`$ are the original high alphabet size and its scale constant. At parameter one $`C=512`$, $`M=O(k)`$ and $`8j\le k`$. The bound survives a union over all prefixes of even length up to $`\sqrt k`$ with total failure $`O(m^{-3})`$. These are additional public tests in the model granting layout. Retain the original list and family tests as well.

Hence on passing draws the parity law has separation advantage at least
```math
          \frac{\sqrt{j/N'}}{624}
                   =\Omega(2^{g/2}\sqrt k/m)
```
at **every** address in the chosen bin, and zero advantage outside. Here separation refers to distinct full hits as in the parent calculation. The actual address is always in the bin and a fresh uniform address is there with probability $`2^{-g}`$. To compare unconditioned signs use the same bin and same weight law throughout. The conditional success bias on a passing draw is between two absolute multiples of $`\sqrt{j/N'}`$, since the total weight after correction is between one and $`13/4`$, the acceptance probability is at least $`1/2`$, and the ideal signed coefficient is $`O(\sqrt{j/N'})`$. For the last estimate, pair the odd terms of the signed moment with the even terms of the normalizer. Each ratio is at most
```math
    \frac{2j-2i}{2i+1}\frac{(2i+1)N'}{N'\sqrt{jN'}}
           \le 2\sqrt{j/N'} .
```
Indeed in a nonzero term of the moment with $`2i+2`$ independent signs, pair the last index with one of the other $`2i+1`$, then sum the remaining even moment. Thus even the full substituted contribution costs only $`O(2^{-g}\sqrt{j/N'})`$. The actual distinct-hit probability is bounded below by a positive constant. Failure costs have lower order, with no conditioning on successful tests. This proves the third assertion. The algorithm can enumerate all masks on the $`O(k)`$ high groups, form the rational weights and take a bounded draw with polynomial cost. Off promise enforce all layout, dimensions, gate and coefficient bit bounds and decline to a fair mask if exceeded.

In contrast, if there are no added gates and only the original $q$ output bits vary, the receiver needs no store to learn the same growing prefix with high probability. The number of columns with zero entries on all $g$ rows has binomial law with expectation $`q\,2^{-g}\gg s`$. Leave $s$ of those bits unread, with a fair fallback if too few exist. Each prefix bit is then already determined. This is the reason for mixing the actual old outputs before drawing the measurements.

## A common ordering with preprocessing

For the large table above there is also a consequence for the [adaptive inspection problem](which-clauses-can-stay-unread-in-one-shuffled-address.md). Do not supply the physical slot locations. Still allow the charged replies, even from a store knowing the full clause placement before the measurement coefficients. Assume a uniform permutation of the whole list, independent of these coefficients and the table values. Leave at least
```math
              R=C'_{a,h} k L/q
```
slots unread, rounded up, with $L$ the total clause count. Here the table is still of cubic size. The same lower bounds apply. The store must not receive a free record of which slots the reader has inspected.

For each fictitious string of $`ak`$ reply bits, simulate the reader anew, extending the first-visit stream to $`L-R`$ positions even after termination. Those bits are fixed before the permutation. The simulated requests can vary, but have no additional effects on the replies in this simulation. By the [thinning estimate](which-clauses-can-stay-unread-in-one-shuffled-address.md#how-many-answers-are-hidden), the chance of fewer than $s$ unvisited active cells is at most $`2^s\exp(-qR/(4L))`$. Union over the $`2^{ak}`$ strings, choosing $`C'_{a,h}`$ large enough for total failure $`O(m^{-40})`$. This union uses **only reply bits**, even when the requests are long. It covers the actual execution with its order-dependent store. In the stronger layout model simulate physical probes by opening only the active values required, truncating before any probe past $`q-s`$. The rare truncation costs an additional $`O(m^{-40})`$ in bounded scores. For a direct address probe rerun the truncation comparison at each proposed address, charging at most $`2^t`$ times that failure. This does not extend the positive construction to a reader unaware of the layout.

## Tests and dependencies

[Python](../experiments/mixing_every_unseen_set_before_the_public_address_measurements.py) checks all $`4845`$ four-column restrictions of a small bucket map and projection. A separate finite selector lift uses $`17`$ selectors. XOR the last into each of the first $`16`$. The resulting four field letters of four bits each are exactly uniform on each of the $`34`$ restrictions after a single read. This replaces the probabilistic mixing proof in the small control only. With three outputs per side the maximum product-sign biases at binary ranks one through three were $`79/128,3/8,127/512`$.

A reply cell of mass $`7/8`$ tested at threshold $`5/8`$ gave $`17`$ heavy matrices and ten after a further sign weight. Both lists were covered by one translate of rank below three. Of $`262144`$ ordered pairs of measured product matrices, $`613`$ had two independent heavy characters. Keeping just the individually heavy characters gave negative mass at $`486`$ cells. Closing the span gave no negative cells and agreed exactly with direct averaging over each annihilator.

The `--print` trial uses $`112`$ old names, $`5293`$ old clauses, $`1404828`$ physical names and $`5795264`$ signed clauses. The one-bit lookup predicted the measured bit at every one of the $`512`$ variations of the product coefficients. The frozen prediction matched $`256`$. Both actual words passed all signed clauses. With the actual prefix one, the calibrated law had success $`9417/16384`$ including overflow and $`17539/32768`$ on the matched fresh address. This verifies the calibration interface using the supplied layout on a small instance. It does not test the asymptotic moment estimates. The signed archive replay was identical.

[Lean](../lean/SeparatedMeasuredSigns.lean) checks the separated list inequality at trust zero on Lean 4.19 with the standard three axioms. The cell, simultaneous event and physical score arguments above are mathematical. The [weighted estimates](how-many-old-bits-can-be-omitted-before-the-signed-measurements.md) are prior inputs, as are the calibrated weights. The new step is the count of independent large characters of the reached conditional law under many adaptive raw reads, with its dependence on the actual request budget.
