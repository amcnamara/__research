# One changed sign at the genuine SAT address

BIAS, family 947. Work at $c=1$ in the [odd-power family](a-prescribed-public-advantage-without-a-known-word-or-address.md), with all the [public weight and span checks](one-public-parity-law-with-equal-gain-at-every-legal-address.md). Write $`m=2^k`$ and $`\epsilon=\sqrt{k}/m`$. Take an arbitrary fixed correction budget $h$, including zero.

**One sign matters.** For every sufficiently large $k$ there is one list of proper signed ternaries and a set of $`s=\Theta((m/k^3)^3)`$ distinct literal occurrences. Changing the sign at **any one** of them gives a promised print. The original list is unsatisfiable. Measure a law on physical cuts in the same numbering on all these neighbours. For some constant $`C_h`$, every such law has **average** separation probability at most
```math
\frac12+C_h\epsilon
```
on the two **genuine satisfying assignments** of the neighbours, with the uniform average over the indicated occurrences. This includes laws chosen after seeing all the neighbours, with arbitrary preprocessing and arbitrary random bits, if one law must serve them all. The [previous simultaneous bound](when-one-parity-law-has-to-serve-all-the-surviving-addresses.md) used different assignments on a single print, including ones that falsify the private clauses.

For an unrestricted sampler whose law may depend on the entire input, the conclusion instead concerns the change of that law. If its guarantee on every promised input is $`1/2+C_h\epsilon+\eta`$ for $`\eta>0`$, it must, on average over these **actual promised inputs**,

* move its output distribution by at least $\eta$ in total variation from its distribution on the reference list, and
* read at least $`s\eta/2`$ different marked signs in expectation, even when the order of reads depends on previous answers.

Here the input supplies list entries. Charge a read of a packed block for all marked signs in that block. Any preprocessing done on the given input counts. Giving the algorithm the reference list and the marked positions free would leave the same read bound. The algorithm can solve constraints and verify candidates in any manner. At the sufficient scale with a large enough constant this forces $`\Omega(m^2/k^{17/2})`$ reads. The list itself contains all the marked occurrences. A polynomial clock can pay this price. Indeed the construction below has a direct public solver. The bound therefore exposes the cost of detecting the edit and leaves open the original question about **all** polynomial algorithms.

## Gates and signs

Use the old arity $`m_0=\lfloor m/k^3\rfloor`$. Make three disjoint banks of $p$ variables each, with $p$ a power of two of order $`m_0`$, small enough to leave room for the following gates. In each bank require exactly one variable true. Use all negative binary pair clauses within that bank and a linear size XOR chain pinned to one for the parity. Complete the binary clauses and small pins by the usual sign pairs on other variables outside the banks. The XOR outputs are separate in each bank. Pin spare names. The constraints have unique extensions. Add every clause
```math
\neg A_i\lor\neg B_j\lor\neg C_\ell
\qquad (1\le i,j,\ell\le p).
```
No other clause uses one variable from each bank. This gives the unsatisfiable reference. Reversing the first literal at a single triple forces the three indicated variables to be the selected ones. They satisfy that edited clause and every other triple clause. The old source now has exactly one word. The clauses remain proper and have unchanged scopes.

Use one common private contradiction with the prescribed expansion, the same gates and measurements and the same signed scrambling throughout. The old sign is used once. The aliases encode equality to variables, without repeating their defining clauses. Thus each variant differs from the reference at just the indicated occurrence, including after the common shuffle. Every word with guard zero has all its markers zero and its field point and suffix given by the actual measurements. The guard-one setting cannot satisfy the private clauses.

## Keeping enough measured addresses

Use the actual independent uniform rows of the generator. Their aggregates have $`t=b+l=26k`$ bits. Let $`N=2^b=m^2`$ be the field size. The measured address before the power map at the edited triple has the form
```math
d_0+U_i+V_j+W_\ell \in \mathbb F_2^t.
```
The three lists of $p$ labels are independent uniform. To see this, expose everything in the aggregate rows except their coefficients on the three banks of primary variables. Every internal gate in the old part is determined by just one index or is constant. Each unexposed column is paid exactly once in one of the three lists. This proof concerns the law of the variation across the actual words. No private answer is supplied to the algorithm.

With probability tending to one, the following hold.

1. The $`p^3`$ measured addresses are distinct. The cost of a collision is at most $`p^6/2^t`$ by a union bound, since two different triples differ at a uniform column.
2. Every first $b$ bits $z$ occurs at least $`p^3/(2N)`$ times.

For the second claim project all columns to their first $b$ bits. With probability tending to one no entry of the first list repeats, since $`p^2/N=O(k^{-6})`$. Fix such a first list. For each sum $u$ the number of pairs giving $u$ in the first two lists has distribution $`\mathrm{Bin}(p,p/N)`$. Thus with probability tending to one the largest such count is at most $k$, by the union bound $`N(ep^2/(Nk))^k`$. Conditional on these two lists, the count giving $z$ on adding the third list is a sum of $p$ independent variables in $`[0,k]`$ of total mean $`p^3/N`$. A multiplicative Chernoff bound on dividing by $k$ gives lower tail at most $`\exp(-p^3/(8Nk))`$ at half the mean. This allows a union over $N$ field points.

For each $z$ retain the first $`a=\lfloor p^3/(2N)\rfloor`$ indices producing it. Put $`R=Na=\Theta(p^3)`$. These choices precede all late coins. Each of the $R$ inputs supplies its own early readings in the signs and layout actually printed. A proposed correction on an old literal can have a different value at every one of these inputs.

## Average once before using the high list

Draw the late polynomials as in the [two scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). Write $E$ for distinctness of all $`2k`$ full hit positions at a point, and let
```math
S_L=\mathbf1_E(-1)^{L(X)+L(Y)}
```
for physical cut $L$, evaluated on the two proposed readings $X,Y$. For now include zero endpoints. In particular a point with a collision contributes zero whatever the cut does there. With probability tending to one over the late choices we have simultaneously
```math
R^{-1}\sum S_L\ \ge -O_h(\epsilon)
\qquad\text{for every } L.
```

Here is the change needed to use the [concentration estimate at this scale](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#the-estimate-to-replace). Use its visible sites, freezes and uninspected late shares. For fixed support, correction table and mask on array positions, condition on the high list and the freeze. Early values can depend on the retained index. Every ordinary mask term outside the array cancels within the pair. The [low-label interpolation step](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels) therefore gives independence through $`2k^5`$ of the remaining scores at distinct points. Their conditional means need not agree.

Average this error over **all** $R$ points at once. Concentrating inside each $z$ would lose a factor $m$. In the cited moment estimate (4) take order $`2k^4`$ and error $`\tau=k^6/\sqrt R=o(\epsilon)`$. This beats the $`2^{O_h(k^4)}`$ choices of ordinary array mask, support and table, also after integrating the support-dependent freezes. Apply the same estimate before freezing to the empirical frequencies of the visible initial strings over all $R$ points. Each is within $\tau$ of uniform simultaneously for all visible sets. The choices of edited index and of measurement coefficients used no late data.

In the mean that remains, use equation (5) of [the high average](the-price-of-improving-a-prescribed-public-advantage.md#then-average-the-high-labels-without-paying-for-every-parity) with the $a$ retained entries at $z$ in place of the full suffix average. For the desired uniform bound, the high list at $z$ still has its original law and the factorization in equation (3) of [the refined estimate](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#factorization-and-finite-differences) is unchanged. Indeed the ordinary groups have no visible hits. Their factors are fixed by the high list and the outside mask counts alone. The average over the $a$ entries goes into the bounded remaining factor. Its entire function of a proposed high list is fixed before that list is drawn. Equal multiplicities give precisely the uniform average over $z$. The refined estimate (2) now costs $`O_h(\sqrt{k/N})`$. Its union over supports already includes inspected old names. The [energy calculation](the-price-of-improving-a-prescribed-public-advantage.md#the-resulting-sign) only needs the aggregate visible frequencies. It removes the remaining point dependence with loss $`O_h(\tau)+2^{-\Omega(k\log k)}`$. This proves the stated simultaneous inequality.

On the same draw the fraction passing $E$ is bounded below by a constant with high probability. Indicators in different field groups are pairwise independent, because the high lists at different $z$ are pairwise independent and the lows are fresh at distinct points. **For equal $z$ the high list is shared.** To allow that dependence, bound the variance of the average by $`1/N`$, grouping all points of one $z$ together. Each point has expected indicator $`(d)_{2k}/d^{2k}=\Omega(1)`$. The chance of either zero endpoint at any passing point is at most $`R2^{1-d}`$. The remaining high-vector, large-fibre, span, grouping and weight premises hold with probability tending to one by the [generator estimates](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator) and the [public checks](one-public-parity-law-with-equal-gain-at-every-legal-address.md). These are properties of the common address transport and late coefficients, since every old source after an edit has a unique solution and the same freely variable formal markers.

Fix a simultaneous success of all these tests and keep the $s$ passing edits. Then $`s=\Theta(R)`$. On these edits the two readings really are the two satisfying words. Converting the signed sum to separation and dividing by $`s/R`$ proves the first claim. It holds for mixtures by linearity.

## Where the read bound stops

Let $`P_i`$ be the law chosen on the neighbour indexed by $i$, and $`P_0`$ the reference law. All laws are on physical cuts. Even an invalid output off promise can be replaced by a fixed cut. Compare each $`P_i`$ with $`P_0`$ evaluated **on that same neighbour's actual two words**. The mean gain is at least $\eta$, so the mean total variation is at least $\eta$. This statement does not identify a change in distribution merely because one fixed parity behaves differently on different pairs.

Couple the sampler tapes. On a fixed tape let $q$ count the distinct marked signs read on the reference. The outputs coincide on all but at most $q$ neighbours. The neighbour at the $j$-th first read incurs at least $j$ reads and the other $`s-q`$ incur at least $q$ each. The average number of distinct marked signs read on the actual inputs is at least
```math
\frac{q(q+1)/2+(s-q)q}{s}\ \ge\ q/2.
```
Now average over tapes, using $`\mathbb E q\ge s\eta`$. This is an ordinary classical query argument. It applies equally to a program that first tries to find both satisfying assignments. It permits exactly the kind of scan that defeats a stronger conclusion here.

In fact on this family try every signed triple of names and one further signed name. One choice fixes the three selected variables to one in the original signing and the guard to zero. Repeatedly propagate clauses after also collecting shorter clauses from all their proper paddings. At-most-one forces all other bank variables off, and the chains, markers, pins, private bits and gate values are fixed. All array cells having equal readings are forced. Try one more site in both signs. A differing cell fixes all other differing cells by the printed pair relations. Verify each word on the original ternaries and choose a coordinate of disagreement. All guesses and propagations take polynomial time even off promise. Thus this is also a direct falsification of an attempt to deduce **unrestricted** hardness by making the reference array hide a single changed sign.

## Actual signs of the two comparisons

[The replay](../experiments/one_reversed_literal_for_each_genuine_pair.py) at `887bd9139` uses the small five-bit measurement example with bank sizes four, four and two. It calls the [signed conditional reader](../experiments/an_excluded_address_on_one_signed_literal.py) at `d12b801ce`. On one ordering with 1,110,940 variables and 4,614,897 clauses there are 32 indicated signs. For each edit it verifies the two full words against the changed list. The recovered eight group changes occur four times each. This checks the signs and addresses at reduced dimensions. It cannot substantiate an asymptotic concentration bound.

**Why the law is the same.** The initial separation of names and detection of the diagonal use unchanged incidences and short clauses. A changed old scope forbids just one of eight patterns. It yields no binary clause or affine line. It cannot complete a product equation because there is no binary implication between different banks. All projection data, all propagation downstream of the projected address and the canonical physical numbering are unchanged. The replay therefore performs the large common elimination once. The weight calibration with $`j=2`$ gives the same separation probability $`10134233/16777216`$ everywhere. This forces the small parameter in the test, bypassing the asymptotic size guard.

Also, in the [one-literal comparison](one-conditional-loop-on-the-two-signed-words.md#which-proposals-are-excluded), if the tested literal is **on** an edited scope then three or four of the four local patterns survive the pin. They span the entire pinned affine plane. The replay checks these implications with both signs at all three positions of each edited scope. Thus every exclusion and the resulting law on physical cuts agree between prints, even at a changed name.

There are 42,128 exterior names. Of their 84,256 signed trials the counts excluding zero, two, four, five, six, seven and eight vectors respectively were 64,484, 6,212, 6,860, 3, 6,212, 1 and 484. Excluding many vectors is compatible with having **no matched gain**. At every substituted address of every edit, the true polarity of every tested name still allowed the corresponding group change. The test covers 43,139,072 contexts as follows.

* On the 512 source positions the 524,288 checks recompute the sums and powers when changing the measured bits. A reserved share can always avoid the tested answer. Restoring the old value of that answer on the test side is equivalent to changing one of the four other answers if the tested name is the first raw answer itself. Copies receive the same treatment and their own signed exclusion tests.
* Later exterior positions other than those copies depend only on the eight power and suffix coordinates and constants. The program checks this by walking their dependencies. The starting coordinates, and hence these positions, agree with those of the real edit at the proposed address. Testing the latter once covers every source at that address.

The [conditional parity calculation](one-conditional-loop-on-the-two-signed-words.md) then gives exactly one half on both sides. As an adverse control, take those seven-pattern scopes whose three constituent pairs each occur in more than one such scope. One exceptional polarity relative to the other occurrences identifies the selected bank triple. The solver uses no permutation key. On all 32 inputs, the first additional signed guess ordered by direct consequences completed every exterior bit. Its public group parity separated the verified pair each time. This is a restricted test of the conditional rule, and a successful unrestricted use of these particular clauses.
