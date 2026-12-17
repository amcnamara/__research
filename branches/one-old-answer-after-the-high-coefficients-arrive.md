# One old answer after the high coefficients arrive

**BIAS, r1875.** In the [split of the signed input](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#what-is-held-back), let the side with the late data choose **one** Boolean question of the old side. Only its answer is returned. How many bits are needed to specify the question?

Use $`c=1`$ and the [public power chart](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). Write
```math
  m=2^k,\quad N=2^b=m^2,\quad D=bT/2,\quad \ell=\log_2 M,\quad
  r=2k,\quad M L=d .
```
The binary dimension of the powers is $`D=\Theta(k^2)`$. Each of the $r$ group labels has $`\ell`$ bits, $`512k\le M\lt1024k`$, and each group has $`L=\Theta(k)`$ diagonal sites. Write $s$ here for the **feedback** length, the bits from the late side specifying the question. The cost of the single answer is separate. The following concern the actual signed pair.

* Any fixed separation excess $`0\lt\delta\lt1/4`$ has feedback threshold $`D-\ell+O_{h,\delta}(1)`$ on the indicated distribution. This counts even an unbounded encoder with access to the entire old solution and a final reader with any fixed number $h$ of correction positions. The answer needs to be computable for an algorithmic use.
* More precisely, at $`s\le D`$ the excess is at most
```math
                 O_h\left(\frac1k + 2^{(s+\ell-D)/2}\right).          \qquad (1)
```
At $`s=D-\ell+1-g`$ with $`0\le g\le\log_2 k`$ it has order $`2^{-g/2}`$ when the old side knows the root. At $`g=0`$ it reaches $`1/4-O(1/k)`$. With unlimited feedback the maximum is $`1/4+\Theta_h(\sqrt{k}/m)`$.
* For the smaller goal of **unbounded growth relative to the prescribed scale**, bounded $`s/k`$ is insufficient. Any $`s/k\to\infty`$ suffices when the old side knows the root. The latter comparison is pointwise on the publicly reconstructed quotient. It does not use a typical distance of the unknown solution from other inputs.

Use the old sign law of the split. The old solution is uniform, the measured root $z$ and first $`24k`$ suffix bits $y$ are jointly uniform, and the late data is fresh. This can be imposed by independent old sign flips in any fixed unique instance and full-rank old measurements. Keep all other early data, orders and complements fixed. The distribution on genuine pairs is the resulting law restricted to the distinct-hit event $E$ and the original promises and public checks. The probability of $E$ is $`p_*=\Omega(1)`$. Loss of the checks on $E$ costs $`O_h(m^{-4})`$ before conditioning. On the upper constructions use iid old measurement rows as in the [reconstruction](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout). The extra failures of that reconstruction are negligible.

Fix every tape before studying the lower bound on feedback. We have a library of at most $`2^s`$ arbitrary Boolean tests on the old data, specified before the late draw. The late reader can see all the generating parameters other than the hidden old information, choose one test, and specify two arbitrary physical cuts for its two answers. This includes tests chosen from a public dictionary whose entries have unlimited computation cost. In particular the negative result still allows nonlinear questions and unlimited consultation of the old clauses on the answering side. A direct joint computation on the full formula need not have this restriction.

## Two facts about the power signs

Use normalized inner products on the $N$ roots. For $`u\in\mathbb F_2^D`$ put $`P_u(z)=(-1)^{u\cdot X(z)}`$, where $`X(z)`$ is the list of binary coordinates of the first $`T/2`$ odd powers.

**Coherence.** For different coefficients,
```math
                   |\langle P_u,P_{u'}\rangle|\le (T-2)/m .
```
This is the ordinary additive Weil bound, as stated for the traces used here in [Kopparty, Ta-Shma and Yakirevitch, CCC 2026, Theorem 1.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.35/LIPIcs.CCC.2026.35.html). A binary linear functional on each field entry is a trace against a fixed coefficient by trace duality. The resulting nonconstant polynomial has odd degree at most $`T-1`$, hence cannot have the exceptional form $`g^2-g+c_0`$. We use this rational-function-field case only. In particular there is no appeal to the Hermitian-code extension.

**List energy.** Put $`\epsilon=2^{-\lfloor k/10\rfloor}`$. For any fixed real function $w$ bounded in magnitude by one, let $`c_u=\langle w,P_u\rangle`$. Then for large $k$,
```math
             \sum_{u: |c_u|\ge\epsilon} c_u^2\le \frac43 .           \qquad (2)
```
Compare the normalized-vector proof of the [Johnson bound, Sudan, Theorem 4](https://people.seas.harvard.edu/~madhusudan/papers/2000/ifip.pdf#page=5). Here we keep unequal signs and weights. If the left side is $B$, pair $w$ with $`\sum c_uP_u`$ on that list. The pairing is $B$ and the squared norm is at most $`B+B^2/4`$, since each off-diagonal inner product is at most $`\epsilon^2/4\le |c_u c_{u'}|/4`$ in magnitude. Cauchy gives the result. [OneOldAnswer.energy](../lean/TwoLargeCoefficientsAtOneFeedbackQuestion.lean) checks this inequality over rationals given the energy, coherence and reading hypotheses. The same argument over reals is used below.

Write the ordered high labels as $`H_i(z)=a_i+A_iX(z)`$, with independent uniform matrices and offsets. Except with probability at most $`2^{r\ell-D}`$, all $`r\ell`$ rows of the matrices are independent by a union bound. On this event **any** function of the $r$ labels with Fourier coefficient sum in absolute value at most $B$ has root average within $`B(T-2)/m`$ of its average on fresh uniform labels. Every nonconstant character becomes a signed nonconstant power sign. We will only use small sums or truncate first.

## From the physical reader to products of one label function

For each possible answer of each library question let $`w(z)`$ be its conditional probability given the root, averaging over all suffixes and all old assignments above the point. The weights lie in $`[0,1]`$. There are at most $`2^{s+1}`$ of them, independent of the late draw. No procedure for computing these probabilities is assumed.

Use the full paid sign $`{\bf1}_E(-1)^{C(W_0)+C(W_1)}`$ for the reported cut $C$ on the two generated words. The following errors are for the unnormalized contribution from an answer set. We need both its lower bound for arbitrary cuts and the two-sided estimates for constructing a particular cut.

* Changing the correction can affect this sign only if some inspected array cell can change. This requires a hit touching one of at most $`2h`$ diagonal indices. For fresh low labels, averaged over roots, each such index is hit with probability at most $`(r/M+o(1))/L=O(1/k)`$, using coherence on each high label and a union bound on steps. The same upper bound up to a negligible error holds simultaneously on the print. Indeed, for fixed root the original independent field polynomials realize independent uniform lows through order $`2k^5`$ on suffix points. Apply the [even moment estimate](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels) and union over roots and sites. We can discard the old-set indicator for this error.
* All non-array terms in the ordinary parity cancel. Average over the initial latent vector and the low labels afresh at each point. Over the suffixes at a fixed root the summands include the answer-set weights conditional on both root and suffix. They remain bounded by one. The same moment at order $`2k^4`$, with error $`k^6 2^{-12k}`$, permits a union over roots, all $`2^{O(k^4)}`$ array parities and the $`2^{s+1}`$ sets. No support-dependent exposure is needed now. This replaces all low averages with failure $`\exp(-\Omega(k^4\log k))`$. With fresh lows the conditional weights average to $`w(z)`$.
* For an ordinary array parity, let $g$ be its sign on the array of an initial latent vector. For given diagonal change $v$ its averaged sign is $`\sum_P\widehat g(P)^2(-1)^{P\cdot v}`$ by orthogonality, a convex combination. It suffices to handle each diagonal mask $P$. No enumeration of this combination by the reader is required.

For a diagonal mask let $`f(i)\in[-1,1]`$ be the mean of its signs on the $L$ positions in group $i$. All such profiles number at most $`(L+1)^M`$. Let $`j_i`$ count the visits to group $i$ in a list $I$. Write
```math
         C_2(I)=\sum_i\binom{j_i}2,\qquad
         \mu=\binom r2/M,\qquad
         \Psi_0(I)=e^{-\mu/L}\big(1-(C_2(I)-\mu)/L\big).
```
The fresh-low sign including distinctness, averaged with $`w(z)`$, differs by $`O(1/k)`$ from
```math
              \mathbb E_z w(z)\Psi_0(H(z))\prod_{i=1}^r f(H_i(z)).     \qquad (3)
```
Here and below the implicit constants can depend on $h$. We justify the approximation uniformly in $f$ and $w$.

### Keeping the distinctness weight

The distinctness probability is $`\Psi=\prod_i (L)_{j_i}/L^{j_i}`$. On distinct hits the visits within each group are sampled without replacement. Put $`d_i=1-|f(i)|`$, $`B=\sum_i d_i`$ and $`Z=\prod_{i:j_i=1}|f(i)|`$. Couple the signs within one group to independent draws by resampling on a repeat of a previously retained site. At visit $t$ the repeat probability is $`(t-1)/L`$. Conditional on this event the old and replacement sites both have uniform marginal by exchangeability. Their signs disagree with probability at most $`d_i`$, by testing for a minority sign. Hence the error replacing the conditional product by the independent product, **after multiplying by** $`\Psi`$, is at most
```math
                       \frac{Z}{L}\sum_i j_i(j_i-1)d_i .
```
For overfull groups the paid error is zero. For the others telescope over nonsingleton groups. Singleton factors are unchanged throughout.

The mean square of the sum on the right is $`O(B^2)`$ over roots. Each $`j_i`$ has bounded fourth moment by comparison to iid group labels, expanding in at most four visits. Indeed the product of indicators of prescribed label values has Fourier absolute sum at most one, so the error summed over the visit choices is negligible by coherence. Also
```math
             \mathbb E_z Z\le C e^{-c_1 B}+O(k/N)
```
simultaneously for all profiles except with late probability $`O(m^{-4})`$. This is the singleton envelope estimate in the [sparse-part proof](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#a-bounded-test-for-a-sparse-part), applied just with unit weights. More explicitly, round the minority counts down on the same grid. Replace the corresponding singleton factors by $`1-x_i/L`$ for rounded counts $`x_i`$, increasing them. There are only $`\exp(O(k))`$ such envelopes, including the exact grids. The iid means are $`O(e^{-c_2B})`$ by the Poisson estimate there. Variance is at most the mean, so the even Bernstein estimate gives the displayed bound by absorbing the geometric mean error. This union does not contain the library. Cauchy, $`Z^2\le Z`$ and $`B\le M`$ give the claimed $`O(1/k)`$ replacement error.

Next $`\mathbb E_z|\Psi-\exp(-C_2/L)|=O(1/k)`$. Compare each $`1-u/L`$ to $`\exp(-u/L)`$ through the first zero, with total difference at most $`\sum_i j_i^3/L^2`$. If there is a zero the exponential product can only decrease on adding the remaining factors. Use the bounded third moments. For iid labels the count $`C_2`$ has mean $`\mu`$ and variance at most $`\mu`$ since the pair equalities are pairwise independent. The first two moments over roots differ by negligible errors by the same four-visit comparison. Taylor expansion at $`\mu/L`$ now gives mean absolute remainder $`O(1/k)`$. This proves (3). It also gives
```math
                    p_*=e^{-\mu/L}+O(1/k)
```
by the iid version without any mask.

As a function of $I$, $`\Psi_0`$ has constant coefficient $`e^{-\mu/L}`$. Its other Fourier coefficients are $`-e^{-\mu/L}/(ML)`$ on patterns putting the same nonzero character on just two visits. This follows from the character expansion of an equality. In particular its Fourier absolute sum is $`O(k)`$.

## Why only one repeated character can contribute appreciably

Use binary characters of the group alphabet. Write $`\rho=\max_\lambda|\widehat f(\lambda)|`$ and choose a maximizer $`\lambda`$. Set $`F=M(1-\rho)`$. For a suitable sign $`\sigma`$,
```math
         f(i)=\sigma\,(-1)^{\lambda\cdot i}(1-e(i)),
   \qquad 0\le e(i)\le2,\qquad \sum_i e(i)=F .
```
The Fourier absolute sum of $e$ is at most $F$ by the triangle inequality, and that of $f$ is at most $`1+F`$.

We first describe an event for coefficient comparisons. Condition on any tail of label matrices, leaving the first $j$ labels free. For a function $W$ of roots bounded by one, fixed under this conditioning, call a nonzero pattern $`\nu=(\nu_1,\ldots,\nu_j)`$ large when
```math
        \left|\left\langle W,P_{\sum_i A_i^{\mathsf T}\nu_i}\right\rangle\right|
                 \ge\epsilon .
```
The offsets just change the sign. For distinct nonzero patterns the two indicated coefficients are independent uniform $D$-bit vectors, since distinct nonzero vectors over the binary field are independent in pairs. By (2) the probability of having **two** large patterns is at most
```math
        2^{2r\ell}\left(\frac{4}{3\epsilon^2 2^D}\right)^2.
```
This works for $`j=r`$ and $`W=w`$. It also works after multiplying $w$ by the product of the remaining $f$ values and by one character on those remaining labels. Take a union over every $j$, every possible profile, every character of the tail and all library sets. The failure cost is
```math
                       2^{s-2D+O(k\log k)} .
```
The argument conditions separately and then integrates. It needs no independence between tests. In fact it works for any preselected family of at most $`2^{D+O(k)}`$ functions bounded in absolute value by one, including signed weights. Use nonnegativity specifically when bounding the contribution of the constant character to a separation excess.

### Profiles far from a character

Suppose $`F\gt(\log_2 k)^2`$ and take
```math
            j=\left\lfloor\frac{k}{100\log_2(2+F)}\right\rfloor .
```
Expand $`\Psi_0`$ into characters and deal with one such term at a time. Keep the last $`r-j`$ labels in the weight $W$. Expand the product on the first $j$ labels in characters. Its Fourier absolute sum is at most $`(1+F)^j\le2^{k/100}`$, and each individual coefficient is at most $`\rho^j`$. Multiplying by the specified character just permutes the coefficients. The constant pattern and at most one nonconstant large pattern together cost at most $`2\rho^j`$. The remaining terms cost at most $`\epsilon 2^{k/100}`$. Since $`M\lt1024k`$,
```math
                 \rho^j\le \exp(-jF/M)=o(k^{-A})
```
for every fixed $A$, uniformly on this range. Indeed $`F/\log_2(2+F)`$ grows faster than $`\log k`$ there. Even summing with the $`O(k)`$ Fourier absolute cost of $`\Psi_0`$, (3) is $`o(1/k)`$.

### The other profiles

Suppose $`F\le(\log_2 k)^2`$. Expand the product $`\prod_i(1-t e(I_i))`$ at $`t=0`$ through order $`p-1`$ with $`p=\lceil 8(\log_2 k)^2\rceil`$, evaluating at $`t=1`$. The pointwise absolute remainder is at most the elementary symmetric function of order $p$ of the $e$ values. Indeed each untouched factor has absolute value at most one for $`0\le t\le1`$. Under iid labels the mean bound is
```math
                 \binom rp (F/M)^p \le (\exp(1)\,rF/(Mp))^p ,
```
smaller than every inverse polynomial in $k$. On the roots the added error is at most $`\binom rp F^p (T-2)/m`$ by coherence. This is $`m^{-1+o(1)}`$. The same truncation works with the bounded weight and $`\Psi_0`$, which costs at most $`O(k)`$. The Fourier absolute sum of the truncated product is bounded by $`\sum_{i\lt p}\binom ri F^i=2^{o(k)}`$. Restore the repeated character and multiply by $`\Psi_0`$. Now every nonconstant pattern except possibly one contributes in total at most $`\epsilon 2^{o(k)}`$. At the constant and that one exceptional pattern, the exact coefficients can replace the truncated ones with error $`o(1/k)`$ by the iid remainder estimate.

For clarity, the exact coefficients of $`\Psi_0(I)\prod_i f(I_i)`$ obey
```math
       e^{-\mu/L}\rho^r\,{\bf1}[\nu=(\lambda,\ldots,\lambda)] + O(1/k)
```
at **each** pattern $`\nu`$. For the constant part of $`\Psi_0`$ this uses even $r$ and the bound $`(F/M)\rho^{r-1}=O(1/k)`$ for any mismatch. To see the error from the centered pair count, let $u$ count mismatches. Each pair of visits contributes, apart from the common factor of magnitude at most $`1/(ML)`$, a sum over nonzero shifts $`\beta`$ of the two shifted coefficients multiplied by all other unshifted coefficients.

* If both pair positions matched $`\lambda`$, the sum over shifts of the two coefficients is at most $`1-\rho^2\le2F/M`$ by Parseval. Include the product bound $`\rho^{r-2}`$ and sum over at most $`r^2`$ pairs. After the common factor this is $`O(1/k)`$.
* Otherwise the shifted sum in absolute value is at most one by Cauchy. There are at most $`ur`$ such pairs, and the other factors cost at most $`(F/M)^{\max(0,u-2)}`$. The total is $`O(1/k)`$ since $`F/M\le1/2`$ for large $k$.

This proves that, for a nonnegative old weight, (3) is bounded below by
```math
          -\max_{\lambda\ne0}
                 \left|\left\langle w,P_{(\sum_i A_i)^{\mathsf T}\lambda}
                         \right\rangle\right|-O(1/k).               \qquad (4)
```
When the selected repeated character is constant its main coefficient is positive. The convex combination for the full array does not increase this bound on the loss. The estimate remains valid after choosing the mask and correction on the basis of all late data.

## The feedback bound

For any fixed nonzero $`\lambda`$, the sum of the corresponding high rows is uniform in $`\mathbb F_2^D`$. By (2), for any fixed old weight, the expected square of the associated correlation, retaining only its values of magnitude at least $`\epsilon`$, is at most $`4/(3\cdot 2^D)`$. Sum over at most $`2^{s+1}(M-1)`$ choices. The expectation of the maximum absolute correlation, **before** discarding small values, is at most
```math
                 \epsilon+\sqrt{2^{s+1}M\,4/(3\cdot 2^D)} .
```
This estimate uses the unconditional high law. Restricting the maximum to good draws and charging failures separately is valid. Apply (4) to each of the two cuts of the selected question. Add the paid errors, divide the loss in mean sign by $`2p_*`$ and include the cost of the checks. This proves (1).

There is also a sharp ceiling with no limit on feedback. Freeze the two possible cuts before seeing the answer. Write $`S_0,S_1`$ for their signs of change. Even choosing the better outcome cannot avoid failure on
```math
                 \tfrac14 {\bf1}_E(1+S_0+S_1+S_0 S_1).
```
The last term uses a parity and at most $`2h`$ correction positions. Apply the [zero-message estimate](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#what-is-held-back) to each nonconstant term. Each has paid expectation at least $`-O_h(\sqrt{k}/m)`$, since no term uses a message from the old side. This gives the upper bound $`3/4+O_h(\sqrt{k}/m)`$. Conversely take two independent masks from the [equal-gain law](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights). Send the first mask's whole table of separating roots, ask if it separates, and take the second on a negative answer. This succeeds with probability at least
```math
                        1-\left(1/2-a_1\sqrt{k}/m\right)^2
```
on each genuine member with the answer available. This calculation uses masks on the recovered groups, so the table does not require knowing the suffix.

## Finding short questions on the physical input

First recover the old names, the erased table and the actual root quotient as in the [signed reconstruction](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout). Order the roots by the values of the echelon basis of old masks there. The basis consists of physical rows. It depends only on the kernel of the early root map, which predates all late data. The answering party can use the early map or equivalently that basis, fixed before the late draw. On the late side the erasure calculation recovers it without the old signs. Keep the recovered group labels in any order. For each root there is a binary column
```math
                         J_z=\sum_i e_{H_i(z)}
```
on these groups by the [within-root calculation](one-public-parity-law-with-equal-gain-at-every-legal-address.md#which-grouping-is-visible). For instance, associate a table entry to a recovered root by comparing its group column, since the columns are distinct across roots. The [projected chart](a-prescribed-public-advantage-without-a-known-word-or-address.md#what-the-signed-reader-can-derive) gives the span of the constant and the power coordinates as functions on this ordered set. The chart up to invertible affine change suffices. Equivalently this span is intrinsic to the early root map and the public powers. It too is available before the late draw in the split. Reduce this span modulo constants by taking representatives vanishing on the first root and use its canonical echelon basis. There are $D$ vectors.

Intersect this space with the mask responses $`z\mapsto v\cdot J_z`$, again normalized at the first root. Its dimension is at least $`\ell`$ whenever the high matrix has full row rank. Indeed the masks reading one linear character on every group give the coefficients $`(\sum_i A_i)^{\mathsf T}\lambda`$, an injective map, and all nonzero power coefficients give nonconstant functions.

### Which masks are recovered

Except with negligible probability, before reduction of the responses modulo constants the masks passing the test are exactly the affine functions of the hidden binary group label. Thus these functions also recover the alphabet up to affine relabeling. This assertion does not give the individual ordered high matrices.

To see it, fix a nonaffine mask, with sign profile $f$ taking values in $`\{-1,1\}`$, and hold the last $`r-1`$ labels fixed. A successful choice of the first label means that the product of the $r$ signs is a signed power sign. If two first labels are successful, then
```math
                         f(H_1(z))f(H'_1(z))
```
is itself a signed power sign. Suppose their combined $`2\ell`$ rows are independent. The Walsh expansion then has distinct power coefficients, and each term has magnitude at most $`(1-2/M)^2`$, since $f$ disagrees with each signed character somewhere. Its Fourier absolute sum is at most $M$ by Parseval and Cauchy. Correlation in magnitude with any power sign is at most
```math
                     (1-2/M)^2+M(T-2)/m \lt 1
```
for large $k$. This contradicts success. If there exists any successful first label with independent rows, fix one such label. A fresh successful matrix must have a nonzero row combination in its fixed span, allowing the zero combination value for deficient rank. This costs at most $`2^{2\ell-D}`$ by a union bound. If there is no such first label the rank failure alone costs less. Union over $`2^M`$ masks costs $`2^{M+2\ell-D}`$. The comparison only proves a property of the intersection. It never uses a list of proposed binary encodings in the implementation.

### One returned bit

Take any nonconstant mask response in the intersection with the first $`\ell-1`$ coefficients zero in the canonical basis. This is possible by dimension, using binary linear elimination. Send the remaining $`D-\ell+1`$ coefficients. The answer is the normalized function at the genuine root. The late side restores the known constant.

With $g$ final bits omitted, use $`d_1=2^g`$ independent public fair signs, one per possible completion. The old side multiplies each completed function sign at the genuine root by the corresponding public sign and returns the majority of the results. Use a fixed tie sign. The late side removes the factor belonging to the actual completion and adjusts the constant. At **every** root, for every completion chosen before the public signs, the correlation with the correct prediction is
```math
             h_{d_1}=\mathbb E\left|\sum_{i=1}^{d_1}\xi_i\right|/d_1
                        =\Theta(d_1^{-1/2})
```
for iid fair signs $`\xi_i`$. Symmetry makes all coordinates equal, their sum gives the identity, and the second and fourth moments give the order. This uses the majority calculation of [Ambainis and collaborators, Theorem 2](https://arxiv.org/pdf/0810.2937#page=8) with random signs. There is no postselection on the public signs.

Use the chosen parity when separation is predicted, a fresh fair parity otherwise. If the chosen parity itself separates with probability $p$ on a set of genuine trials, the resulting success is
```math
                          \frac14+\frac p2+\frac{h_{d_1}}4 .
```
For the selected nonconstant response, $`p=1/2+O(1/k)`$ on the stated distribution. Indeed apply (3) with unit weight. The corresponding full repeated nonzero character times any term of $`\Psi_0`$ remains nonconstant for $`r\gt2`$. The total discrepancy from the zero iid mean is at most $`O(k)(T-2)/m`$, in addition to the charged errors. The concentration and coherence estimates held simultaneously, so this works for the selected mask. It also bounds the mean paid sign under a fresh uniform root and suffix on this same print by $`O(1/k)`$ in absolute value, regardless of the old answer and of how it selects between this mask and the fair fallback. Thus the real separation excess is $`h_{d_1}/4+O(1/k)`$, and the [substituted minus genuine paid sign](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) is $`p_* h_{d_1}/2+O(1/k)`$. This proves the near-threshold claims.

## Crossing the smaller scale

For $`s=O(k)`$ the split bound with one answer gives $`O_h(\sqrt{k}/m)`$ excess with the implicit constant also depending on the feedback ratio. For growing ratio the old side can instead be asked a different question. Let $n$ be the largest power of two at most $`\min(N,s)`$. Use the preassigned order of the roots and make $n$ equal bins. Choose a uniform mask of groups and write $`E_z`$ here for the sign of its change at $z$. These signs are individually fair and pairwise independent since the group columns are distinct and nonzero over the binary field. Use iid public fair signs $`R_z`$. Send the $n$ majority signs, one per bin, of
```math
                                   R_z E_z .
```
The answering side returns the majority from the genuine bin multiplied by the genuine $`R_z`$. Apply the same parity or fair fallback. The resulting success at each genuine pair on the checked quotient is exactly
```math
                         1/2+h_{N/n}/4 .
```
For a different root in the substitution, condition on the chosen mask and average the signs $R$ first. The return has conditional mean $`h_{N/n}E_z`$. The excess evaluated at the different root vanishes after averaging the mask, by pairwise independence. Equality of roots preserves the full excess, even when suffixes differ. Thus under uniform substitution counting the original distinctness requirement and charging all discarded draws, the paid sign difference is
```math
                \frac{p_*}2 h_{N/n}(1-1/N)+O(m^{-3}).
```
For the payment, before the discarded draws the probability of distinctness is $`p_*`$ at each fixed root and suffix. There is no need for an assumption that the empirical fraction of distinct suffixes is exactly constant across the roots. The difference and the real excess grow without bound relative to $`\sqrt{k}/m`$ if $`s/k\to\infty`$.

All table and root operations use polynomially many steps in the print length. The omitted-bit calculation uses $`d_1\le k`$ public bits, the bin calculation at most $N$ signs in addition to the mask. All orders can be fixed before the signs. Impose the size, rank and table checks of the reconstruction with the same polynomial cutoffs, returning a fair parity on failure. The answering step uses the actual old root in these achievability arguments. Its acquisition is uncharged in the communication comparison. The first side in a genuine public algorithm must derive what it returns from the old formula and permitted early data. That is the missing step on arbitrary sources.

## Physical check with no supplied word

The [signed test](../experiments/one_answer_after_the_public_power_coordinates_are_chosen.py) uses the shuffled, complemented instance with 1,236,892 names and 5,118,749 clauses. The input to the calculation is just the arity and signed triples. The previous reconstruction separates 37 old positions and 222 clauses, giving a five-bit key and eight distinct group columns. The three early ordering questions are obtained by lifting the annihilator of equal-column differences to physical masks and taking a basis in sorted order. This calculation is invariant under changes of the late key basis.

The 32 actual inputs use all the verified representatives of the five-bit keys. Complement the old clause polarities by the vector moving the original old word to each representative, keeping all measurements and all other clauses fixed. The original word is needed in making the test inputs only. The old answer routine sums odd literal equations derived from the clauses, using the extra property of these old inputs that each clause has odd literal parity at the unique solution. Each moved solution is checked on the changed clauses. The two extensions at every key were checked on the unchanged clauses by the erasure calculation.

Here $`D=6`$ and $`\ell=3`$. The power space with constants consists of the even-weight tables on eight roots. Indeed its positive exponents give the two Frobenius orbits of one and three, each with zero sum over the field, and together with constants they have dimension seven. Every such response occurs in this small example, so the intersection has dimension **six** modulo constants. The extra masks are outside the asymptotic identification event. All fifteen nonzero four-bit questions were tested after dropping two coordinates and restoring the constant at the receiving side.

| Number of questions | Genuine success | Matched success |
|---:|---:|---:|
| 6 | $`5/8`$ | $`7/16`$ |
| 5 | $`3/4`$ | $`1/2`$ |
| 4 | $`7/8`$ | $`11/16`$ |

For zero through four erased bits, exhaustive signed majority counts multiply the differences in the table by
```math
              1,\quad 1/2,\quad 3/8,\quad 35/128,\quad 6435/32768 .
```
Independently, on the recovered columns, all 256 masks and 256 sign patterns give pointwise excesses $`35/512,3/32,1/8,1/4`$ for one, two, four and eight bins respectively. The matched excess is one eighth of the corresponding number.

```sh
python3 -B experiments/one_answer_after_the_public_power_coordinates_are_chosen.py --signed
D=$(pwd)
cd ../math
~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/TwoLargeCoefficientsAtOneFeedbackQuestion.lean"
```

The Python and Lean 4.19 checks passed on a clean archive of `1f6425969`. The energy proof used trust zero with `propext`, `Classical.choice` and `Quot.sound`. The probabilistic estimates, public reconstruction and communication comparisons above are mathematical arguments. None excludes unrestricted polynomial computation on the combined signed input.
