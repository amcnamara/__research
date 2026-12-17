# Two failed tests can share a diagonal price but three need not

December 17, 2026. BIAS, family 947, r1875.

An adversary chooses a list of public cuts. Price performance on the genuine pairs where **all** the listed cuts fail to separate. Use the [single-price experiment](changing-the-root-prices-before-asking-about-the-retained-record.md#what-is-priced) on the actual generator at parameter one, including the same uniform independent old complements, independent exterior $D$, eligibility event $E$ and two signed words. Consider the following three conclusions.

* For **two** arbitrary pricing parities, each optionally corrected at a fixed number of positions, the polynomial comparison at any fixed precision $`\varepsilon\sigma`$ still works. Here $`m=2^k`$ and $`\sigma=\sqrt k/m`$. So does its implication for a sufficient genuine gain and its sharp price for an old record. The computation uses a single joint distribution of two diagonal masks preserving three different marginals.
* For any fixed number of pricing masks already on the diagonal, the same results hold. The pricing tuple can use genuine partial groups in arbitrary orientations. Its **joint** placement matters.
* For **three** quadratic price tests implemented by ordinary parities on the printed array, even the law of a visible six-bit projection conditional on all three failures can have total variation distance $`1/8+o(1)`$ from the nearest mixture of simultaneous diagonal failure laws. This holds on typical actual generator exteriors. One may allow up to $`s=o(k)`$ diagonal masks per component, $`s\ge3`$. For fixed $s$ even bounded corrections to the diagonal masks do not close that distance. This concerns simulation of a pricing distribution. It does not say the optimal value of the game differs, that the projection reveals the genuine word, or that every algorithm must use a diagonal simulation.

## Pricing several failures

Use $s$ for the number of prices, $P$ for the report and $`B_i`$ for the prices. Put $`B_a=\sum_i a_i B_i`$ for binary $a$ of length $s$, with the sum interpreted as XOR. Use $`b_F=\mathbb E_X S_F`$ for the signed agreement mean, zero on ineligible trials, at a uniform old word $X$ with $D$ fixed. The game entry is
```math
     -\frac{\sum_a b_{P+B_a}}{\sum_a b_{B_a}}.                          \qquad (1)
```
This follows by expanding the product of the failure indicators. The denominator is $`2^s`$ times the probability of eligibility and simultaneous failure of the pricing masks. One may repeat an action or use the empty mask. For fixed $s$ the denominator is bounded away from zero on the same good exteriors as before. The empty term is the empirical eligibility mass, $`e+O(\sigma)`$, $`e=(d)_{2k}/d^{2k}=\Omega(1)`$. Every other term is at least $`-O_{s,h}(\sigma)`$ by [the pure and correction bounds](changing-the-root-prices-before-asking-about-the-retained-record.md#preserving-products), applied to a joint report with at most $`(s+1)h`$ positions.

At trial value $`t=O(\sigma)`$, use the linear inequalities on
```math
           \sum_a (b_{P+B_a}+t b_{B_a}).                              \qquad (2)
```
The same positive-term argument applied to the fixed number of summands removes all corrections with $`O_{s,h}(\sigma/k)`$ threshold slack. Replace pure means by $K$, the means with fresh low labels and fresh starting vector conditional on each high list. Retain the actual high lists. As before we use a diagonal strategy for **one** player to handle the other. In particular against a diagonal pricing tuple the respondent reduces to one common distribution of diagonal masks, translated by $`B_a`$ in each summand. The other direction requires care.

## Two quadratic masks

A pure pricing cut on the array of $`vv^\top`$ is the sign of a binary quadratic polynomial $`q(v)`$. Ignore a constant. Write $B$ here for its alternating polar matrix, so that
```math
            q(v+u)+q(v)=q(u)+v^\top B u .
```
The expectation of the change sign for uniform $v$ is zero off $`\ker B`$ and $`(-1)^{q(u)}`$ on that kernel. The restriction of $q$ there is linear.

For two such polynomials $`q_1,q_2`$ there are linear forms $`l_1,l_2`$ agreeing with them on their respective polar kernels and with $`l_1+l_2=q_1+q_2`$ on $`\ker(B_1+B_2)`$. Indeed impose the three families of linear equations on $`(l_1,l_2)`$. In any dependency sum the arguments separately in each family to $`x,y,z`$. The resulting row is $`(x+z,y+z)=(0,0)`$, so the three arguments coincide in the common intersection. The right sides sum to zero by linearity on each kernel. See [threeFamilies](../lean/SameChoiceOnTwoPolarKernels.lean). This proves consistency.

Draw one uniform $Y$ of the latent dimension. Use the **same** $Y$ in both diagonal masks
```math
                       L_i=l_i+B_iY .
```
For each of the two masks and their XOR, averaging its sign at a given change $u$ gives precisely the quadratic change mean. A diagonal respondent just contributes its fixed change sign on every term. Thus this one distribution preserves (2) against every diagonal respondent. We have proved the two-sided game reduction at independent low data.

For **normalized** columns, multiply the distribution of the replacing diagonal price tuple by its denominator in (1) and divide by the original denominator. This is essential even for a single price. For example let the three-bit starting vector be uniform and the change uniform nonzero, with report $`v_1`$ and price $`v_1v_2`$. The conditional score is zero. The four spectral masks are empty and the three nonzero masks on the first two positions. The four denominators are $`2,6/7,6/7,6/7`$. The correct normalized mixture has weights $`(7,3,3,3)/16`$. Equal weights on the four normalized columns give $`-1/21`$. This is the normalization check from the supervisor.

## Pricing the joint diagonal profiles

We give the calculation for fixed $s$ and diagonal prices after correction removal. It applies in particular to the two quadratic prices after the preceding replacement. Symmetrize by a single permutation per group on the pricing side, so each site carries a color in $`\mathbb F_2^s`$. The respondent permutes its positions independently. A profile now records the joint color counts in every group. For each binary $a$ the induced negative count is the sum of the counts of colors $c$ with $`a\cdot c=1`$. Use these counts separately in the single-price product calculation, and **sum the results before division**. The relative order of prices inside one tuple is fixed throughout.

For a diagonal mask $A$ put $`W(A)=\sum_i\min(x_i,1-x_i)`$ for group fractions $`x_i`$ of negative sites. Equations (3) and (4) of the [minority argument](changing-the-root-prices-before-asking-about-the-retained-record.md#which-reporting-masks-matter) apply to each of the $`2^s`$ terms. The respondent needs only $`W(A)\le w`$ for a fixed $w$ depending on $s$. In fact the calibrated law works on every eligible pair, and a sufficiently high minority makes the possible negative contribution too small for any price mixture.

To restrict the price profiles take a large fixed $`u\gt w`$ and let
```math
         H=\mathrm{span}\{a: W(B_a)\le u\}.
```
Select a basis of $H$ from the indicated small masks. In each group split the sites by their vector of readings under this basis. In each resulting nonempty class independently draw a **whole color** according to the empirical color frequencies of that class and fill the class with it. Let $`Y_a`$ denote the induced new masks. This is a simultaneous operation independent of $A$.

* For $`a\in H`$ the mask is unchanged. In each group the class at the coordinatewise majority of the basis readings covers all but at most the sum of their minority counts. The assertion is valid even for an empty majority class since the sum then covers the group. Thus the rounded tuple has at most $`suL`$ sites in total outside one common color per group, where $L$ is the group size.
* For $`a\notin H`$, the original mask has $`W(B_a)\gt u`$. For a given report profile, the distance in sites from $A$ to $`Y_a`$ has the same mean as the distance to $`B_a`$. This uses independent uniform placement of $A$ and preservation of the expected counts. The original distance still has variance $`O_w(L)`$ and deviates from its mean by at most $`2wL`$. These are the only spread assumptions in the [independent-mean argument](changing-the-root-prices-before-asking-about-the-retained-record.md#the-independent-mean). It gives the same one-sided inequality for the ideal means, with relative loss $`O_w(1/k)`$ and negligible additive error on the indicated scale.
* In the empirical comparison for a rounded mask, every singleton group still contributes the original price's mean sign in expectation, multiplied by the independent respondent's mean sign. Other groups contribute factors bounded by one and the rounding is independent across groups. For the estimate (3) of the same argument, at $`j=\lfloor W(B_a)\rfloor`$ we need only the counts of the basis readings **together with this one bit**. The total number of exceptions to their coordinate majorities is at most $`(su+j+1)L=O_s((j+1)L)`$ since $`W(B_a)\gt u`$. Counting the dominant colors and allocating the exceptions gives $`\exp(O_s(k\log(j+2)))`$ possibilities. Consequently the singleton decay and union proof applies with constants independent of $u$. The original unrounded interaction is treated by $`W(A+B_a)\ge W(B_a)-w`$.

It follows that [inequality (5)](changing-the-root-prices-before-asking-about-the-retained-record.md#which-pricing-masks-matter) holds for every outside summand, with any fixed coefficient on the additive $`\sigma`$ error by choosing $u$ large. The unchanged summands have zero error. Summing, the positive ideal terms of a rounded comparison that passes (2) for the respondent have total $`O_s(\sigma)`$, by the uniform negative bounds. Thus the relative errors are harmless.

There are at most $`2^{sM}\binom{2^s M+\lfloor suL\rfloor}{2^s M}=m^{O_{s,u}(1)}`$ rounded profiles for $M$ groups. Use all tuples meeting the common-color exception bound. This yields the [polynomial game and its two strategies](changing-the-root-prices-before-asking-about-the-retained-record.md#a-polynomial-signed-game) at fixed additive precision $`\varepsilon\sigma`$ for any fixed number of diagonal prices, and for two arbitrary prices. For implementation at empirical keys, individual denominators inside a profile need only be close to their symmetrized mean, by the simultaneous low-label estimate. The binary layout, coefficient, LP, sample and failure caps are as in that comparison, with a fixed number of colors.

### Consequences for the genuine claim

In the [sufficient crossing test](changing-the-root-prices-before-asking-about-the-retained-record.md#what-crossing-this-value-would-do), use the computed price mixture. Given a tuple, emit each $`P+B_a`$ with probability $`c_0/\sum_b b_{B_b}`$, filling the unused mass with a fair parity. Choose a fixed $`c_0\gt0`$ small enough for the $`2^s`$ terms, and retain the denominator test and downward rounding. All the added masks are diagonal. The real mean sees a nonnegative multiplier, and the fresh signed mean uses the same original tap reservation and the same pricing tuple. The proof and inverse-polynomial slack are unchanged. Thus every sufficiently large promised input beating the computed exterior average by $`3\varepsilon\sigma`$ in normalized score would still suffice, with all endpoints, failed calls and hidden guesses charged as there.

The [old record price](changing-the-root-prices-before-asking-about-the-retained-record.md#the-price-of-a-retained-record-on-this-game) holds also for **any fixed number** of prices, including arbitrary quadratic ones if using the exact game without a polynomial approximation claim. Indeed the light terms use (9) for each summand of (2), with the same denominator. For the tail expand the product with the all-positive event of every possible reply for a fixed reply alphabet. Each term is still one parity with a bounded union of all corrected supports. Every term involving a nonempty subset of replies is bounded below up to the same vanishing error, and the empty subset gives the weighted total hit mass by (1). For growing reply alphabet use just that mass. The attainment uses the exact common strategy for default and the same fresh random group alternatives, which succeed with the same probability on **each** eligible point. This proof does not rely on any joint spectral replacement.

## Three public tests whose price has no diagonal simulation

Label the $M$ recovered groups equally often by the 64 binary vectors of length six, which is possible for large sizes. Label all sites of a group identically. Take the six corresponding sums of the starting vector $v$, split as two triples $`x,y`$. Their change is $`U=(a,b)`$, read on six physical diagonal masks. The three pricing parities implement
```math
          F(x,y)=y+Q(x),\qquad
          Q(x)=(x_2x_3,x_3x_1,x_1x_2).
```
Each product is the sum of the indicated array entries, collecting repeated off-diagonal terms modulo two and using diagonal positions for squares. Constants cancel on taking differences. This choice requires no old assignment or starting vector. The loop and pair positions are obtained by the [public incidence test](one-public-parity-law-with-equal-gain-at-every-legal-address.md#which-grouping-is-visible), or one can use the corresponding positions at fixed layout. Polynomial construction uses at most all the upper-triangle entries for each of three masks.

In the independent-low calculation the projected starting bits are uniform. The three failures require
```math
                  b=Q(a)+P_a x,\qquad P_a x=Q(x+a)+Q(x)+Q(a).
```
Here $`P_a`$ is the alternating polar applied to the first argument $a$. For nonzero $a$ this matrix has rank two, kernel generated by $a$ and image perpendicular to $a$, by its three off-diagonal entries. Consequently the failure probability given $U$ is

* one at zero,
* one quarter on the set $`\mathcal A=\{(a,b): a\ne0,\ a\cdot b=a_1a_2a_3\}`$, of size 28,
* zero elsewhere.

The cubic condition is [checked here](../lean/SameChoiceOnTwoPolarKernels.lean). In particular the linear-offset construction for two masks cannot be used unchanged. A linear choice of $b$ in terms of $a$ would make the dot product quadratic in $a$, contradicting its nonzero cubic coefficient. This observation alone would not exclude more general mixtures.

Before the three tests, $`U`$ given $E$ is asymptotically uniform on a typical exterior. For the independent model each nonconstant character is balanced at one visit, so its conditional even moment on distinct sites tends to zero by the central estimate. On the actual print compute the 64 masses by Fourier inversion and apply the [simultaneous pure comparison](changing-the-root-prices-before-asking-about-the-retained-record.md#preserving-products). Exactly the same comparison applies to the masses after imposing the three tests. Use the products of the six visible characters with the eight linear combinations of the three price parities, all of them **pure** upper-triangle parities. Their independent means use the independent uniform starting vector, as above. Thus the denominator probability given eligibility tends to $`1/8`$. The conditional law of $U$ after these three tests tends to
```math
          \nu(0)=1/8,\qquad \nu(u)=1/32\quad(u\in\mathcal A),\qquad
          \nu(u)=0\quad\text{otherwise}.                              \qquad (3)
```
Only the six-bit projection has been specified. In particular $`\nu(\mathcal A)=7/8`$.

### Why many small diagonal tests cannot imitate it

Take any list of $s$ diagonal masks on the same print, in arbitrary positions and possibly chosen after seeing all the public coefficients. A position now has a label in $`\mathbb F_2^{6+s}`$ comprising the six visible bits and its membership bits in the masks. On distinct visits the sum is $`(U,Z)`$, and simultaneous failure of this new list is $`Z=0`$.

We first prove uniformly for $`3\le s=o(\sqrt k)`$ that, conditional on $E$ and $`Z=0`$, the law of $U$ is within $`o(1)`$ in total variation of a mixture of **uniform linear subspace laws**. The argument also works for any fixed number of observed label bits. In the next calculation, dimension affects the price of conditioning. For a character $c$, let $`\mu_c`$ be its mean sign at a uniform single site. Consider the surrogate Fourier transform
```math
                  \Phi(c)=\exp[-k(1-\mu_c^2)].                         \qquad (4)
```
On every good exterior the Fourier coefficient of the actual joint law given $E$ satisfies
```math
     \left|\mathbb E[\chi_c(U,Z)\mid E,D]-\Phi(c)\right|
       \le o(1)\Phi(c)+O(\exp(-t)+\sigma),\qquad
                t=\sqrt{(s+\log k)\sqrt k}.                         \qquad (5)
```
Here $`t=o(\sqrt k)`$ and $`t/(s+1)\to\infty`$. Indeed the character is a single diagonal parity, so the estimate for **all** masks reduces the problem to the normalized moment on a sample of $r$ distinct sites with error $`O(\sigma)`$, taking the eligibility denominator into account.

Put $`\mu=|\mu_c|,\ q=1-\mu^2`$. The moment at even order is unchanged by this orientation. For $`\mu\le1/2`$, the absolute moment at order $r$ is at most $`(3/5)^r`$ for large $k$ by the normalized recurrence, since the first coefficient is at most $`1/2+O(1/k)`$ and the second is $`O(1/k)`$. For $`\mu\gt1/2`$ let $`b_j`$ be the ratio of moments at orders $j$ and $`j-1`$. Then $`b_1=\mu`$ and
```math
     1-b_j/\mu
        =\frac{j-1}{d-j+1}\left(\frac1{\mu b_{j-1}}-1\right),
       \qquad 0\le1-b_j/\mu\le 16j q/d.
```
For the induction, if $`b_{j-1}=\mu(1-u)`$, the parenthesis is $`(q+\mu^2u)/(\mu^2(1-u))`$ and $`u\le16 r q/d=o(1)q`$. These bounds ensure positivity and prove the induction. The moment is at most $`\mu^r\le\exp(-kq)`$. When $`kq\le t`$, its log differs from $`k\log(1-q)`$ by $`O(qr^2/d)=O(q)`$, and
$`k\log(1-q)=-kq+O(t^2/k)`$. This proves (5), with an absolute error only on small coefficients.

Formula (4) is the law of the sum of a Poisson number of independent label pairs, with mean count $k$ and independent uniform positions in each pair. Equivalently for each possible pair sum $z$, use independent Poisson counts of mean $`k p_z`$ where $`p_z`$ is the one-pair probability. This equivalence follows directly by multiplying the generating functions. The parity of the count for $z$ equals one with probability $`(1-\exp(-2kp_z))/2`$. Thus one can independently activate $z$ with probability $`1-\exp(-2kp_z)`$ and add that vector with a fair bit if active. Conditional on the active list this gives the uniform distribution on its linear span. Conditioning further on $`Z=0`$ preserves the mixture description on the first six coordinates, by intersection with the zero slice and projection. It changes the mixing weights.

To justify conditioning in (5), the surrogate denominator is
```math
        P_0=2^{-s}\sum_b\Phi(0,b)\ge 2^{-s}.
```
For every observed character $a$, the partial sum $`2^{-s}\sum_b\Phi(a,b)`$ is nonnegative and at most $`P_0`$. It is the expectation of a sign times the indicator of $`Z=0`$ in the surrogate. Thus **all** the relative errors in that partial sum together cost $`o(P_0)`$. The absolute remainder is also $`o(P_0)`$ by the choice of $t$. Invert on the fixed 64 points after dividing by the denominator. This proves the uniform assertion, including when the diagonal masks and their number are chosen after the draw. In particular arbitrarily mixing their normalized conditional laws preserves the conclusion.

At fixed $s$ one can also allow each diagonal test to carry its own bounded correction. The change in the joint failure event requires a hit on one of $`O_{s,h}(1)`$ touched vertices. Each vertex has conditional hit probability $`O(1/k)`$ uniformly on typical draws. For example use the signed mean of the corresponding diagonal bit and (2) in the single-price analysis. The denominator stays bounded below for fixed $s$. This argument does not cover a growing number of corrections at the smallest denominators in (5).

### Exact distance on the projection

Every uniform linear subspace of the six bits has at most $`3/4`$ of its mass on $`\mathcal A`$. In dimensions at most two this follows from zero being excluded. In dimension three at least one nonzero element is outside. Otherwise projection onto $a$ is injective and the subspace is a graph contrary to the cubic identity. In dimension four average over three-dimensional subspaces. At least $`\lceil15/7\rceil=3`$ of the nonzero elements are excluded. In dimension five a hyperplane has at most 16 of the 28. Indeed at a test $`u\cdot a+v\cdot b=0`$ with $`v=0`$, three nonzero values of $a$ give four each. Otherwise the six nonzero $a$ different from $v$ contribute two each, and $`a=v`$ gives at most four. In dimension six the count is 28. Consequently every mixture in the last section has total variation distance at least $`7/8-3/4-o(1)=1/8-o(1)`$ from the actual price on these six bits.

To attain the distance, take the uniform mixture over the 70 three-dimensional linear subspaces having exactly six elements of $`\mathcal A`$. This finite construction was suggested and checked by the supervisor. The verification below independently lists the 1,395 three-dimensional subspaces as distinct kernels of triples. Each nonzero allowed point occurs 15 times and each excluded nonzero point occurs twice. Zero occurs 70 times. The resulting masses have distance exactly $`1/8`$ from (3). On the print, each kernel is imposed by three diagonal masks on the same six bits. Their unconditioned distribution given eligibility tends to uniform, so each component has failure probability tending to $`1/8`$ and gives the required uniform conditional law up to $`o(1)`$. This proves the claimed limiting distance. The argument also witnesses a discrepancy on at least one of the 64 visible diagonal test means by Walsh inversion. It gives no ordering of the two **optimal** game values.

### The conditioning scale in the Poisson argument

At $`s=\Theta(\sqrt k)`$, replacing the actual law by (4) before conditioning can change even **one** of the six visible agreement probabilities by a positive constant. Both sets of probabilities here use the same physical masks. The example concerns this particular surrogate. The next section extends the mixture assertion using a different sampling rule.

Let $C$ be the balanced diagonal mask for the first visible bit. Use $`n=\lfloor\sqrt k\rfloor`$ disjoint blocks of $`b=\lfloor d/(2k)\rfloor`$ diagonal sites each. Choose
```math
 \alpha=(1+\exp(-2))/2,\quad j=\lfloor -n\log_2\alpha\rfloor,\quad
 \theta=2^j\alpha^n\in(1/2,1],\quad p=1/(1+\exp(2)).
```
Write $`Y_1,\ldots,Y_j,H`$ for independent random unions of the blocks. Include each block independently with probability $`1/2`$. The prices are the $j$ masks $`Y_i`$ and $`C+H`$. These choices need only visible sites and fair coins. One may also round $j$ within one using a sufficiently accurate rational approximation, in which case $`\theta`$ stays between positive constants. Use the indicated floor for the proof.

A union of $t$ blocks has single-site sign mean $`\mu=1-2tb/d`$. Uniformly through $`t\le n`$, its signed agreement mean conditional on eligibility on a good print, and the counterpart in (4), are respectively
```math
 \exp(-2t-t^2/k+o(1)),\qquad
 \exp(-2t+t^2/k+o(1)).                                               \qquad (6)
```
Indeed $`\mu=1-t/k+O(t/k^2)`$. The logarithm of the distinct-site moment differs from $`2k\log\mu`$ by $`O(1-\mu^2)=o(1)`$ by the ratio bound. The simultaneous additive error $`O(\sigma)`$ is negligible even at the smallest displayed mean. For any of these unions toggled by $C$, the absolute site mean is $`O(1/\sqrt k)`$, so both signed means are exponentially small in $k$ by the small-mean estimate.

For $`c\in\{0,1\}`$ sum (6) over masks $`\eta\cdot Y+cH`$ with $`\eta\in\mathbb F_2^j`$, omitting the zero **index** $`(\eta,c)=(0,0)`$. With probability tending to one these sums are
```math
          \theta\exp(-p^2)+o(1),\qquad \theta\exp(p^2)+o(1)           \qquad (7)
```
for both values of $c$. To see this, drop the uniform $`o(1)`$ inside the exponents, which perturbs positive sums by a vanishing relative amount. Each remaining index gives a fair string of length $n$ and distinct indices give independent pairs. Weighting by $`\exp(-2t)`$ multiplies the normalization by $`\alpha^n`$ and changes the weight distribution from $`\mathrm{Bin}(n,1/2)`$ to $`\mathrm{Bin}(n,p)`$. Under this tilt $`t^2/k\to p^2`$ in probability and is bounded by one. This gives the means in (7), with variance at most
```math
 \exp(2)\,2^j\big((1+\exp(-4))/2\big)^n=o(1)
```
for each sum, using pairwise independence. The good-print condition is uniform over the masks.

Finally price the report $C$ by (1). For the signed **agreement** take the ratio without its leading minus. All uncancelled occurrences of $C$ together cost $`2^{j+1}\exp(-\Omega(k))=o(1)`$. In the denominator the remaining terms are the omitted identity of weight one and the sum for $`c=0`$. In the numerator the remaining sum has $`c=1`$. Thus for $`f(x)=x/(1+x)`$ the actual and surrogate conditional agreement **probabilities** are
```math
 \frac{1+f(\theta\exp(-p^2))}{2}+o(1),\qquad
 \frac{1+f(\theta\exp(p^2))}{2}+o(1).
```
Their difference is bounded away from zero. The actual simultaneous failure probability given eligibility is of order $`2^{-j-1}`$. The example therefore uses genuine pairs at a frequency still above inverse polynomial in $m$. The failure here is in pricing this particular report. It supplies neither a general gain on a genuine pair nor a lower bound on all methods of computing the price.

### An adaptive mixture reaches every sublinear count

We can repair the comparison above. The distance $`1/8+o(1)`$ holds uniformly for **all** $`3\le s=o(k)`$ diagonal prices per component. The observed bits remain fixed in number. We first treat uncorrected prices, then give a sufficient incidence condition for corrections. The repair uses information in the list of labels seen before conditioning on failure. In particular the mixing rule differs from (4).

Take $`T=\sqrt{k(s+\log k)}`$, so $`s+\log k=o(T)`$ and $`T=o(k)`$. For a joint character $c$, write $`q=1-\mu_c^2`$. As in (5) the true coefficient given eligibility is
```math
   (1-q)^k (1+o(1))+O(\exp(-\Omega(T))+\sigma).                         \qquad (8)
```
Indeed for $`q\le T/k`$ the log cost of distinctness is only $`O(q)=o(1)`$, and for larger $q$ use the same absolute bounds. We will match (8) on **all** characters by a single nonnegative combination of uniform linear subspace laws.

Use the pair-sum probabilities $`p_z`$ of (4). For a list of independent draws with Poisson mean $`2a`$, the chance of being annihilated by $c$ is $`\exp(-a q)`$. Indeed the incompatible labels have total mass $`q/2`$. Conditional on annihilation there are still independent Poisson counts of means $`2a p_z`$ on every compatible label. Draw two independent pilot lists each of mean $`k/2`$. Write $W$ for the span of the first list, $v$ for the **unconditional** mass of labels outside $W$, and $J$ for the number of entries of the second list outside $W$. Set
```math
 x=\mathrm{clip}_{[0,T/k]}(2v-4J/k),\qquad
 g(u)=k\log(1-u)+ku/2,\qquad a=-g'(x)=k/(1-x)-k/2.
```
Draw a third independent list given the pilots with mean $`2a`$. Return the uniform law on the joint span of the three lists with weight $`\exp(g(x)+ax)`$. Average without normalizing yet. Every step including the weight uses only the lists and their known law. No step takes a character as input.

For the analysis fix $c$. The coefficient of the returned span law is one precisely when all lists are annihilated, zero otherwise. Thus the averaged weighted coefficient equals
```math
 e^{-kq/2}\,\mathbb E\left[\exp\big(g(x)+g'(x)(q-x)\big)
                 \mid c\text{ annihilates both pilots}\right].          \qquad (9)
```
Here $e$ in the exponential denotes the natural base. Since the intercept $`g(x)+ax=O(T^2/k)=o(T)`$ and the slope is negative, (9) is exponentially small in $T$ for $`q\gt T/k`$. Otherwise dividing by $`(1-q)^k`$ gives the conditional mean of the exponential of a nonnegative tangent error bounded by $`2k(x-q)^2`$, by the second derivative of $g$.

Work throughout under this pilot conditioning. The mass of compatible labels outside $W$ is $`u=v-q/2`$. We have
```math
             \Pr(u\gt T/k)\le\exp(-\Omega(T)).
```
In fact expose the first list as a Poisson process up to time $`k/2`$, with rates $`p_z`$ on compatible labels. While the remaining compatible mass is above $`T/k`$, rank increases at rate at least $`T/k`$. The time to reach remaining mass at most $`T/k`$ is dominated by the sum of $`s+6`$ independent exponentials of rate $`T/k`$, since each rank increase removes its new label from the outside and rank is at most $`s+6`$. The probability of exceeding time $`k/2`$ is at most $`2^{s+6}\exp(-T/4)`$ by the exponential moment at half this rate. The exceptional contribution to the relative error is negligible even at the cap $`\exp(2T^2/k)`$.

On the remaining first lists, $J$ is Poisson of mean $`ku/2\le T/2`$. Before clipping, the estimate of $q$ has conditional mean $q$. For $`0\le y\le T`$ the ordinary Poisson tail gives
```math
       \Pr(k|x-q|\gt y\mid W)\le 2\exp(-c_1 y^2/T)
```
with an absolute positive $`c_1`$. For example, apply the centered exponential moment at $`\pm y/(8T)`$ with count deviation $`y/4`$. Beyond $T$ the probability vanishes by clipping. Integrating the tail, the expected exponential error above one is at most
```math
       \int_0^T (8y/k)\exp(2y^2/k-c_1y^2/T)\,dy=O(T/k)=o(1).
```
This proves the required relative estimate in (9).

At the zero character the total weight is $`1+o(1)`$. Normalize it. The resulting mixture and the actual law differ coefficientwise by a uniform vanishing relative error plus $`O(\exp(-\Omega(T))+\sigma)`$. All mixture coefficients are nonnegative and its probability of the zero price slice is at least $`2^{-s}`$. The partial-sum argument after (5) therefore applies unchanged, since the additive error is $`o(2^{-s})`$. Intersect the sampled spans with that slice and project. The upper and lower distance arguments now give the asserted extension on the same physical observations. The construction proves an approximation of distributions, without an efficient sampler for the conditional mixture or a guarantee of genuine separation.

### Allowing corrections on growing lists

Each price may in addition use a correction on at most a fixed $h$ positions provided each array **vertex** occurs among those correction positions of at most $b$ different prices, with $`s2^b=o(k)`$. Count both ends of any off-diagonal array cell. Other physical positions agree between words and do not cause a change without a hit on a listed vertex. This includes arbitrary incidence at fixed price count and bounded incidence throughout the sublinear range.

Here is the conditioning cost. Let $A$ be the set of at most $`2hs`$ touched vertices. For a nonempty subset $`J\subseteq A`$ of size $`\ell`$, drop every price touching $J$, at most $`b\ell`$ prices. On the event that exactly the vertices $J$ inside $A$ are hit, simultaneous failure of corrected prices implies failure of every remaining diagonal price. The same inclusion holds for the original failure event. We bound the probability of hitting at least $J$ together with these remaining failures, conditional on eligibility.

In the character expansion on the remaining price indices, every diagonal sign multiplied by the indicator of hitting $J$ has the distinct-site comparison with absolute error $`O(\sigma)`$. Indeed expand each hit indicator as half of one minus its diagonal sign. The sum of absolute coefficients is one. In the independent distinct-site comparison the probability of hitting $J$ is
$`(r)_\ell/(d)_\ell\le (C/k)^\ell`$
for a constant $C$. Conditional on those hits, the magnitude of a character with unsigned single-site mean $`\mu`$ is bounded by
```math
                   C_1^\ell\mu^r+\exp(-\Omega(k)).
```
To see this, expose the forced sites. The mean on the remaining population differs in absolute value by at most $`2\ell/(d-\ell)`$. If $`\mu\le 1/2`$, the recurrence with this vanishing perturbation gives exponential decay at order $`r-\ell`$. If larger, the ratio argument after (5) applies with lower cutoff $`1/3`$ and enlarged absolute constant in the induction. This bounds the absolute moment by
$`(\mu+2\ell/(d-\ell))^{r-\ell}\le 2^\ell\exp(O(r\ell/d))\mu^r`$.
It applies also at odd order after orienting the site signs.

Let $P$ be the original diagonal failure probability given eligibility. By (8) the average of $`\mu^r`$ over all price indices is $`(1+o(1))P`$, and $`P\ge(1-o(1))2^{-s}`$ using the identity index. Restricting to indices of the retained prices raises that average by at most a factor $`2^{b\ell}`$ by nonnegativity. Consequently the symmetric difference between the two failure events has conditional mass divided by $P$ at most
```math
  (1+o(1))\big((1+CC_1 2^b/k)^{2hs}-1\big)
           +O\big(2^{2hs+s}(\sigma+\exp(-\Omega(k)))\big)=o(1).
```
Here the union is over possible nonempty $J$, and the two events agree when $J$ is empty. Thus the normalized corrected law has the same approximation. A common high-incidence correction site could remove many equations on a single hit. This estimate does not grant that case at growing count.

## Checks

On `11dbde657` the [script](../experiments/sharing_a_single_spectral_choice_between_two_failed_tests.py) reproduced all 4,096 ordered pairs of quadratic forms on three bits without constants. All three marginals match in the common construction. Independent sampling of the two spectra gave the wrong third distribution in 3,136 cases. For the obstruction the script checked every one of 262,144 binary matrices of size three by six. It also verified the separate 70-plane mixture and the conditional distribution (3) on the uniform six-bit control.

On the original reduced signed circuit with the old parity clauses, 1,236,892 positions and 5,118,749 clauses, scan the actual array incidences. Recover a consistent loop orientation by trying the 256 choices on the two erased representatives across all keys. This finite orientation check uses the representatives only to verify the products. Evaluate all 720 permutations of six fixed loops over 32 keys. There were 23,040 comparisons of the three printed parity responses with the derived changes. The largest joint failure count was ten keys, at the three pairs of positions
```math
      (371149,348630),\quad(753191,675867),\quad(506020,811225).
```
The original actual key 9 gave response vector 4, so that particular price does **not** select it. The three tests can also fail to select any key at all in this toy. The long-law denominator estimate is a separate result.

```sh
python3.13 -B experiments/sharing_a_single_spectral_choice_between_two_failed_tests.py
```

The [kernel dependency, cubic identity and failed quadratic interpolation](../lean/SameChoiceOnTwoPolarKernels.lean) were checked on a clean archive in Lean 4.19 at trust zero. Only propositional extensionality appears among the printed axiom dependencies. The generator estimates, conditional total variation and optimization arguments are handwritten. The obstruction is confined to the six-bit projected price comparison. There is no arbitrary polynomial reader bound and no resolution of the genuine gap.
