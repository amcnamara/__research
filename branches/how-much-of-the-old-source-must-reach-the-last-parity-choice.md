# How much of the old source must reach the last parity choice

**BIAS, r1875.** Use the [signed two-word inputs](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$. Write $`m=2^k`$, $`b=2k`$, $`N=2^b=m^2`$. Consider a reader whose dependence on the old instance is through $q$ bits sent before the late polynomials are drawn. For $`0\le q\le b`$ the order of the best absolute separation excess, allowing unbounded processing of the old input, is
```math
                 \min\{1,\sqrt{k\,2^q/N}\}.                    \qquad (1)
```

* The upper bound on the excess holds on **genuine** inputs, even with a fixed number $h$ of correction sites and feedback of up to a fixed multiple of $k$ bits. It bounds the guarantee on all members and the mean on a specified hard distribution. It even gives a bound in terms of the entropy of the transcript.
* A matching response uses ordinary parities and works with high probability over generation, with an explicit public check giving a pointwise guarantee. It needs $q$ particular bits about the old satisfying assignment. We give the calculation of the questions, and the cost and location of the unproved step for arbitrary old inputs. With the bits available the matched gain for $`q\ge1`$ has the same order as (1).
* On the [two lists of pins](one-more-degree-on-two-signed-lists-can-select-the-genuine-pair.md) the bits are available in polynomial time. The same calculation applies to a different finite old example after shuffling and complementing. The input there has no unit clauses in its old instance. The first reconstruction below uses no tests on its hidden signs.

Thus an excess of order $`k/m`$ costs $`\log_2 k+O(1)`$ bits in this comparison. A fixed number, allowed to depend on the desired constant, can pay for an arbitrarily large constant at $`\sqrt{k}/m`$. The [sufficient larger constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md) remains open on arbitrary genuine inputs. In particular, the upper bound on the excess does not apply to unrestricted joint computation on all the old signs and all the late coefficients.

## What is held back

Fix the raw measurement rows, the early data outside the old clauses, the grammar, layout and all public signs except the varying old signs. Draw the late data independently by the [prescribed law](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). A convenient old distribution starts with **any** one fixed proper unique source on $`m_0=\lfloor m/k^3\rfloor`$ names. Independently complement each old name with probability one half in its old clauses alone. Keep the raw measuring coefficients fixed in this comparison. The old solution $x$ is uniform. New old clauses are genuine and every measurement is made on the new solution. The original source can even be disclosed. The varying old signs remain on the first side. The second side gets all other data, including the late data. One may give it the actual generating labels. The final cut, including every correction position, is reported on that side.

Let the old aggregate affine map to $`(z,y)`$ have full row rank on the old variables. There are $`b+l=26k`$ measured bits, with the remaining suffix positions zero. Independent uniform measurement rows fail this rank test with probability at most $`2^{26k-m_0}`$, by the union bound on nonzero combinations. Thus $`(z,y)`$ is uniform on all $`N2^l`$ points. More generally this uniformity alone suffices. No uniformity is required **within** a point. The old side can be given all the early data, even $x$ itself for the impossibility result. It may compute anything.

Here is the precise restriction used. Fix the coins. A library of at most $`\exp(Dk)`$ subsets of the possible old inputs is specified independently of the late data. The constant $D$ is arbitrary and fixed. After seeing the late data the reader can choose any partition from this library, using at most $`2^q`$ parts. On each part it can choose an arbitrary different cut. The cost in (1) allows constants depending on $D$ and $h$.

This includes adaptive classical communication with $q$ bits coming from the old side and $`O(k)`$ bits going back. Count every data-dependent choice of whether to speak, when to stop, or which transcript is used. Use a public binary protocol tree of the indicated depths. A complete path fixes the incoming questions and so defines a set on the old side independently of the late data. For fixed late data the only branching is by the old answers. This is the usual rectangle observation, compare [Jain and Zhang, version 1, Section 1.2](https://arxiv.org/pdf/0802.4101v1#page=4). Here the payoff is a signed test selected by the receiver and evaluated on a pair with hidden positions. We need a bound for each potential old set, uniformly over cuts including late gates. A claim about computing a function with constant error would not supply it.

## The weight of a single part

Use the old distribution before any conditioning on promised late data. Let $A$ be a library set, $`p_z=\Pr(A\mid z)`$ and $`p=\mathbb E_z p_z`$. Let $E$ be distinctness of the ordered hits. For a cut $C$ let $S$ be the sign of its difference on the two actual generated words multiplied by $`{\bf1}_E`$. Evaluate the two array readings even on failed draws, giving zero on repeats. The bound we need, simultaneously on every $A$ and $C$ except with probability $`O_{D,h}(m^{-4})`$ in the late draw, is
```math
             \mathbb E_{\rm old} {\bf1}_A S
                \ge -O_{D,h}\left(\sqrt{kp/N}+k/N\right).           \qquad (2)
```
There is also the trivial lower bound $`-p`$. Dividing by $p$ at the start would lose the small-part estimate.

Use the [low-label contraction](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels). For every correction support freeze the indicated intermediate computations, including a set $U$ of at most $`4h`$ visible vertices and their initial polynomials. The high matrix is still independent. For each fixed $`(z,y)`$ average also over all compatible old inputs with the factor $`{\bf1}_A`$. Those inputs use the **same** late evaluations. All earlier readings are fixed at each such input. Thus the conditional mean for a correction still has only the ordered visible hit information, and at no visible changes the correction sign is one. At fixed $z$ the sum over suffixes still concentrates to within $`\tau=k^6 2^{-l/2}`$ by the old even moment at order $`2k^4`$. Each summand is bounded by one. The extra library union costs only $`\exp(Dk)`$. Likewise the visible initial frequencies weighted by $`\Pr(A\mid z,y)`$ are within $`\tau`$ of $`2^{-|U|}p_z`$, using the initial polynomials before the support freeze. The failure probability remains $`\exp(-\Omega(k^4\log k))`$.

Consequently in [coefficient (5)](the-price-of-improving-a-prescribed-public-advantage.md#then-average-the-high-labels-without-paying-for-every-parity), the average now includes the conditional old draw and its weight. In the [ordinary group factorization](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#factorization-and-finite-differences) this changes the bound on the remaining factor to $`|G_z(I)|\le p_z`$. Nothing in that factor sees the ordinary minority sizes. Here $I$ is a list of $`r=2k`$ high labels, on $M$ groups of $L$ low positions each. We must control the centered average over $z$ of
```math
          G_z(I)\prod_i K_{j_i}^{L,L}(w_i),\qquad I=H(z),           \qquad (3)
```
where $i$ ranges over ordinary groups, $`j_i`$ is the occupation and $`w_i\le L/2`$ is the minority size for the outside mask. The comparison mean uses independent uniform high labels at each point. The high lists in the actual matrix are independent through even order $`T=\Theta(k)`$. The estimates with a fixed power of $m$ on the linear term in Bernstein's inequality would not give (2) for all $p$.

## A bounded test for a sparse part

We keep the high-order differences together, using a short random height for each group. For an alphabet of size $`D'`$ with $x$ negatives let $`K_j^{D',L}(x)`$ be the sum of products of the signs over all ordered distinct $j$-tuples, divided by $`L^j`$. Its absolute value is at most one for $`D'\le L`$.

Use the [minority grid](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#a-net-which-keeps-the-minority-counts). Set $`B=\sum_i w_i/L`$. For $`B\lt1`$ use the exact counts, costing at most $`\binom{M+L}{M}`$ choices. Otherwise take $`B_0\le B\lt2B_0`$ dyadic. For a small fixed positive $`\theta\lt1/4`$ round each $`w_i`$ down to a multiple $`x_i`$ of
```math
                 a=\max(1,\lfloor\theta B_0 L/M\rfloor).
```
There are $`\exp(O_\theta(k))`$ rounded vectors by $`\sum_i x_i/a\le4M/\theta`$. When $`a=1`$ use exact counts. In the other cases $`t_i=w_i-x_i\lt a`$, $`2a+x_i\le L`$ and $`\sum_i x_i/L\ge(1-\theta)B_0`$.

Independently in each ordinary group choose an integer height $`h_i`$ by its tails. Write $`(n)_p`$ for the falling factorial. Use
```math
     \Pr(h_i\ge p)=\frac{(t_i)_p}{(2a)_p}
        \quad(0\le p\le t_i),\qquad \Pr(h_i>t_i)=0 .
```
Every next tail is at most half the previous one. For an occupation $j$ use the test
```math
      D_i(j)=\sum_{p=0}^{\min(j,h_i)}
         \binom jp(-2)^p(2a)_p L^{-p} K_{j-p}^{L-p,L}(x_i).
```
Terms of order above $`2a`$ are defined to be zero. This lets the test list include all height choices without knowing the remainders. The mean is exactly $`K_j^{L,L}(w_i)`$. Indeed the survival probability replaces $`(2a)_p`$ by $`(t_i)_p`$, the forward difference formula obtained by choosing which $p$ visits take the extra minus two on newly negative sites. The [Lean interpolation check](../lean/RandomHeightsForTheGenuineParity.lean) verifies this replacement for arbitrary remaining factors, as well as normalization, nonnegativity and the tail ratio.

Define, for an ordered high list $I$,
```math
        Z(I)=\prod_{i:j_i=1}(1-x_i/L).
```
Only ordinary groups occur in this product. For $`j\ne1`$ use $`|D_i(j)|\le(1+4a/L)^j`$. At $`j=1`$ the triangle bound improves to
```math
                1-2x_i/L+4a/L\le (1+4a/L)(1-x_i/L).
```
The full test $`G_z(I)\prod_i D_i(j_i)`$ has absolute value at most $`p_z e^{\delta B_0} Z(I)`$ with $`\delta=4\theta`$ since $`r\le M`$. The **original** expression (3) is bounded in absolute value by $`p_z Z(I)`$ without any exponential cost.

For a fresh list $`\mathbb E Z\le C_1 e^{-\kappa B_0}`$ for fixed positive constants independent of small $`\theta`$. To see this use independent Poisson counts of mean $`\lambda=r/M`$ conditioned on their sum being $r$. Test the half of all groups carrying at least half the weight $`\sum_i x_i/L`$, giving untouched groups weight zero. Omit the factors on the other half. The conditioning costs at most a constant since the largest atom of a Poisson count of mean $`r/2`$ divided by the mass at $r$ of a Poisson count of mean $r$ is bounded by Stirling's formula. On the tested half take the product of $`1-\lambda e^{-\lambda}x_i/L`$. The range $`1/512\le\lambda\le 2/512`$ suffices. Choose $`\theta`$ small enough that $`2\delta\le\kappa`$. Then the second moment of every full test at $z$ is at most $`C_1 p_z^2`$ since $`Z^2\le Z`$.

Only test height vectors summing to at most $`16M`$, at cost at most $`\binom{17M}{M}`$. The missing mass is at most $`2^M(3/4)^{16M}`$ by the moment of $`(4/3)^{\sum_i h_i}`$. This times twice the envelope is below $`m^{-10}`$, even for the largest allowed $`B_0`$. Independence of heights shows that bounding the centered averages for these tests suffices by taking a mixture. No factor depending on the number of terms in an individual expansion is charged.

Apply the [even Bernstein bound (8)](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#summing-the-errors-at-the-correct-scale). The relevant comparison to [Skorski, Theorem 1 and equation (29)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol245-approx-random2022/LIPIcs.APPROX-RANDOM.2022.15/LIPIcs.APPROX-RANDOM.2022.15.pdf#page=11) is the independent-copy moment at a fixed test. It does not grant uniformity over the original profiles. Here the total variance is at most $`C_1 Np`$ and the centered envelope is at most $`2e^{\delta B_0}`$. All height, grid, support, correction, orientation and library choices together cost $`\exp(O_{D,h,\theta}(k))`$. The visible groups have their counts kept exactly and there are only constantly many of them. A sufficiently large constant multiple of the moment bound at order $T$ in Markov's inequality gives simultaneous failure at most $`m^{-5}`$ after this union, using the separate freeze for each support. Thus the discrepancy in (3) is at most a constant times
```math
             \sqrt{kp/N}+ (k/N)e^{\delta B_0}+ m^{-10}.
```
For exact grids take the exponential factor equal to one. For the other grids also include the test $`p_z Z(I)`$. It gives the alternative bound, by the absolute values of the original expression at the sampled and mean lists,
```math
             O\left(\sqrt{kp/N}+k/N+p e^{-\kappa B_0}\right).
```
Take the smaller. The product of the two exceptional terms is at most $`kp/N`$. This proves discrepancy $`O(\sqrt{kp/N}+k/N)`$, including tiny masses. The [finite combination inequality](../lean/RandomHeightsForTheGenuineParity.lean) checks this last use of the two bounds.

### Returning to genuine cuts

For each pair of visible strings the coefficient errors cost at most this discrepancy by the norm-one Fourier rows of the signs on the outside coordinates. This is [the same contraction](the-price-of-improving-a-prescribed-public-advantage.md#then-average-the-high-labels-without-paying-for-every-parity) for the entire physical array. There are at most $`2^{8h}`$ row pairs. In the [ideal energy estimate](the-price-of-improving-a-prescribed-public-advantage.md#the-resulting-sign) every ordered visible pattern with no change has correction sign one. In all other terms use the absolute coefficient and the half sum of the two squares. This gives the same pointwise lower bound depending only on the initial visible string and multiplied by the old weight at that point. The weighted visible frequency estimate above replaces the empirical distribution by $p$ times uniform with error $`O_h(\tau)`$. The negative ideal contribution is at most $`p\,2^{-\Omega_h(k\log k)}`$ in magnitude. This proves (2).

Apply (2) on each chosen part. Write $`a=k/N`$. Uniformly in the selected partition the mean negative sign contribution is at most
```math
       O_{D,h}\left(\sum_A \min\{p_A,\sqrt{a p_A}\}\right)
           \le O_{D,h}\left(\min\{1,\sqrt{a\,2^q}\}\right).
```
For $`p_A\ge a`$ the linear error is absorbed, and otherwise use the trivial bound. This works for randomized readers by first fixing each tape. The average cost of all bad events including loss of the original promises on $E$ is $`O_{D,h}(m^{-4})`$. The distinctness probability $`p_*`$ is bounded below by a positive constant. Dividing by twice the mass of distinct promised draws gives the upper bound on the excess in (1). An everywhere guarantee is bounded by the same mean. There was no conditioning on public checks before measuring the transcript.

If the selected partition has entropy $H$ in bits under the old law, the sum on the left is at most
```math
                       \sqrt a+\frac H{\log_2(1/a)} .
```
For mass $p$ multiply the secant bound on $`\sqrt a\,2^{u/2}`$ over $`0\le u\le\log_2(1/a)`$ by $p$ with $`u=\log_2(1/p)`$. Beyond the interval use one. For random coins or partitions take the mean entropy with coins and late data fixed first. Thus the existence of a long successful branch alone is insufficient. Conversely, a rare public coin sending all $b$ root bits with probability $`\rho`$ permits separation excess $`\rho/2`$ when the root is known to the first side, by reading a nonzero coordinate of the corresponding diagonal quotient with a dual linear functional. Use a fair parity otherwise. The mean conditional entropy is $`\rho b`$ under the uniform law. This accounts for the entropy order needed to exceed a sufficiently large constant at the original scale.

## Finding the questions without a layout

Here and in the remainder use the ordinary gate implementation with its signed ternaries, full affine chains with separate prefixes and the marker plus their terminal bits added by binary XOR. Use fresh names for intermediate sums and gates and the prescribed aliases. The old clauses themselves can be arbitrary proper clauses on the old names. In this step we use iid uniform coefficients in the old affine chains. The result holds simultaneously for all choices of the late data whenever the stated early tests succeed.

The reader can recover the old names as follows. Combine the forbidden patterns on each unsigned triple into a table. Take exact three-bit XOR equations and exact two-bit equalities up to sign, ignoring a filler in a table independent of it. Call a name frequent if it occurs in at least three distinct three-bit XOR scopes. On the other names put edges for equalities and for XORs with just one frequent position, labeling each such XOR edge by that frequent position. Keep all labels, even on parallel edges. For total arity $n$ retain components with at least $`\lceil\sqrt n\rceil`$ distinct labels. Use as old names the labels occurring in at least three retained components.

Here is the argument for large $k$.

* There are $`26k(s+2)`$ fresh chains on old names, where $`s=\log_2 d`$. Except with probability $`\exp(-\Omega(k\log k))`$, each old name is used in XORs of at least six chains and each chain uses at least $`m_0/3`$ old names in XORs. For the first assertion sum the first six binomial atoms and take a union over $`m_0`$ names. For the second use the ordinary binomial lower tail and take a union over chains. The bounds do not use the polarities of the old clauses.
* Thus all old names are frequent. Each affine prefix, including the initial and terminal names, is used in at most two XORs. Its copy gates introduce only binary equalities. Each old chain gives a connected path with at least $`m_0/3`$ distinct labels. This exceeds the cutoff since $`n=m\,\mathrm{poly}(k)`$.
* At the sum of the raw terminal readings and marker, the internal addition gates have at most two XOR uses including their definitions. The marker has at most one. No edge passes through a ternary with three infrequent names. Thus at most two such chain paths can meet, at the final XOR with frequent output. This output can appear as a label on just that one joined component. If the final output is infrequent the last XOR contributes no edge. The marker has no affine link out to the guard. Copies do not give a further exit. In particular a non-old label cannot occur on three of the chain components. Each old label occurs on at least three.
* The remaining components cannot contain enough distinct labels. The private core uses guarded ANDs and implications, with no three-bit XOR tables. Every clause of the old instance itself is confined to frequent positions. The long second stage of raw affine rows has nonzero coefficients only on the polynomially many power and suffix coordinates. All other stages generating XOR labels use only polynomially many names in $k$, including the late gates after those rows. A zero coefficient produces a copy. The full placement of the aliases and pads therefore does not contribute a long list of new labels. This argument uses the stated grammar without extra appended paths.

The selected names identify exactly the old clauses by containment of their three names. Every additional row has a fresh non-old name. The library comparison may equivalently give the second side the names and withhold the old clauses. In a single physical computation the above test gets them directly.

Erase those clauses and use the [linear displacement projection](one-more-degree-on-two-signed-lists-can-select-the-genuine-pair.md#computing-a-small-table-of-physical-differences) on **all** the recovered old coordinates in physical order. The bound on the rank is still $`26k`$. Changes in the kernel of the measured rows move only old positions, their active affine prefixes, partial sums and copies. All nonlinear positions can stay fixed. With the old coordinates pinned arbitrarily, trying the forced guard and a split cell, propagating and verifying now computes the two representatives. Their difference is nonzero for every old setting by the high promise. Make a table on the keys of this projection. It is polynomial in the actual input length. To compute the [within-root quotient](one-public-parity-law-with-equal-gain-at-every-legal-address.md#which-grouping-is-visible) use a canonical instance obtained by replacing the erased old constraints with proper pins, which gives a unique old solution. The old positions are unchanged. All formal roots and suffixes remain attainable with guard one.

In this quotient, two entries agree precisely for the same root. Within a root this follows by the definition of the span and across roots by the distinct parity sums in the high groups. Consequently the preimage of the entry of zero under the key map, meaning **all** old assignments giving the same quotient image as the all-zero physical old assignment, is the kernel of the linear part of the root map. Compute it by lifting keys and adjoining the null space of the projection. Take the reduced row echelon basis of its annihilator. The result is the row space of the actual root map on the old coordinates. The origin and the field coordinates are unnecessary.

The first $q$ rows, evaluated on the genuine old assignment, therefore indicate one bin among $`2^q`$ equal bins of roots. Full rank gives $`N/2^q`$ roots per bin. Assign each root in the table to the bin of any representative. Crucially this partition is fixed **before** seeing the late coefficients. In the underlying computation it is determined by the old measurement rows, order of the old names and their signs alone. Recovering that same partition from the completed print uses only the equality relation on the quotient. In the communication comparison one can give the first side the original early layout and rows, so it knows the questions without feedback. In the single-reader setting the reconstruction above removes that input.

The numerical caps require no supplied size parameters. For instance $`m_0`$ determines $k$ at large sizes since $`\lfloor 2^k/k^3\rfloor`$ then increases strictly. Check $`m\le n`$, rank at most $`26k`$, full dimension $b$ on the roots and all list sizes and original quotient tests before using them. If any step fails use uniform parity. Use the caps from the original readers for the projection and the mask table. All the precomputation and sampling have polynomial worst-case bounds even when the claims about the designated layout fail. These are costs apart from obtaining the $q$ bits.

## Giving a gain only on the indicated bin

Write $`n_1=N/2^q`$. Use the largest power of two $j$ with
```math
                 j\le\min(k/512,n_1),\qquad j n_1\text{ a square}.
```
It exists at large $k$ and has order $`\min(k,n_1)`$. Write $`R=\sqrt{j n_1}`$. The [public weight check](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights) uses a high even moment on balanced masks and corrects every coefficient. We make the following changes.

1. In $`S_1=\sum_i\chi_i`$ include only the indicated bin, where $`\chi_i(a)=(-1)^{a\cdot J_i}`$ is the character of the projected change at a group mask $a$. Use $`W=(R-S_1)^{2j}`$. Let $`\lambda=\mathbb E W`$ on independent fair signs. The normalized ideal coefficient $`t_i=\mathbb E(\chi_i W)/\lambda`$ on independent signs is common in the bin and zero outside.
2. Still correct **every** one of the $N$ coefficients. With bars for averages on balanced masks, set $`e_i=\overline{\chi_i W}/\lambda-t_i`$. Require $`\overline W/\lambda\le2`$ and $`\sum_i e_i^2\le1`$. Add the density $`(1-\sum_i e_i\chi_i/2)^2`$ on all masks to the density $`W/\lambda`$ on balanced masks, each relative to its stated uniform law. Nonzero, distinct, triangle-free characters give exactly $`-e_i`$ as the added coefficient. The combined mass is at most $`13/4`$. This step kills every outside gain, even when the raw balance creates a spurious outside correlation.

### Small bins

For independent signs and every integer $`0\le p\lt n_1`$,
```math
  \mathbb E S_1^{2p+2}
            \ge (2p+1)(n_1-p)\,\mathbb E S_1^{2p}.
```
In a contributing word of length $`2p`$ there are at most $p$ different indices. Choose a fresh index as the last of the longer word and place its only other occurrence in one of the first $`2p+1`$ positions. Removing the last pair recovers all the choices. This avoids the error from a separate birthday estimate for each moment.

Set $`t_p'=\binom{2j}{2p}R^{2j-2p}\mathbb E S_1^{2p}`$. For $`0\le p\lt j/16`$,
```math
 \frac{t_{p+1}'}{t_p'}
   \ge\frac{(2j-2p)(2j-2p-1)}{(2p+2)j}(1-p/n_1).
```
For $`j\ge2`$ this is at least two. At $`p=0`$ the ratio is $`2j-1`$. At $`p\ge1`$ use $`j>16p`$ and $`n_1\ge j`$. Thus at least half the mass lies at $`p\ge j/16`$. This also holds at $`j=1`$ by equality of the two weights. Expanding $`-\mathbb E(S_1 W)`$ pairs each such weight with the factor $`R\,2p/(2j-2p+1)\ge R/24`$. In the bin,
```math
                     -t_i\ge R/(48n_1).
```
The original upper pairing bound $`\mathbb E W^2/\lambda^2\le2^{8j+1}`$ needs no lower bound on $`n_1/j^2`$.

### Probability of the check and matched score

First compute on the true grouping with the true early partition, fixed before drawing the high matrix. The [balanced-mask covariance estimate](one-public-parity-law-with-equal-gain-at-every-legal-address.md#why-balanced-masks-suffice) still costs order $`4j+2\le T`$ of independence for a product involving an outside index. Indeed for either $W$ or $`\chi_i W`$, the Walsh expansion on independent signs gives the same covariance bound by the second moment of $W$ times the absolute single-label correlation raised to the number of hits. The bound on expected total squared coefficient error plus squared mass error for a specified bin is
```math
                   (N+1)\,2^{8j+1}(M+1)\,2^{-8k}.
```
Summing this over at most $N$ bins gives $`O(m^{-3})`$. The original span test recovers the true grouping with the stated high probability. All mask checks are invariant under the resulting change of order. Combine these failure probabilities by union including the early extraction failures. No moment calculation conditioned on a reconstructed partition is needed.

Enumerate group masks with the original polynomial cap, clear denominators and use a bounded draw with uniform fallback on overflow. The probability of using the combined law is at least one half. The in-bin excess is at least $`R/(624n_1)`$ and the excess at **every other root is zero**. All masses are computable exactly. To compare distinctness-weighted signs, put $`\gamma=R/(1024n_1)`$. Scale the law in each bin to excess $`\gamma`$ by mixing with uniform parity. Round the mixing probability down to the nearest multiple of $`m^{-5}`$. This costs at most $`m^{-5}`$ in success and keeps the fixed clock. Thus the absolute bound has the order in (1) on every checked input with the correct answer supplied.

For a given old source and independent generated rows the signed difference, substituted minus true, is
```math
                 2p_*\gamma(1-2^{-q}) + O(m^{-3}).
```
Indeed, before exclusions a fresh root and the genuine root agree in bin with probability $`2^{-q}`$. At any one fixed address the late draw gives distinctness probability $`p_*`$. Use these facts with the **constant** excess on the indicated bin first, and only then pay for the checks and rounding. This also gives a useful control on inaccurate answers. If the bin answer is drawn independently of the late data, with probability $u$ of being correct, replace the factor by $`u-2^{-q}`$. No correctness certificate was needed to lower the weight on other roots. The requirement is a signed improvement over a uniform guess after charging every error. Availability of such an improvement on arbitrary old instances has not been proved.

## Signed controls and verification

The [incidence and projection test](../experiments/the_exterior_keeps_a_short_table_but_hides_its_row.py) starts from 1,236,892 signed physical names and 5,118,749 clauses in shuffled order. It uses the [37-name old control](a-genuine-parity-after-one-missing-private-dimension.md), whose old scopes are ternaries on a triple system. Neither the old set nor a correct assignment is passed to the reader. On this reduced size use 12 labels as the component cutoff. It keeps 2,729 components. The first attempted rule of two components kept 1,176 additional labels and the projected displacement test failed. Three components retain exactly 37 names, each in between 8 and 18 components. They carry 222 old clauses.

Elimination uses 1,045,914 affine pivots and leaves five rows on these names. All 32 keys return two representatives. Each is checked against all the retained clauses and its replacement pins. The verified key is nine and fifteen physical positions change there. The full difference table has rank 21. On the eight diagonal positions alone, the best common parity accepts 28 of 32. That maximum concerns diagonal parities only.

The finite old instance has an odd number of true literals in each old clause. Each of the seven nonzero linear questions on the recovered three-bit root quotient was answered directly by adding old signed parity equations. This **uses** the extra old structure. An equation missing that property could reverse the answer. For each answered question the first mask perfect on the indicated four vectors succeeds on truth. On all 224 question and substituted-key combinations it succeeds 152 times. Both originally generated words are also verified on the full print. Here all 32 addresses pass distinctness. The [balanced check](../experiments/signed_parity_weights_after_one_bit_of_the_old_rows.py) at $`j=1`$ passes all fourteen half lists. After correcting all eight coefficients and including overflow, each has in-bin excess $`1225/16384`$, outside zero. The largest observed error energy was $`649/1225`$. Separately 17,160 finite falling-factorial checks agree with the height interpolation.

```sh
python3 -B experiments/signed_parity_weights_after_one_bit_of_the_old_rows.py
python3 -B experiments/the_exterior_keeps_a_short_table_but_hides_its_row.py
D=$(pwd)
cd ../math
~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/RandomHeightsForTheGenuineParity.lean"
```

Both Python checks and Lean passed on a clean signed archive. The Lean 4.19 checks cover `MinorityHeight.halve`, `mass_pos`, `prob`, `interpolate` and `combine` at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The independence, concentration, reconstruction, protocol and bin comparisons are mathematical arguments. The communication limit is on the indicated split only. It cannot exclude a joint computation, and computing the old answers is a substantive missing operation for that case.
