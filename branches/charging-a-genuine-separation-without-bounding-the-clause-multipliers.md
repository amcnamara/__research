# Charging a genuine separation without bounding the clause multipliers

December 17, 2026. BIAS, family 947, r1876. Working proof.

For each member of a family of signed prints, let a law be chosen **even with knowledge of both true words**. Certify a lower bound on its separation probability on those two words by an identity on pairs of candidates, allowing signed multiples of violated clauses and positive semidefinite factorizations for the surplus. We give a family on which at most an $`O(1/k)`$ fraction of the placements can receive a certificate above the usual constant scale, at the costs below. This holds separately at **every** legal measured answer of the same exterior construction. Arbitrarily large signed multiples are allowed, and no cancellation error is charged on either side of the identity.

The earlier [semidefinite comparison on real pairs](a-semidefinite-test-of-the-genuine-gap-without-any-selected-noise.md#what-a-successful-certificate-has-to-pay) at `c9f153009` permits exponentially larger single blocks and arbitrary real column factors. Its general identity pays for the sup norms on the entire table. We change the old clauses and use [exact zeros and positive blocks](positive-address-tests-larger-than-the-old-input.md) at `b3000c0ce`. This removes **all** the norm terms, with different size and precision requirements. There is no selected noise in the argument below. The separate [use of the noise estimate](one-correction-for-every-common-semidefinite-test-at-a-wrong-address.md#a-correction-lemma) uses one bit per slot, the full table norm and inverse power of logarithm noise.

## The genuine rows

Use the [printed construction](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$, $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$, and fixed correction bound $h$. Use a **single** [switched component](positive-address-tests-larger-than-the-old-input.md#putting-the-random-signs-in-the-clauses), with
```math
 q=k^2,\quad N=3q^2,\quad d=\lfloor q/128\rfloor,\quad t=\lfloor d/100\rfloor,
 \qquad B=\lfloor n/(16N)\rfloor .
```
Thus the $N$ edges each have $B$ slots, and the $`NB`$ slot bits $Y$ have their companion bits given by XOR with the switch $a$. A placement $`\rho=(\sigma,b)`$ chooses the slot and sign of each edge through the old parity clauses. The switch $`a=0`$ would give an odd parity contradiction in the bits $`X=Y_\sigma\oplus b`$. With $`a=1`$ the slots are forced to zero and there is a unique consistent extension.

Give the component $`\lfloor n/4\rfloor`$ free bits and a separate $`\lfloor n/4\rfloor`$ bits fixed to a vector $u$ by implications from $`a=1`$. The free bits are also fixed, to zero, by this antecedent, and both lists are free at zero. Use common proper padding as before. Include any fixed disjoint proper uniquely satisfiable payload on up to $`n/4`$ names, and fill the rest with fixed bits. Keep a common signed layout on all positions. At a fixed $u$ the true old word is independent of $`\rho`$. All this concerns the *internal* switch. The external guard stays zero.

Choose the early measurements of the printer with full raw row rank on each of the two separate lists. For the $`R=26k(s+2)`$ raw rows on old positions the failure probability is at most $`2^{1+R-\lfloor n/4\rfloor}`$. Keeping the early data fixed, the true answers as $u$ varies therefore include every one of the $`2^{26k}`$ measured answers. Each field value has $`2^{24k}`$ suffixes. Fix common late data as specified below. Keep all $u$ giving distinct hits and nonzero endpoints. Every retained row is a genuine promised print for every $`\rho`$.

For each retained $u$ include a column with the two true words. Also take columns $`(z,Y)`$ for all measured answers $z$ with distinct hits and nonzero endpoints, and all slot settings. Set $`a=0`$, the bits subject to the $u$ implications to zero, and the payload and fixed pads correctly. Use an affine section on the free bits so that the actual raw totals give $z$, for example specifying the aggregate on one share and zero on the others. Complete every gate on both words. Thus $z$ is computed, without changing a marker. These column assignments are independent of $`\rho`$ and $u$. The only possible failures are individual forbidden triples in the old parity checks, independent of $z$. At least one fails on every such column. The true column depends on $u$ and is legal.

## The identity and costs

Fix $u$. The following costs may be paid afresh for this $u$. Let $`P_\rho`$ be the separation probability of any one law on the permitted cuts on this print. A cut has one arbitrary parity and a Boolean correction on at most $h$ positions. The law is the same when evaluated on all columns of this row, but can change completely between rows. Consider identities on the columns
```math
              P_\rho-\beta_\rho
               =\sum_j V_{\rho j} K_{\rho j}
                 +\sum_i \mathrm{tr}(A_{\rho i} Q_i).                  \qquad (1)
```
Here $`V_{\rho j}`$ is the indicator of an individual violated clause of either word. Indicators of equality of the words, an old bit differing between the words, or the outer guard being one are also allowed. At the true column all these are zero. The matrices $`A_{\rho i}`$ and $`Q_i`$ are positive semidefinite, respectively a row factor and a column factor. The argument works also for certificates defined on more columns, by restriction.

* Across the rows claimed, each real multiplier matrix $`K_j`$ on rows and columns may have ordinary rank $`2^{k^2}`$. Equivalently its rows can use a common column space of this dimension. Different clauses can use different spaces. No bound on any coefficient or value is needed.
* Allow blocks with $`\sum_i D_i^2\le n^3/k^{22}`$, where $`D_i`$ is the side of a block. In addition allow $`2^{k^2}`$ blocks of sizes at most $`n^{1-\epsilon}`$ for any fixed $`0\lt\epsilon\lt1`$. Scalar positive factors are included. Require rational entries of the column factors on $`(z,Y)`$ of numerator and denominator bit lengths at most $`2^{k^2}`$. The row factors are arbitrary real positive semidefinite matrices. All blocks count across the rows claimed.

For **any** such family of identities, except on at most an $`O(1/k)`$ fraction of all placements, every claimed row satisfies
```math
               \beta_\rho\le\tfrac12+C_h\sqrt{k}/m+2^{-\Omega(k^3)}.    \qquad (2)
```
The exceptional set can depend on the certificate data. In particular a family certifying success beyond this bound on all placements cannot exist. The choices of legal answers and print data are independent of the certificates.

## Local probabilities before choosing the late data

Use the signed edge mass $`\mu`$ of the [small shores](positive-address-tests-larger-than-the-old-input.md#a-signed-law-on-the-edge-bits), and define the full uncorrected mass on the slots by
```math
                 \widetilde W(Y)=2^{N-NB}\mu(Y_\sigma\oplus b).
```
This has mass one. We first bound the separation under this mass, ignoring the future choices of positive factors and multipliers.

At each measured answer the early positions accessible to a cut are affine in $Y$. Indeed they are inputs, fixed values, copies, affine gates and prefixes, or deterministic functions of the fixed answer. Old clauses testing signs have no evaluation gates that record their satisfaction. Subsequent measurements have coefficient zero on old chains. The affine section makes the linear part in $Y$ independent of $z$. Thus the character for any subset of at most $`2h`$ early positions has a slot mask and a sign given by a fixed function of $z$. One can include fixed copies and polarity changes in these signs. For later taps that expose low data, use the usual freeze before applying the high estimate.

Except for a $`2^{-\Omega(k^3)}`$ fraction of placements, none of those masks of size greater than $d$ consists solely of selected slots. In fact a given mask of size $j$ has probability zero of this if it repeats a group, and $`B^{-j}`$ otherwise. There are only polynomially many masks in $m$ for fixed $h$.

For every remaining placement, the joint masses on any such support are nonnegative. Here are the details, since $`\widetilde W`$ need not be nonnegative.

1. A mask seeing any unselected slot has moment zero. Of the others only cuts have a nonzero moment, by the size guarantee and the definition of $`\mu`$. These nonzero masks form a subgroup on the subsets of the support under symmetric difference. Every sum within the support is still covered by the same size guarantee.
2. The signs on the subgroup multiply, by the small shore triangle identity, including after the flips and the signs at $z$.
3. To recover a table entry by Fourier inversion, multiply each moment by the sign of the specified outcome and sum, then divide by the table size. Translation by a nonzero term's index permutes the terms and multiplies them by that term, zeros included. A negative term therefore forces the sum to vanish. All other sums are nonnegative. Mass one follows from the empty subset.

At a **fixed support**, the full list of moments as functions of $z$ has at most $`3^{2^{2h}}`$ possibilities. Each is a fixed sign function times zero, one or minus one. This is where one can use the late choice **simultaneously** for all these placements. No union over the exponentially many possible $Y$ or $`\rho`$ is required.

Use the [simultaneous cut estimate](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#the-simultaneous-cut-estimate). More explicitly, at each measured point replace the correction sign by its average under this small ordinary probability table, keeping the ordered visible hits and the frozen positions. The average is bounded by one in absolute value and equals one when none of the visible readings change. Common positions cancel in the parity. The early table is fixed before the late coefficients, and the bounded visible kernel is independent of the high matrix as required there. Use each of the constantly many possibilities for this support in the interpolation and ordinary group estimates. This changes the union bound only by a constant for fixed $h$. Averaging over these early readings is valid separately at each support, even if there is no common probability law on the full words.

Choose the late data passing those estimates and the public checks, with positive constant surviving fraction as in the [normalization on survivors](when-one-parity-law-has-to-serve-all-the-surviving-addresses.md#one-fixed-law-of-addresses). This specifies the data used above. Writing a bar for the uniform average over surviving measured answers, we obtain for all such placements and all laws
```math
                  \widetilde W(\overline P_\rho)
                       \le\tfrac12+C_h\sqrt{k}/m .                  \qquad (3)
```
Constants absorb the negligible loss from deleting zero endpoints. This bound is on the average of the separation probabilities, with no assumption that the genuine answer is typical for the chosen law.

## Taking just one projection

Average (1) over $z$ with $Y$ held fixed. The violations left are local in $X$ and do not depend on $z$. For each $j$ choose a spanning list of the rows of $`\overline K_j`$. The total list size is $`2^{O(k^2)}`$ since only polynomially many clauses are used by the switch. All other violations are zero. Each $`\overline Q_i`$ is positive semidefinite. Adding the rationals over at most $`2^{26k}`$ answers costs at most $`2^{O(k^2)}`$ bits on each entry, even by multiplying all denominators. The resulting lists are fixed for the entire placement calculation. If the certificate only claims some rows, use the same lists on the entire domain in this calculation.

Apply the [exact projection and sign average](positive-address-tests-larger-than-the-old-input.md#normalization-and-the-exact-projection) to these lists. We give the parameter changes explicitly.

* Use $`L=B^{4t}`$ and deletion of at most a $`2^{O(k^2)}B^{-2t}`$ fraction of the array. The row count divided by $`B^N`$ for the projection is at most $`2^{O(k^2)}2(N/B)^d`$. The increase to the stated bit lengths and list sizes fits in these estimates. The loss in the coordinate projection norm is at most $`B^{-d/4}`$ except on a $`2^{-\Omega(k^3)}`$ fraction.
* The large blocks now have total expected squared error at most $`O(k^{21}/n^3)\sum_i D_i^2`$ by equation (4) there, since $`\log L=O(k^3)`$ and $`B=\Theta(n/k^4)`$. This is $`O(1/k)`$. For the additional blocks the restriction tree costs at most $`2^{O(k^2)}\sum_{j=t}^N(4n^{1-\epsilon}N^9/B)^j=2^{-\Omega(k^3)}`$.
* After normalization the resulting signed mass $W$ has mass one and differs in sum of absolute weights from $`\widetilde W`$ by $`2^{-\Omega(k^3)}`$. Indeed before normalization the projection changes the sum by at most $`B^{-d/4}2^{O(k^2\log k)}`$ in absolute variation. The deletion itself costs at most $`2^{O(k^2\log k)}B^{-2t}`$ by the density bound. The extra normalization error is at most the mass error times $`2^{O(k^2\log k)}`$, since that also bounds the initial absolute mass.

Outside the stated exceptions, $W$ kills every $`V_{\rho j}\overline K_{\rho j}`$ exactly and $`W(\overline Q_i)`$ is positive semidefinite. The latter gives a nonnegative trace against the row factor, regardless of its size. Apply $W$ to the averaged identity to get
```math
              \beta_\rho\le W(\overline P_\rho).
```
Use the absolute variation estimate **only on the probability of separation**, bounded by one. Equation (3) now gives (2). In particular the size of the multiplier makes no contribution. Using one projection after averaging avoids paying the large-block exception probability once per address.

## Matched subtraction on the same old clauses

There is a second use of the same cost bound. For a fixed old list and a bounded score $`|g|\le1`$ on the random measured generator and a proposed answer, form
```math
       \Delta(w)=\mathbb E[g(Q,D,Q(1,w))-g(Q,D,Z)] .
```
Here $Q$ is the fresh uniform aggregate matrix, $D$ the rest of the printer data and coins, and $Z$ an independent uniform answer. The old string $w$ enters only through the argument shown. All failures are included without conditioning. The score itself can differ for every placement. This is the [original signed comparison](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress).

Use old columns only, with zero free bits on the active columns. On the true column use the actual old solution. Take (1) for the old violations, replacing $`P_\rho`$ by **any** quantity $`F_\rho(w)`$ bounded in absolute value by $`2|\Delta(w)|`$, including the absolute excess, either sign, or its square. Then outside the same order of exceptional fraction,
```math
                         \beta_\rho\le 2^{-\Omega(n)}.              \qquad (4)
```
This holds for each fixed $u$, with no need for a particular good draw of the measurements.

Indeed the projection applies directly to these functions of $Y$, with no proposal average. For the [matched orthogonality estimate](the-cost-of-selecting-a-restriction-on-the-actual-pair.md), use the functions $`2^{26k}{\bf1}_{Q(1,w)=Z}-1`$. They are mutually orthogonal for different $w$, each of squared norm $`2^{26k}-1`$ by uniform independent readings at two different words. Their inner products with the one score evaluated at $Z$ are exactly $`\Delta(w)`$. Thus $`\sum_w\Delta(w)^2\le2^{26k}-1`$. Since $Y$ occurs literally in the active old assignment, different columns use different old strings.

The bound in absolute variation would lose precision here. Instead use the actual point weights of the [kernel projection](exact-positivity-on-common-matrix-tests-of-the-address.md#one-exact-projection-for-all-the-leaves). Before normalization they are
```math
  2^{-NB}{\bf1}_{\Omega}(Y)\,2^N\mu(Y_\sigma\oplus b)
               \chi_\sigma(Y)\sum_\tau c_\tau\chi_\tau(Y),
```
where $`\chi_\tau`$ uses the one slot per group specified by $`\tau`$. The vector $c$ is an orthogonal projection of a coordinate vector, hence has Euclidean norm at most one. The characters are orthogonal and $`2^N|\mu|\le 2^{O(k^2\log k)}`$. The Euclidean norm of the weights is therefore at most $`2^{-NB/2+O(k^2\log k)}`$, also after normalization. Cauchy–Schwarz proves (4) since $`NB=\Theta(n)`$.

[PriceOnTheGenuineAddressTable.lean](../lean/PriceOnTheGenuineAddressTable.lean) at `4e47ac768` checks nonnegativity from the tap permutation, the orthogonal coefficient estimate after multiplication by the bounded density, and evaluation of an exact certificate from the stated zero and positivity conditions. Lean 4.19, trust zero, standard axioms. The probability bounds, the projection hypotheses and the application to the signed clauses are on paper.

## What is left

For instance take the surplus $`P_\rho-\beta_\rho+\sum_j V_{\rho j}`$ with the sum over first-word clauses and $`0\le\beta_\rho\le1`$. Its entrywise nonnegativity is equivalent to success at the true column. Its ordinary rank is polynomial in $m$. On the active columns the probabilities are in the span of the separation indicators of the cut choices. At fixed $z$ the parity contributes just one bit since the common positions cancel and the array change is fixed. Only polynomially many corrections remain for fixed $h$, so summing over $z$ costs only a further polynomial factor. Each local violation uses a triple of selected signed slots and has only polynomially many possibilities. The true column adds at most one to the rank. Yet a positive factorization within the costs of (1) cannot certify success above (2) across the family.

The obstruction is to the form of the certificate. One may know the true words and assign a separating cut with probability one, and one may verify the actual clause values without any such factorization. No requirement that an arbitrary reader or proof use these identities has been shown. The unrestricted constant gap stays open.
