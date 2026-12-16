# A perfect public cut when all affine address tests leave every input

December 16, 2026. Family 947, BIAS, r1871. The [product reader](using-products-hidden-in-the-signed-address-before-choosing-a-parity.md) succeeds on actual growing two-word prints at full address rank and maximum diagonal distance. On the **same** prints requiring simultaneous success on all the addresses left by affine projection loses every inverse polynomial advantage. The distinction holds even with the original clauses visible and a fixed number of arbitrary correction positions allowed in the simultaneous test.

## Scope of the separation

Use the [fixed protected layout](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions). Write $`m=2^k`$ for the number of source names, $`d=2^{\lceil\log_2 k^2\rceil}`$ for the address length and latent width, $`s=\log_2 d`$ for the bits in a step, and $`\ell=2ks`$ for the bits in the entire ordered index list. The full field coefficient count is $`K=2k^5`$. There are no extra paths. Use any sufficiently large $k$. The actual words have nonzero distinct latent vectors. We can require their distance to be exactly $`2k`$. Fix the maximum number $h$ of positions in an arbitrary correction to a parity.

There are two families.

* **Conjunctions.** On the first family one deterministic polynomial-time reader returns an ordinary parity separating the two actual words perfectly. It works even with the names and their signs independently scrambled. Neither source values nor the layout enter the reader.
* **Rectangles.** On the second family the one-layer list procedure alone gives excess at least $`\Omega(2^{-3k/4})`$ on every such true pair of the good prints. The unconstrained quotient requires $`\ell`$ bits. The table substitution still leaves at least $`d/2`$ free directions but only $`k+\lfloor k/2\rfloor`$ affect the diagonal change. The full chord can remain superpolynomially rare even after using the correct product parametrization.

Here **good prints** are the simultaneous outcomes specified by the proof below. They occur with probability tending to one before imposing the maximum-distance requirement, which costs only a constant factor. One may start with any proper uniquely satisfiable old source on the first $`m/2`$ names. Both algorithms have polynomial clocks outside the guarantee as well.

For each family consider *all affine equations on exterior positions* in the proof space $`W_D`$ of the **entire** printed formula, for the absolute linear degree bound $`D=\Omega(m)`$ in the [one-guard test](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#keeping-every-address-after-affine-and-quadratic-filtering). The exterior includes the source and the raw address computation. After imposing these equations one can still realize every address. Propagate the late circuit on the remaining candidate inputs, ignoring the original exterior clauses. Require advantage on every such candidate with two legal latent readings. For **any** distribution of allowed corrected cuts, even chosen in unlimited time after inspecting all coefficients, the advantage on at least one candidate is at most

```math
                 \frac{1+O_h(k/d)}{2\binom dk}.                    \qquad (1)
```

This upper bound concerns imposing the proved affine lines on the exterior and then completing the late computation. In particular a quadratic graph restriction on the exterior itself, or an affine test **also using late nonlinear wires after completion**, does not have to accept the artificial candidates. The product reader deliberately uses the original clauses before the comparison. No bound on every use of those clauses is asserted.

## Two sets of address positions

Reserve a first block of $r$ address bits $B$ and a suffix $y$ of length $`d-r`$. The two constructions are as follows.

1. For conjunctions take $`e=\lceil\log_2(2\ell+1)\rceil`$ root bits $u$. For every nonempty subset $T$ of these bits put $`\prod_{i\in T}u_i`$ in its own address coordinate, so $`r=2^e-1`$. Use the root itself at a singleton. Otherwise split $T$ into two parts of as equal size as possible by a predetermined rule, and use an AND of their product names. There is only one named product per subset. Its depth is at most $`\lceil\log_2 e\rceil`$.
2. For rectangles take two groups of root bits $u$ and $v$, of sizes $k$ and $`l=\lfloor k/2\rfloor`$ respectively. In the first block put the $`r=kl`$ products $`u_i v_j`$. Use one AND per product.

In both cases $`2\ell\le r\le d/2`$ for large enough $k$. Keep **every** conjunction and XOR gate position in the count. Encode an AND by its two implications from the output and its one converse clause, and an XOR by its four clauses. Pad binaries and pins to proper ternaries with all signs, using spare old names. All defined positions are fresh. The reader is not told which old positions, block order or products were used.

Each root and suffix bit is an old input position XOR its own marker. Use distinct old positions. Take the [single guarded contradictory core](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#keeping-every-address-after-affine-and-quadratic-filtering) with markers and private variables implying the guard. The old source and the guard construction leave enough names for all these new variables since their extra number is $`O(d)`$ and the core with guard gates uses at most $`m/4+1`$ names. Pin spare positions to zero. At the true source the guard and all markers vanish. The old positions determining the actual roots and suffix need not be known. Every gate has its unique extension. The effective address bit is the indicated name, using the required number of separate raw chains with that XOR. Choose these early rows before sampling any late coefficients.

At guard one fix the true old word and vary the markers to give **any** roots and suffix. Leave the private core variables formal, evaluating both readings. This is the one-guard substitution. For fixed roots and suffix every position is affine in the private variables, with all late positions constant in them. The only nonzero clause images are the violations of the contradictory core. At private string zero every affine line on the whole formula under the stated proof degree therefore holds. This uses the proof-space bound for the core, even though the substituted point itself is not a solution.

The genuine product vectors $B$ span their whole block affinely. For conjunctions the nonempty monomials together with the constant are independent by binary subset inversion. For rectangles the all-zero vector and all unit vectors occur. The suffix is unrestricted in this comparison. In particular there is a fixed **affine section** from all addresses $`A=(B,y)`$ to the exterior, in the affine hull of the just-described settings with private string zero. Choose a basis of differences there mapping to an address basis. It satisfies every exterior affine line under consideration and is independent of the later choice of index and latent coefficients. This follows by choosing the basis using only those exterior settings. We use just this section for (1).

## Following the products from anonymous inputs

Apply the [table rules](using-products-hidden-in-the-signed-address-before-choosing-a-parity.md#which-tables-can-be-used) in the recovered exterior. The output address literals coincide up to sign, in the local affine relaxation, with the indicated pure names. Indeed all raw chains and their sums are affine gates with local exact equations. The roots and the suffix vary independently in that relaxation, which also admits the formal root and suffix settings above. For this last assertion the active guard reduces to core triple violations of degree three in the private variables. Every affine relation from an individual scope is a degree-three consequence of its forbidden tuples, so the private string zero satisfies those relations.

Here are details ensuring the syntax does not introduce an unwanted table.

* Products have distinct input and output names. Their three-name defining scope is not shared with a different gate. Padded binary implications use spare old names. The binary restrictions involving the output and either input on the defining scope are exactly the two required implications. In particular no other binary denies a value attained by the honest gate on its four formal input pairs. Both input values and their joint four combinations occur on the marker settings, since a conjunction splits into disjoint groups.
* A new nonlinear definition can only come from an unpaired ternary. A relation given by binary exclusions alone is closed under bitwise majority, while a nonaffine two-input graph is a signed AND graph and fails this closure. For AND, take input pairs $`01,10,11`$. A full XOR scope already has four rows of an affine graph. It cannot leave exactly four rows of a nonaffine graph.
* An input of a product cannot also be recognized as the output at that same scope. With the other input zero the output is zero and the proposed input takes both values. Other product outputs and the roots are distinct even up to complement in the affine relaxation, by independence of their different monomials. Old and private gate positions are fixed on the formal marker settings at private string zero. They cannot supply an affine alias of any one of the varying monomials or suffix bits. The only remaining positions are in linear wiring or copies, with no independent nonlinear definition.

Thus every product is followed down to its roots at the chosen depth, and all suffix bits are retained. In particular the conjunction height fits the allowed height since $`e\le2(s+2)`$. The root and suffix combinations are all present. Products in the rectangle case use just one layer. The reader has acquired the parametrization solely from the signed input and does not need to test that the source belongs to this construction.

## Which indices and latent words are printed

Draw a uniform affine map $`L:\mathbb F_2^r\to\mathbb F_2^\ell`$. Its output on $B$ gives in order the bits of the $`2k`$ walk indices. Each bit of this affine map is the low bit of a field polynomial of degree at most one in the whole address. Indeed multiplication followed by reading the low bit is a nondegenerate pairing over the binary field. Find the coefficient for any desired linear form by elimination on the given tower basis and add the offset.

Each secret bit is the XOR of $`2s+3`$ shares. Draw independent uniform polynomials of $K$ coefficients for all but one, then choose the last by requiring their **polynomial sum** to be the specified degree-one polynomial. This gives exactly the required index. Use fresh independent uniform $K$-coefficient polynomials for every pad and every initial latent bit. Fix the selector and use the full limits for all steps. No trace value or index itself is added as a physical position.

For an index list $I$, let $`Z(I)`$ be the XOR of its unit vectors on $d$ positions. If the initial latent vector at $A$ is $`V(A)`$, the second is $`V(A)+Z(L(B))`$. In particular every suffix direction is a period of the diagonal change. On the unrestricted affine section the linear part of $L$ has rank $`\ell`$ except with probability at most $`2^{\ell-r}`$ by a union bound on nonzero row combinations. The map $Z$ on all lists has no nonzero additive period. Indeed varying just one shifted index would have to keep the sum of the two unit vectors at that index and its translate fixed. This fails for $`d\gt2`$. Thus the minimal quotient dimension on that section is $`\ell`$.

At the real input, all $`2k`$ sampled indices are different with probability
```math
               \prod_{i=0}^{2k-1}(1-i/d)\ge \exp(-O(1)).
```
Use $`1-x\ge e^{-2x}`$ for $`0\le x\le1/2`$. Then the change has weight $`2k`$. For every nonzero change, the uniform initial latent vector gives a legal independent pair except with probability $`2^{1-d}`$. All subsequent high-probability conditions can therefore be required jointly with an actual maximum change.

## A perfect cut despite the unrestricted rank

For conjunctions abbreviate $`M=2^e`$. The $M$ possible first blocks are affinely independent by the subset argument. The $M$ lists $`L(B)`$ on these blocks are consequently **independent uniform** ordered lists. With probability tending to one the corresponding $M$ binary changes are linearly independent.

To see this, adding any $j$ specified changes gives a walk of length $`2kj`$. Its chance to return is at most
```math
                  (2kj/d)^{kj}.
```
A return has a pairing into equal indices. Use at most $`(2kj)^{kj}`$ pairings. The return probability is nonincreasing in $j$ since by character orthogonality it equals
```math
         2^{-d}\sum_{i=0}^d\binom di(1-2i/d)^{2kj}.
```
For $`j\le j_0=\lfloor d/(4k)\rfloor`$, sum the first bound over the subsets using $`\binom Mj\le M^j`$ and $`M2^{-k}=o(1)`$. Above that range every probability is at most $`2^{-kj_0}=2^{-\Omega(d)}`$, while $`M=O(k\log k)=o(d)`$. This proves the independence claim.

A linear system with those rows can impose answer one on all the changes. The deterministic [perfect test](using-products-hidden-in-the-signed-address-before-choosing-a-parity.md#two-choices-on-these-clauses) finds such a parity with no access to $L$ or the chosen subset labels. It works simultaneously on the actual product image regardless of the still-free suffix and initial latent vector.

For rectangles there are $`M=1+(2^k-1)(2^l-1)`$ different available first blocks. Three **distinct** blocks are affinely independent over the binary field, so any one, two or three distinct lists are independent uniform. Their changes have no relation on at most three terms with probability tending to one by the same pairing bound and $`M^3=2^{O(k)}`$. Thus the list has no zero, duplicate between distinct blocks or triple summing to zero. As a function of the two groups of root bits the product map has no nonzero period. A shift has difference
```math
           u_0v^\top+uv_0^\top+u_0v_0^\top ,
```
and varying either input forces the other shift to vanish if this is identically zero. Therefore the computed quotient has exactly $`k+l`$ bits. It fits the list budget $`2^{k+l}\le m^2`$. The [square density on the list](using-products-hidden-in-the-signed-address-before-choosing-a-parity.md#two-choices-on-these-clauses) gives the claimed excess.

In either case, sampling a uniform exterior point or even sampling a uniform assignment of the roots and suffix makes a particular real chord hard to find. Indeed a repeated full address has probability at most $`2^{-(d-r)}`$. At a different address the two initial vectors are independent uniform for fixed $L$ by interpolation. The probability of hitting **either real endpoint** is at most $`4\cdot2^{-d}`$. Thus on average over prints the chance is exponentially small in $d$. By Markov's inequality it remains exponentially small for all but an exponentially small fraction of prints. The [older chord sampler](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md#one-parity-distribution-for-all-the-edges) has exactly zero excess at the real chord if neither endpoint occurs among its observations, by its Fourier coefficient formula. This bounds the procedure based on polynomially many such samples. It does not restrict sampling rules that inspect the clauses to choose other prefixes.

## The choice can inspect the whole map

We prove (1) on the unrestricted affine section. [The weighted two-list comparison](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#a-change-of-measure-on-two-printed-lists) uses independent field polynomials at distinct addresses. We cannot assume those hypotheses for the indices here. They are affine in a shared block, and all suffixes with the same block give identical indices. Use only the following parts of the comparison.

* Take $`t=k`$, $`Q=\max(1,4h)`$. Denote the nonnegative scoring weight on the two halves of the index list by $`W(I)`$. It is bounded by $`M_0=4(k+1)(64Q^2)^k=2^{O_h(k)}`$. For an independent uniform list its mean is one and its mass on illegal pairs with an independent uniform latent vector is $`\pi_k=(1+O_h(k/d))/\binom dk`$.
* Under the weighted uniform list, with uniform latent bits, the sign product of any fixed corrected parity has nonnegative weighted mean provided the local observations retain the [miss invariance](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#a-shorter-pair-pays-for-every-local-observation). In this calculation include all touched varying endpoints in $U$, of size at most $Q$. Observations may be arbitrarily correlated with the initial bits on $U$, the hit pattern there and its labels. Outside initial bits must remain independent fair bits. The missed indices must retain their conditional law. In particular the proof uses only equality of the corrections when the net change on $U$ vanishes and a bound of one on their product otherwise.

We show that these two conclusions hold up to an error $`o((k/d)/\binom dk)`$, simultaneously for every choice made after reading the formula. Fix a set $J$ of at most $h$ physical positions. Mark all the share rows entering inspected terms as in [the one-unseen-row argument](how-to-hide-one-walk-step-on-the-actual-public-positions.md#one-unseen-row). This marking uses the positions in the fixed unsigned wiring. Changing coefficients may alter signs and constants in the field computations, but not the indexing of the operands, their row attachments or affected vertices. We can work before any final signed permutation, since that permutation acts bijectively on the allowed cuts up to a global bit.

For this set choose an unmarked row to be the dependent row for **each** secret bit. This is a change of sampling description, preserving the entire joint law. Given $L$ the share polynomials are uniform on tuples with prescribed sum. The polynomials in all other rows remain independent uniform, jointly independent of $L$. Freeze those polynomials whose field intermediates are inspected, including any inspected pad computations, and the latent polynomials on $U$. This freeze is independent of $L$. The choice of dependent row can differ between sets $J$. We will use simultaneous bounds on events, without resampling an actual print in response to a choice.

### A small side channel for each hit pattern

At a fixed address $A$ and fixed freeze, look only at the law of the following observations under the remaining coefficient choices.

* Include the initial bits on $U$.
* Include the readings at $J$ on both assignments, in their latent order.

These observations take at most $`2^{Q+2h}`$ values. Conditional on a prescribed list $I$, their distribution depends on $I$ only through the pattern $`\eta`$ giving its hits to $U$ and their labels. Crucially, for each $`\eta`$ it is a probability kernel $`\mu_{A,\eta}`$ **independent of the choice of $L$**.

Here is the justification for the last assertion. For the unmarked dependent row the final share at this address is fixed by the aggregate index and the other shares. No interior coefficient wire of that row was frozen or read. The unfrozen, nondependent shares and pads at this address are fresh. Changing the prescribed list without changing $`\eta`$ can therefore be carried out by the [single-address bijection](how-to-hide-one-walk-step-on-the-actual-public-positions.md#one-unseen-row). Change the dependent share, restore all other rows of each multiplication with its free incident pads, and at the inspected vertices use equality of the decoded results to restore every exposed output prefix. The transformations are invertible and preserve the free uniform law. Early values come from the fixed section. They do not use $L$. The procedure does not assert that a **chosen** row is secret from the chooser. It describes the observations for a fixed $J$ in a probability calculation. In particular the argument would fail if the side channel could directly read the aggregate list.

Take $A$ uniform on all addresses in the section, including the suffix. For each fixed $J$ and $`\eta`$ compare the joint distribution of $`(L(B),O)`$, where $`O\sim\mu_{A,\eta}`$, with the product of a fresh uniform list and the address-averaged observation. This is the [generalized leftover hash comparison of Dodis, Ostrovsky, Reyzin and Smith, Lemma 2.4](https://cs.nyu.edu/~dodis/ps/fuzzy.pdf#page=11). Here the exact estimate follows directly. Write $`\Delta(i,o)`$ for the difference of those masses. Then
```math
 \mathbb E_L\sum_{i,o}\Delta(i,o)^2 \le 2^{-r},\qquad
 \mathbb E_L\sum_{i,o}|\Delta(i,o)|
       \le 2^{(\ell+Q+2h-r)/2}.
```
In the first expansion use two independent addresses. Unequal blocks give zero by pairwise independence. Equal blocks cost at most one and have probability $`2^{-r}`$. The second inequality is Cauchy–Schwarz. The estimate holds conditional on the freeze.

Put $`\epsilon=2^{-3\ell/8}`$. There are $`2^{O_h(k)}`$ sets $J$ and at most $`(Q+1)^{2k}`$ patterns per set. Since $`r\ge2\ell`$, Markov's inequality and a union bound give, with probability tending to one, error at most $`\epsilon`$ for each such kernel. To use the actual pattern, take just those entries in each comparison whose list has that pattern, then sum. The combined error in absolute mass is at most $`(Q+1)^{2k}\epsilon`$. We did **not** condition on a rare pattern and divide by its probability.

On the product side of this comparison, draw a fresh uniform list, determine its pattern, and draw observations from the corresponding averaged kernel. There the missed indices retain exactly their required law. The marginal of the initial bits on $U$ is the same for every pattern. This marginal is within $`\epsilon`$ in absolute mass of uniform for all $J$ with probability tending to one. In fact the latent polynomial readings are pairwise independent across the $`2^d`$ addresses. The expected squared deviation summed over the at most $`2^Q`$ possible initial strings is at most $`2^{-d}`$. Apply Cauchy–Schwarz and Markov again. Replace this marginal by uniform, keeping the conditional observation kernels, with arbitrary completion on missing values consistent with the two local readings. Equivalently sample a fresh uniform local string and condition the common outputs on it wherever defined. On a missing string use two identical common readings and the actual local array cells. This preserves agreement for zero net change on $U$.

The ideal probability space now has the two required properties for **all** dense parities and tables supported at this $J$. Indeed at one address the outside initial bits were independent uniform and independent of these inspections, so one can draw them last in both laws. The final parities, change, legality and sign comparison are functions of those bits, the list and the observation, since common parity terms cancel. Multiplying the absolute mass error by $`M_0`$ suffices. No union over dense masks has been spent on the leftover hash estimate.

### Passing to realized coefficients

The preceding comparison concerned means over the remaining polynomials. Fix $J$, its freeze and $L$. Each score on the affine section depends on the unfrozen polynomials only through their final letters at this address. The dependent share at this address uses the prescribed sum. Hence each fixed score has independence through $K$ distinct addresses, even when their index lists coincide. This includes the weighted legality score and the sign product with its weight. A selected wire of an unfrozen field evaluation would break the assertion, which is why the polynomial freezes precede the comparison.

Use the [same even moment](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#uniformity-after-the-clauses-have-been-read) of order $`2k^4\le K`$, now with tolerance $`k^3 M_0 2^{-d/2}`$. Sum the conditional error probabilities over all $`2^{O_h(k^4)}`$ effective choices and integrate. With probability tending to one the required conclusions hold on the fixed chosen print, with total error bounded by
```math
     \xi=M_0\big((Q+1)^{2k}+1\big)\epsilon+k^3 M_0 2^{-d/2}
           =o\left(\frac{k/d}{\binom dk}\right).
```
Indeed $`\ell=2ks\ge4k\log_2 k`$ and $`\log_2\binom dk\le k\log_2 k+O(k)`$. The empty set of positions covers the weight and legality checks. The weighted mean of the sign product of every allowed cut is at least $`-\xi`$, the weight mean at most $`1+\xi`$, and the legal mass at least $`1-\pi_k-\xi`$. Discarding illegal addresses from the numerator cannot increase its unnormalized success count. On legal addresses with masses proportional to $W$, success of any distribution over the cuts is at most
```math
                \frac{1+2\xi}{2(1-\pi_k-\xi)} .
```
This proves (1). The cases in the upper test are formal. The true input has only two words. The product method restricts the address before imposing a simultaneous guarantee and thereby succeeds on precisely the same prints.

## Evidence and limits

[The index check](../experiments/the_address_product_before_the_public_field_expansion.py), `2d7737b8f`, includes the following signed-archive tests.

* At $`k=128`$, the unrestricted block map has rank 3,584, and the monomial domain gives 8,192 addresses in the first block. Their 8,192 binary changes on 16,384 positions have rank 8,192. One mask of weight 4,099 has odd intersection with every change. The minimum change weight was 238 and 1,120 changes attained the maximum 256. This check generated all the index columns and used subset inversion, before printing the field and source gates.
* The 60 small return probabilities agree between the distance recurrence and the complete character sum. All 256 affine maps of three bits to two, with two more suffix bits and four possible side labels, give mean squared discrepancy $`63/2048`$ and mean absolute mass discrepancy $`69/128`$. A side label allowed to read the new map directly gives away the first output bit in every one of its fourteen nonconstant choices. Such a label is outside the independence calculation.
* [The signed row tests](using-products-hidden-in-the-signed-address-before-choosing-a-parity.md#signed-controls) exercise graph recovery, all copies and the actual sampling and perfect tests on reduced prints. We did not expand the full circuit at $`k=128`$ or exhaust its cuts. The growing proof and the handling of the correlated field coefficients are mathematical arguments.

```sh
python3 -B experiments/the_address_product_before_the_public_field_expansion.py
```

The conclusion is a separation between two ways of using the source clauses on one family. It does not certify that an arbitrary two-word print has any low-height graph substitution reducing the difference. A reader on arbitrary inputs and the original BIAS obligation remain open. No priority claim is intended.
