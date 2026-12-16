# When two positions beat ordinary parity at the full public distance

December 16, 2026. BIAS, family 947, r1871.

The reader gets just the arity and the proper signed ternaries. The target is to separate the two actual satisfying words by one parity, optionally adding an arbitrary table on two individual physical positions. **There are growing public families on which the two-position reader beats two thirds. An ordinary parity reader meeting even two thirds on every such input would give verified randomized polynomial-time SAT search.** This is a conditional distinction on actual inputs. There is an unconditional separation for simultaneous guarantees over formal candidates on single prints.

Use the [protected layout](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions) with all $`m=2^k`$ source positions, $`d=2^{\lceil\log_2 k^2\rceil}`$ address and latent positions each, and all $`2k`$ steps enabled. Include every gate, copy, padding row and comparison. There are no appended paths. The late field polynomials have $`K=2k^5`$ coefficients. Assume the unique source promise, both latent endpoints nonzero and **exactly** $`2k`$ changed diagonal positions. In particular no reader's success on a shorter displacement is assumed.

## A test the reader can actually perform

Identify the diagonal cells $`X_i`$ and their signed change literals $`D_i`$ by [incidence and the common control](choosing-a-cut-by-the-number-of-changing-diagonal-positions.md). On the two words, the cell values differ exactly when the common literal is one. Permuting the names, flipping individual polarities or reordering the rows and the literals is allowed. The pair of guard clauses has the same sign for the change literal, so its orientation is known even without orienting the array cell.

Keep every diagonal whose change has **not** been proved zero. Use the following closure, including the late gates.

1. On each triple take all affine equations satisfied by its allowed assignments. This includes the constant, copy and XOR equations. Every equation here is a sum of the forbidden assignment indicators.
2. Collect binary clauses by adding two rows with opposite padding signs. For every printed ternary $`(\neg a,\neg b,z)`$ with the two resulting implications from $z$ to $a$ and $b$, enter $`z=ab`$. These are literal values over the binary field. Indeed the converse gives $`ab+abz=0`$, and multiplying $`za=z`$ by $b$ and using $`zb=z`$ gives $`abz=z`$.
3. Parametrize the current affine space by free positions. Substitute in every product equation, reduce squares and eliminate all pair terms. Insert the resulting affine rows. Repeat until no dimension drops.

Each step belongs to binary polynomial calculus through degree three. Substitution into a product uses linear multiples of affine equations. Elimination uses sums. There are at most the arity many strict drops, with polynomially many terms and rows in each round. On unrecognized or inconsistent inputs use a fair parity fallback. The [implementation](../experiments/choosing_two_public_cells_after_shared_products_cancel.py) only needs this subset of the proof space. A stronger closure can remove further sites provided its deductions are sound.

Suppose $N$ diagonal positions remain. Pick distinct $`a,b`$ uniformly from them and return
```math
                     X_a+X_b+D_a X_b .                         \qquad (1)
```
The table reads just the name underlying $`D_a`$ and $`X_b`$, with the appropriate polarity. On the actual pair the output changes by $`D_a+D_b+D_aD_b`$. This is the OR of the two changes even if the cell polarities are reversed. At exact distance $`2k`$ the success probability is
```math
                  1-\frac{\binom{N-2k}{2}}{\binom N2}.       \qquad (2)
```
Modulo reduction of a fixed number of fair bits, the bit length of the pair count plus twice the bit length of the arity, loses at most inverse squared arity. Evaluating the chosen function uses no witness other than the argument on which it is requested. The reader does not need the number of changes, a partition, or either word.

## The set of active indices can be certified

Use blocks of $M$ consecutive indices aligned at multiples of $M$, with $M$ a power of two. Number the indices from zero prior to shuffling. Prescribe a block for each step. For every high index bit require the **sum of its share polynomials** to be a constant polynomial giving the corresponding block bit. Each polynomial still has all its coefficients and all the field gates. Allow arbitrary low index bits. Let $`N_0`$ be the union size of the prescribed blocks.

At stability in the closure, any linear combination of the product equations that becomes affine under the parametrization is the zero affine polynomial there. Consider the Horner evaluations of the shares at the **same** field address. For each bit of each suffix, add the corresponding products in the field multiplier over all these shares. The XOR equations express the sum of the next suffixes by these products and the coefficient sum. If the previous suffix sum is zero, the product part vanishes identically because every share uses the same address and field multiplication is bilinear. Thus the new sum equals the coefficient sum on the current affine space. Starting at the leading constants proves this at each stage, ending with the required high bit. Intermediate values of individual shares can remain undetermined.

In the [protected equality test](../experiments/one_public_walk_for_all_constant_correction_sizes.py), summing the multiplication outputs cancels every cross pad twice. The residual is the product of the sums of the two input share vectors. When a high bit disagrees with the tested index, its signed comparison sum is zero. At that stage, or already at the initial share vector, the accumulated product has zero sum. It stays zero through every following stage. As before this is an affine consequence at each step because the product with a known zero vanishes on the parametrization. The indicator wire is the XOR of these shares. Multiplication by the enable bit preserves zero. The stored diagonal change is precisely the sum of these flips, after cancellation of the common initial bit.

Consequently $`2k\le N\le N_0`$. This conclusion uses the actual late equations. It does not require the address rank itself to drop. It also specifies why the reader can safely ignore the apparent large alphabet on this family.

## An even number of changes per block

For sufficiently large $k$ put
```math
          M=2^{\lfloor\log_2 k\rfloor-3},\qquad
          g=\left\lfloor\frac{9k}{2M}\right\rfloor,\qquad N_0=gM .
```
Use the first $g$ blocks. Split $k$ into $g$ parts differing by at most one. Give block $j$ twice its part in steps, denoted by $`r_j`$. All counts are even. Here $`36\le g\le71`$ and
```math
    \frac49\le \frac{2k}{N_0}\le\frac{16}{35},\qquad
    \left|\frac{r_j}{M}-\frac{2k}{N_0}\right|\le \frac{2}{M}.
```
We have room since $`N_0\le 9k/2\le d`$. Formula (2) is at least $`1-(5/9)^2=56/81`$ before the clock loss. The same proof gives any fixed constant below $`3/4`$ by choosing a fixed rational $`a\gt4`$ sufficiently close to four in place of $`9/2`$ and making the dyadic block size a sufficiently small fixed fraction of $k$ so that $`a-M/k\gt4`$ by a fixed margin.

Now draw the low index shares, the pads and the initial latent polynomials independently uniformly. For a prescribed high bit choose every share polynomial but one independently uniformly and set the remaining one by the required sum. Use the full-limits schedule with a fixed selector polynomial. At each address sample the resulting list of indices. In the mathematical comparison only, score with weight
```math
            W=\frac{\mathbf 1_E}{p},\qquad
            p=\prod_{j=1}^{g}\frac{(M)_{r_j}}{M^{r_j}},
```
where $E$ is the event that all indices are distinct and $`(M)_r`$ is a falling factorial. The notation for sampling means the law over printed coefficients. There is no late resampling by the reader. We have $`p\ge 2^{-2k}`$ since every factor in the sequential draw is at least one half for large enough $k$. Weight is zero on every shorter displacement, including the dormant cases. Its maximum is polynomial in $m$. Given $E$ the change $Z$ is an independent uniform $`r_j`$-subset within each block, and is zero outside. The initial latent vector $v$ is uniform and independent. A fraction $`\zeta=2^{1-d}`$ of these draws violate the nonzero endpoint requirement.

### Ordinary parity on this law

In fact take any Boolean sign $f$ of one latent endpoint. An ordinary parity on the entire print pulls back to such a function in the sign product. Common positions cancel. The array cells used on the two endpoints are the same functions of their respective latent words, including after a signed permutation. This also covers any correction using array cells alone.

For a single block denote the normalized eigenvalues at test weight $i$ by
```math
     y_i=\binom Mr^{-1}\sum_{j=0}^r(-1)^j\binom ij\binom{M-i}{r-j}.
```
Here $r$ is the change count in that block. Let $`\mu`$ be the largest magnitude of a **negative** eigenvalue over the blocks, or zero if none. With normalized Fourier coefficients,
```math
 \mathbb E[f(v)f(v+Z)\mid E]
  =\sum_S\widehat f(S)^2 \prod_j y^{(j)}_{|S\cap B_j|}
  \ \ge\ -\mu ,                                               \qquad (3)
```
where $`B_j`$ is block $j$. Indeed every factor has magnitude at most one, and the Fourier weights sum to one. This estimate on the ideal law is exact for a parity in a single block. With a known block chart, a uniformly permuted mask of its minimizing weight has the same score on every displacement of the specified block weights.

[Alon and Sudakov, *MAX CUT and the smallest eigenvalue*, pp. 5–6](https://www.cs.tau.ac.il/~nogaa/PDFS/cut.pdf#page=5) give the spectral method, character eigenvalues and recurrence. Their Proposition 2.2 treats relative distance above one half. Our distances are strictly below one half. The following bound is enough and keeps the constants explicit.

For $`c=1-2r/M`$, we have $`y_0=1`$, $`y_1=c`$, $`y_{M-i}=y_i`$ by evenness, and
```math
   y_{i+1}=c y_i+\frac{i}{M-i}(c y_i-y_{i-1}),\qquad 1\le i\lt M .
```
This follows by flipping one uniformly random test position. In the displayed construction $`2/25\le c\le1/8`$ eventually. Until $`b=\lfloor M/1000\rfloor`$ the ratio $`y_{i+1}/y_i`$ stays in $`[1/25,1/8]`$ since $`i/(M-i)\le1/999`$. Thus $`y_b,y_{b+1}`$ are positive and at most $`8^{-b}`$. Consider the energy
```math
      H(x,y)=x^2+y^2-2cxy=(x-cy)^2+(1-c^2)y^2.
```
Updating one step multiplies the first square by $`(i/(M-i))^2`$ and keeps the other term, writing the energy of the new pair in reverse order. It cannot increase up to the midpoint. The energy starting at $b$ is at most $`2\cdot8^{-2b}`$. Hence
```math
                 \mu\le2\cdot8^{-b}=2^{-\Omega(k)}.            \qquad (4)
```
For the parameters approaching the three-quarter limit, $c$ stays in some fixed interval $`[a_0,a_1]\subset(0,1)`$. Use the barrier $`[a_0/2,a_1]`$ with a small enough fixed initial fraction to keep $`i/(M-i)\le a_0^2/4`$. The same proof gives exponential decay.

### Two arbitrary table positions

Two varying cells are already covered by (3). Two common cells have no effect. For one varying cell $A$ and one common position, let $U$ be the sign product of the underlying ordinary parity and $T$ that of the cell $A$. The corrected sign product $S$ satisfies
```math
                2S\ge U+UT+T-1.                             \qquad (5)
```
For $`T=1`$ the table has identical arguments, and for $`T=-1`$ its contribution is bounded by the worst sign. The three terms $U$, $`UT`$ and $T$ are ordinary sign products. Thus success is at most $`3/4+3\mu/4`$ before the negligible legality adjustment. This bound even allows the common position to know the whole displacement and the initial word. It gives a limiting three-quarter ceiling as both the block proportions and the reader are varied within the indicated regime. This use of (5) requires neither independence of gate values nor simulation of a private probe.

## From the calculation to one chosen print

Take the [single guarded core and independent source rows](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#keeping-every-address-after-affine-and-quadratic-filtering). At the unique source the guard, private core variables and all markers vanish. With the guard one, vary the markers to impose any address, hold the old word fixed, evaluate the gates and take either reading. As proved there, setting the private variables to zero satisfies every affine and quadratic line in the proof space through degree $`\Omega(m)`$. This includes lines using late positions. Some original clauses can fail. We use exactly these **formal candidates** for the simultaneous comparison.

Here is why observing all the printed coefficients before choosing the cut does not invalidate the calculation. For the moment comparison one only needs (3), since (5) is pointwise. The number of ordinary array parities is $`2^{d(d+1)/2}`$. One can include every table on at most two array positions for a further polynomial factor. The scores of any one such array test are functions of the final polynomial values at each address. For any $`K`$ different addresses these evaluations are independent, including the high shares generated by the prescribed linear relation at each address. This is interpolation for the independent polynomials followed by a separate operation at each address. No gate intermediates enter these score averages.

On a fixed set of $`2^u`$ addresses take the [even moment](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#uniformity-after-the-clauses-have-been-read) of order $`2k^4\le K`$, with the score bound $`1/p\le m^2`$ and tolerance $`\tau=k^3m^2 2^{-u/2}`$. With error probability $`\exp(-\Omega(k^4\log k))`$, after the union over these tests, all their $W$-weighted sign averages are at least $`-\mu-\tau`$. The average weight differs from one by at most $`\tau`$. Its legal part differs from $`1-\zeta`$ by at most $`\tau`$. Equation (5) now applies to the realized print, with the extra constant in that equation multiplied by the measured weight. It applies simultaneously to **all** mixed tables, including ones using a late intermediate value.

First take $`u=d`$. The good event meets the event of an actual legal full-distance pair because the latter has probability $`p(1-\zeta)`$. On such a single print, normalize $W$ on the legal formal readings with positive weight. Every distribution of ordinary cuts has success at most $`(1+\mu)/2+O(\tau+\zeta)`$ on at least one candidate. With two table positions the corresponding upper bound is $`3(1+\mu)/4+O(\tau+\zeta)`$. All the candidates tested here have exactly $`2k`$ changes and nonzero endpoints, and pass the stated proof filters. On those readings (1) has the promised lower bound as well. Indeed a control actually changing on such a pair cannot have been proved zero in the affine closure. This proves the simultaneous distinction on **the same** signed print.

## Uniform computation on the actual words

Take either of the following thresholds $T$.

* For all ordinary parities and for any additional unary correction, take $`T=(1+\mu)/2`$.
* For two-position corrections take $`T=3(1+\mu)/4`$.

Suppose a uniform randomized polynomial-clock reader has success at least $`T+m^{-c_0}`$ on every sufficiently large promised print for some fixed $`c_0\gt0`$. It suffices that it work on the specified block family with full projected address rank under the preceding affine and quadratic filters. **Then $`\mathrm{NP}=\mathrm{RP}`$.** In the first case the hypothesis follows even from success two thirds. In the second, any fixed improvement over three quarters suffices. These implications do not assert an unconditional lower bound for algorithms solving the true input.

We give the accounting for the [one-row transfer](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#the-cost-on-an-actual-two-word-input). Start with an arbitrary old proper unique instance, pad using pins to $`m/2`$ old positions, and add the one guarded core as there. Independent random cores are good with the probability proved in that construction. They need not be recognized. Every final proposed old witness must pass the original formula. Take $`u=\lceil Ck\rceil`$ with $C$ fixed large enough that $`\tau=o(m^{-c_0})`$. Keep all the markers. Only the first $u$ address rows use the old names, with independent uniform affine contributions in every summand. Thus at the actual word the suffix vanishes. A formal reading can still have any address.

Score by $W$ times the indicator of a split, zero if the step event fails. The genuine expected score is at least
```math
                  (1-\zeta)(T+m^{-c_0}).
```
This follows for each good core since $E$ has probability $p$ independently of the fixed input address. Even on a dormant or malformed draw run the same capped reader, substituting a legal cut for malformed outputs. Off-promise behavior on an illegal endpoint contributes a nonnegative score. In particular we never have to test whether the actual print has full distance.

For scoring only, replace one old affine answer per low address bit by an independent fair bit. For each possible correction support use a chain disjoint from the support, including all of its private copies. Recompute the partial XORs, later gates, weight and pair on these values. The final synthetic address is uniform on the set of $`2^u`$ with zero suffix. For each fixed support the joint test satisfies the preceding moment bound. In the mixed case (5) holds for every resulting setting of the common wire, so even the particular reservation in the chain cannot affect the bound. The chosen support can depend on the entire input. Hence the synthetic expected score is at most
```math
                  T+O(\tau)+m^2\exp(-\Omega(k^4\log k)).
```

Divide the gap by $`m^2`$, partition by the selected support without conditioning and telescope across the $u$ replacements. There are polynomially many supports and steps. Some comparison has inverse polynomial absolute gap. As in the cited transfer, freeze the other rows, coefficients and earlier substitute coins, retaining a signed inverse polynomial gap on an inverse polynomial fraction of freezes. Guess the $u$ address offsets and the at most two early readings with the challenge contribution removed. The challenged chain has no selected private position. A selected partial sum is the guessed offset plus the challenged answer if it has entered the sum. Every other needed reading can be generated from the address, guesses and the public coefficients. Varying the challenge changes the print, so call the reader on the recompiled print and score **both** proposed values of that row with its same chosen cut and tape. Their difference divided by two, using zero for a support mismatch, has inverse polynomial correlation in one orientation with the old affine answer.

Use the bounded evaluation conversion if needed and [Goldreich–Levin recovery with verification](two-public-words-with-a-local-correction-to-the-cut.md). The subsets of the logarithmically many shift signs, all offsets, both orientations and independent repeated freezes cost polynomial time. The weight and threshold are rational with polynomial bit length. Uniqueness isolation and verification give the claimed one-sided consequence and hence the earlier signed public reader under that assumption. The construction (1) itself only supplies the two-position choice for the indicated class of inputs. It does not reach the second threshold and cannot supply the ordinary-parity hypothesis.

## Checks and scope

* [Signed public reader](../experiments/choosing_two_public_cells_after_shared_products_cancel.py) and [raw replay](../experiments/testing_a_double_hit_on_the_two_signed_public_words.py), `7f7ebaec3`. Each reduced control has 62,994 positions and 263,256 reordered proper clauses. It uses eight latent positions, two steps, two coefficients on the secret shares and one on the pads. The four high positions disappear after the successive affine ranks 54,114, 60,249, 62,268, 62,481 and 62,933. Exactly five of six choices split on both live tests, none on the dormant test. Vary one high bit instead of making it constant. Six positions remain on that print, two of the original four having also been removed. An old choice rule succeeds on three of six, rereading gives nine of fifteen. Keeping the width fixed does not justify keeping a stale list.
* [Exact spectral calculations](../experiments/double_hits_against_the_best_parity_at_exact_distance.py), `03f495fdb`. Two even blocks on ten sites give 90 changes, all 1,024 plain characters and maximum negative magnitude $`1/3`$. Moving a single step between blocks keeps four changes but makes the block parity perfect. The 4,096 small truth comparisons include all tables on one changing bit and one common bit. For $`k=32768`$ the block model gives ordinary excess at most $`2^{-67}`$ and (2) at the full union gives $`183500/265419`$. The large runs compute the exact integer spectrum before any field expansion.
* [EvenAnnulus.annulus](../lean/WhenThePublicDiagonalChangesInEveryBlock.lean), `5a90020ef`, Lean 4.19, trust zero, assumes the recurrence and the indicated bounds on its coefficients. Apply it through the midpoint with $`s=b`$ and $`a_i=(i+1)/(M-i-1)`$, using reflection for the remaining indices. The proof uses `propext`, `Classical.choice` and `Quot.sound`. The physical closure, law, selection and search arguments are handwritten.

All these checks passed on clean signed archives.

```sh
python3 -B experiments/testing_a_double_hit_on_the_two_signed_public_words.py
python3 -B experiments/double_hits_against_the_best_parity_at_exact_distance.py
src="$PWD/lean/WhenThePublicDiagonalChangesInEveryBlock.lean"
(cd ../math && lake env lean --trust=0 -DwarningAsError=true "$src")
```

No class conclusion follows from the proved reader alone. The general question requires the gain on all two-word inputs, including layouts for which no change control or small set of surviving diagonal positions has been found. Priority remains open.
