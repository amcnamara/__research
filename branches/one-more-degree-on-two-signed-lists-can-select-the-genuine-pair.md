# One more degree on two signed lists can select the genuine pair

**BIAS, r1875.** There are [old inputs to the public construction](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) on which the transition in binary degree is exact. Both sides concern the **genuine** pair. The input contains all the signed clauses, aliases and auxiliary gates. There is no extra string carrying an activation pattern, layout, polynomial or word.

Use $`c=1`$, $`m=2^k`$ and any fixed correction size $h$. The old formula here has collections of pins in two lists, each of width $`w=k-5\log_2 k-O_h(1)`$.

* For each fixed layout, signing, measurement coefficients, late data and reader tape, allow the entire output to depend on the varying pin signs through up to $`26k`$ arbitrary binary polynomials of degree **below** $w$. The same lower bound allows adaptive questions of that degree, up to this length. The remaining logic and all other input dependence can be arbitrary. Such a reader cannot achieve the sufficient larger constant in the [genuine-pair criterion](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) on every sufficiently large member even of this subclass. The obstruction also holds if each binary output digit individually has degree below $w$, without counting the digits.
* At degree **equal** to $w$, one binary answer suffices for an inverse-polynomial matched advantage. Just $`O(\log k)`$ answers suffice for absolute advantage $`\Omega(k/m)`$. With $`26k`$ answers a parity separates with certainty. The algorithms are uniform. Only the choice of a linear question in the first test and the final sampling need coins. In particular the measurement labels do not have to be supplied even for the one-answer test.

These are degree statements about the dependence of the **reported cut** on the pin signs for fixed other data. An answer is an intermediate bit computed entirely by the reader. In the upper bounds the data determining which polynomials and which subsequent Boolean map to use are obtainable without reading the varying pin polarities. All computations are charged. Direct full verification can use high degree. The one-degree transition does not cover arbitrary old formulas or imply a class separation.

## The pin family

Fix a sufficiently large integer constant $C$ and take
```math
 u=\left\lfloor \frac m{4k^4}\right\rfloor,\qquad
 w=\lfloor k-5\log_2 k-C\rfloor .
```
The constant may depend on $h$ and the desired fixed polynomial precision. In each of $u$ disjoint blocks put one center $Y$ and two lists of $w$ pinned leaves. Each leaf implies one sign of $Y$, the first list implying zero and the second one. Exactly one list has a nonempty set of ones. Thus each block has a unique solution. In the lower bound draw the side independently and fairly, and its active list uniformly from the nonzero binary vectors.

Use full proper padding with spare names outside these blocks, for instance three extra pinned names. No block name appears on an unrelated padded scope. There is room in $`\lfloor m/k^3\rfloor`$ old names. Pin the unused ones. Use the original contradiction, markers, full affine measurement chains, powers, late selector and array. Use dedicated padding away from all the old block names throughout. Each leaf and center outside its block is used only through linear gates or equality copies. In particular a zero coefficient still pays for its prefix. Clause and literal permutations and physical complements are arbitrary. For a lower-bound comparison fix them independently of the pin pattern, with fixed physical slots for the pin signs. Every such pattern is an actual unique old input.

## The rank calculation

[Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, version 2, pages 3–5](https://arxiv.org/pdf/2609.28839v2#page=4) use separate bases on the two halves of Majority, then remove basis elements on an agreement set. That proof suggested using one distinguished pair in the local basis here. Their Majority estimate itself does not apply. On our domain even a single first-list coordinate can vanish on one entire side.

Consider one block with signed bits restored to their logical polarities. Its set of control settings $D$ consists of two punctured cubes with disjoint coordinates, the inactive side equal to zero. Put $`h_1={\bf1}_{\text{second side}}`$. On $D$ take the following basis over the binary field, with the indicated weights.

| Function | Weight |
|---|---|
| $1$ | $0$ |
| $`h_1`$ | $w$ |
| Each nonempty proper squarefree monomial on one of the two lists | Its degree |

On one punctured cube, the nonempty monomials including the full one form a basis by triangularity under inclusion. Their sum is the indicator of that side. Replace the two full monomials by the two indicators and then replace the first indicator by $1$. This proves the assertion. Write $`B=|D|=2(2^w-1)`$.

Multiplication respects the filtration by weight. Cross-list monomials of positive degree vanish. Replacing a full monomial never raises weight. A side indicator times a positive-degree local monomial either vanishes or leaves that monomial unchanged. In particular, the part of multiplication by $`h_1`$ that **raises** weight by exactly $w$ acts only on $1$, taking it to $`h_1`$.

On $j$ independent blocks use the product basis and total weight. Let $P$ be any binary polynomial of degree less than $w$ in their raw pin signs. Let $H$ be the XOR of the side indicators. Then
```math
 \left|\mathbb E(-1)^{P+H}\right|
 \le \left(1-\frac{1}{2^w-1}\right)^j .                              \qquad (1)
```
To see this, select the basis words whose first occurrence of a unit or an indicator is a unit. Half the words with any such occurrence qualify, so there are $`(B^j-(B-2)^j)/2`$. For each selected word multiply it by $`P+H`$. Read the coefficient obtained by changing its first available unit to the indicator. At the top weight this is one. No other selected word of the same weight can give this coefficient. A flip at a later position would leave an earlier unit. A column of lower weight cannot reach this coefficient. The columns are therefore independent. They are supported on the disagreement points. Replacing $P$ by $`1+P`$ gives the same lower bound on the agreement points. Subtraction yields (1). With no selected blocks use the trivial bound one.

[The Lean support lemma](../lean/ChargedSidesOfTwoPuncturedCubes.lean) checks the dimension step for the pivot and earlier-column hypotheses just proved. It applies to these coefficient readings in the full function space. The basis and its weight calculation are mathematical arguments.

### Nonlinear observations with a common value

The mechanism also prices the [old activation test](the-price-of-sharing-a-mask-in-a-quadratic-address-test.md). At each independent fair bit allow two arbitrary vector polynomials of degree at most $d$ in separate uniform binary seeds. Require just one common attainable output, allowing different preimages on the two sides. The observed vector is the one for the chosen side. A binary polynomial of degree at most $q$ on **all** observed vectors has correlation at most
```math
 \left(1-\frac{1}{2^{dq+1}-1}\right)^j
```
with the XOR of any $j$ of the bits, regardless of seed lengths and output widths.

Indeed use width $`w=dq+1`$. Substitute independent random linear maps of the lists into the two seeds, each plus its chosen preimage of the common output. On the nonzero list the seed is exactly uniform. The zero list gives the common value. Adding the two outputs and the common value gives the active output without a further multiplication by a side bit. Freeze the linear maps and all unused blocks, apply (1), then average. This includes fixed auxiliary data independent of the bits. Merely having large independent mask slots therefore does not defeat a low degree bound. Exposing a mask multiplying two private variables can change the degree of a clipped response, as the [shared-coefficient calculation](the-price-of-sharing-a-mask-in-a-quadratic-address-test.md#a-shared-coefficient-breaks-the-linear-test) illustrates.

## What the signed comparison charges

Write $`Y\in\mathbb F_2^u`$ for the centers and $R$ for all literal pin settings. Grant a degree bound only on $`D^u`$, including arbitrary physical complements of all the involved names. The response must have that bound across the full unconditioned procedure for fixed remaining data. In particular there is no free bit saying whether a public check passed.

Use the [reservation and second measurement calculation](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#from-reported-bits-to-the-paired-calculation), with the following changes. For clarity, let $`t=b+l=26k`$, $Z$ be the true measured value and $z$ a proposed value. For every fixed correction support reserve one untouched raw chain per measured bit. There are enough independent chains at large $k$. The reserved choice avoids every inspected internal position, terminal and copy. Set its terminal to obtain the proposed aggregate, recomputing only the downstream evaluations. This agrees with truth at $`z=Z`$ and has the substituted law at uniform $z$.

For that support and fixed table include the sign of the candidate cut, the indicator that the support and table were selected and the indicator of distinct ordered hits. The real minus substituted comparison for this term inserts
```math
 2^{-t}\sum_z\sum_{v\ne0}(-1)^{v\cdot(Z+z)}
```
around the respective evaluation at $z$. Pick a bit in $v$ and in its reserved chain vary exactly the coefficients $P$ on the $u$ centers. Keep all other measurements, late coins and layout fixed. The measured sign has a factor $`(-1)^{P\cdot Y}`$. At fixed $z$ the candidate **change** is independent of $P$ and $R$, since only the late array can differ. The inspected early values, correction, ordered-hit test and remaining measurement sign give a nuisance bounded by one and independent of $P$. It may depend arbitrarily on all the actual pins. This is where giving a full measured chain coefficient at every old site is harmless.

The dependence through the reported cut has a separate expansion.

* For individual low-degree report digits the selected support and table indicator expands in characters of those digits, with sum of absolute coefficients one. A parity on the proposed change is another such character. XOR of their underlying polynomials keeps the same degree.
* With adaptive questions, split by response transcripts. Each path indicator likewise expands into characters of fixed low-degree bits with total absolute cost one. At most $`2^{26k}`$ paths are needed, padding shorter ones. In applying Cauchy the paths and character indices are fixed first. Branches can be padded with zero questions and fixed dummy reports, so the path index set works uniformly over $P$. A report at a fixed path can still depend on $P$. Absorb its parity and the path sign in a constant term of the polynomial. If its selected support or table is wrong, use a fair random constant term instead and average at the end to give zero.

Thus one needs to bound, for arbitrary such polynomials $`f_P`$ and a common nuisance $B$,
```math
\begin{aligned}
 \left|\mathbb E_{R,P} B(R)(-1)^{P\cdot Y+f_P(R)}\right|^2
 &\le \mathbb E_{P,P',R}(-1)^{(P+P')\cdot Y+f_P(R)+f_{P'}(R)}\\[0pt]
 &\le \left(1-\frac{1}{2(2^w-1)}\right)^u .
\end{aligned}
```
This uses (1) after fixing the unused blocks and then averages a uniform difference of two independent coefficient rows. The same Cauchy step for the nonlinear observations can concatenate independent private seeds for the two responses at each slot, provided each pair of branches has a common attainable value and the nuisance depends on the old bits independently of those seeds.

There are $`2^{O_h(k)}`$ support and table encodings, modes and transcripts since the physical arity is polynomial in $m$. The signed difference in absolute value **after averaging** is bounded by
```math
 2^{O_h(k)}\exp\left(-\frac{u}{4(2^w-1)}\right).
```
By taking $C$ sufficiently large this is below any requested fixed power $`m^{-A}`$, with $C$ depending on $A$. In particular choose $`A=2`$. The [simultaneous estimate](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) gives a substituted mean sign at least $`-A_4\sqrt k/m`$ at each old source. An actual advantage $`B_0\sqrt k/m`$ on all promised draws gives mean sign at most $`-2p_* B_0\sqrt k/m+O_h(m^{-4})`$ with the same unconditional charge for promise failures. Here $`p_*\ge p_0\gt0`$ is the distinctness probability. The inequalities conflict for $`2p_0B_0>A_4+1`$. The contradiction relies on the low-degree hypothesis.

## Computing a small table of physical differences

Here is the upper direction. Use the clean syntax of the pin family. Regard a proper clause as forbidding one pattern on a three-name scope and intersect the allowed tables on each scope. Ignore coordinates that do not affect a table. A pin is a unary relation. A padded implication is a binary relation missing one pair. Use only whether a pin exists when discovering the blocks. Identify a center by its $`2w`$ implication neighbors, each pinned on one scope, with one incident implication only. Require no pin on the center, exactly $w$ edges forbidding each center value and only single-equation affine tables on the other incidents of the block names. The trigger of an edge is the leaf reading in the missing pair. It forces the center to the opposite of the forbidden center reading.

This test uses the indicated clean layouts, with each block pin and implication on its own scope. Equivalently include in the subclass the check that this test finds just the disjoint blocks. The layout can meet it for all pin settings. Use distinct padding from the block names, the first three spare pins for old padding and the usual full gate definitions with fresh outputs and no added rows. The spare pins need no implications. Copies introduce equalities only. The guard links to unpinned private names and markers. A binary prohibition from an AND gate has endpoints also occurring on its ternary clause, and array controls have no such pin stars. The old blocks are used only as linear inputs outside their defining tables. Neither shuffling nor complementation affects these tests. One can infer $w$ from the common number of neighbors and $k$ from the number $u$ of blocks, strictly increasing for all sufficiently large $k$. Equivalently try the polynomially bounded parameters with these numerical checks.

Let $v$ list **physical** block values, centers included. A leaf reading is affine in its pin sign. A center is one precisely when at least one of the $w$ triggers forcing one is active. Its OR is a binary polynomial of degree $w$. In particular any fixed linear question about $v$ costs at most that degree. The test of validity of the settings is unnecessary for choosing the cut.

Erase the block pins and implications. On the remaining print, form a homogeneous linear space of displacements. On each affine table impose its homogeneous equations. Freeze every essential position of each nonaffine table. Every displacement translates solutions to solutions. Project this linear space to the block coordinates by elimination. Let $`B_0`$ be a full row rank matrix with $`r_0`$ rows whose kernel is this projection. Put
```math
                  \eta=B_0v,\qquad r_0\le t=26k .
```

Indeed, any displacement of the block coordinates killing the $t$ total measured rows extends to a displacement in the system. Change the prefixes of the old affine chains, the partial sums forming the measurements, and their copies, by the induced displacements. Keep all other positions fixed. The aggregate outputs do not move. In the next raw affine stage on all source positions the coefficients of the internal old names are zero. There is no nonlinear gate to check on any of the moving names. This gives the rank bound regardless of the coefficients. The finite implementation also freezes affine tables of rank greater than one when disjoint from these changes.

Use one fixed linear right inverse of $`B_0`$ and enumerate the at most $`2^{r_0}\le m^{26}`$ settings, replacing the erased clauses by pins to that representative. The representative need not be possible under the original local signs. All remaining gates still compute on this assignment. For each key compute the physical difference $`\Delta_\eta`$ of the two words using only this altered instance. The genuine difference at $v$ is exactly $`\Delta_{B_0v}`$, since a translation of the erased instance from the representative to $v$ takes both words to valid ones, preserving their difference.

Here are the details for computing the pair. On the altered formula try the literal of guard zero, enumerating all literals if necessary. This pins all contradiction variables and all markers. Aliases and any extra pins propagate, and closing the tables under restriction evaluates the unique gates in order. The nonzero diagonal change guarantees a varying cell at every representative. With the controls fixed, cells of zero change are fixed and every pair of cells of change one has a prescribed relative bit by the [array rules](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions). Try a remaining cell in both orientations and close the tables again. Require two full, different assignments passing every retained clause and all representative pins. There are only two since the guard is forced by the contradiction. Even if a latent endpoint is zero, nonzero change suffices for this step. No test of the hidden hypothesis on the endpoints is needed.

## Three ways to use the table

Asking all $`r_0\le 26k`$ bits suffices. Read any one physical position where the corresponding difference is one. The table is built before using any of the actual pin signs.

### One bit, with the matched comparison

Take a uniform proposed key $`\xi`$ and a uniform linear functional $`\alpha`$ on the keys. Use the one bit $`\alpha\eta`$. Draw a uniform physical parity $a$ subject to
```math
              a\cdot\Delta_\xi=1+\alpha(\eta+\xi).
```
Adjusting any one differing position of an initially uniform mask does this. For any nonzero physical difference $`\Delta`$, the mean of $`(-1)^{a\cdot\Delta}`$ is
```math
           -2^{-r_0}\,{\bf1}[\Delta=\Delta_\eta].
```
Indeed two different nonzero vectors are independent over the binary field. At a matching vector the random functional cancels the mean for every wrong key. Thus repeated vectors in the table do not hurt. Every fixed-tape report uses only one bit of degree $w$.

For the matched comparison use this rule with probability $`2^{r_0-t}`$, otherwise a uniform mask. This fixes the coefficient at $`-2^{-t}`$ regardless of rank. On all promised inputs the absolute excess is $`2^{-t-1}`$. In the [unconditional signed experiments](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), multiply the sign by the indicator of distinct hits and subtract the true mean from the substituted mean. The result is at least
```math
                 2^{-t}\big(p_* - 2^{-b}-o(1)\big).
```
In fact the true difference is always the table entry. A matching substituted difference has identical diagonal group sums and hence **the same root**, which happens with probability $`2^{-b}`$. This is a necessary condition even when many suffixes have the same change. These arguments need the nonzero, distinct high vectors, but require neither distinct low labels nor nonzero latent endpoints. The probability of failing the high condition is $`O(m^{-4})`$ by the [generator estimate](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). This is too large to debit at unit cost in this comparison. Instead, abort to a uniform parity if any representative fails to give two distinct solutions. Even on bad high matrices, whenever the reader does continue, the same averaging identity holds on **every nonzero difference** for its computed list, regardless of the meaning of the keys. After thinning the absolute sign expectation is at most $`2^{-t}`$. At zero difference the ordered-hit indicator vanishes since distinct hits on the diagonal would give nonzero change. Thus bad draws cost only $`O(2^{-t}m^{-4})`$ here. Distinctness contributes the original constant $`p_*`$ in the true term. This small signed excess is below the absolute scale in the question.

### A few bits and larger absolute advantage

It is possible to tell the reader much less than all the key and nevertheless beat any constant at the prescribed scale on the two-list subclass. Compute the diagonal positions and the [span of differences within each root](one-public-parity-law-with-equal-gain-at-every-legal-address.md#which-grouping-is-visible), pooled over roots. Do this on a copy with a canonical legal setting of the block pins, determined from the edges alone. This still gives a valid unique old source. The incidence and formal-address computations work even if the new genuine address would miss the endpoint or distance tests. In particular the formal guard-one readings still realize every address. Write $U$ for the span, and $`V(\eta)`$ for the projection of the diagonal part of $`\Delta_\eta`$ modulo $U$.

No knowledge of the true groups is required. Their parity sums vanish on $U$ and take the prescribed values $`J_z`$ on all changes with root $z$. Consequently the projected vectors are nonzero, there is one distinct vector per attained root, and no three distinct root vectors sum to zero. This last conclusion also holds among **all** the formal roots, including those outside the representative table.

On linear representatives the root is affine in the key. It agrees with the true root at the genuine key since equality of the physical differences implies equality of the roots. Obtain the kernel of the linear part from the table as
```math
             \{\eta:V(\eta)=V(0)\}.
```
Take the quotient by this kernel, of dimension $`b'\le b`$. Use
```math
                    j=\min(b',\lceil 2\log_2 k\rceil)
```
independent linear bits on that quotient, applied to the true key. This selects a bin of $`N=2^{b'-j}`$ distinct projected vectors. It includes the true one. All questions still have degree at most $w$.

Use the [square density](using-products-hidden-in-the-signed-address-before-choosing-a-parity.md#two-choices-on-these-clauses) on that bin only. For a dual mask $a$ on the diagonal quotient use weights
```math
              \left(R-\sum_{v\text{ in bin}}(-1)^{a\cdot v}\right)^2 ,
```
where $R$ is the smallest power of two at least $`\sqrt N`$. Mean weight is $`R^2+N`$. Its Fourier coefficient at any listed vector is $`-2R`$. It vanishes at every other formal root vector, by nonvanishing and absence of triangles. To sample in bounded time, expand the square in characters. Each mask prefix has an integer mass found by summing only characters supported on that prefix and multiplying by the number of completions. Choose an integer using the next power of two covering the total mass. On overflow use a uniform mask. Otherwise descend by prefix masses. Lift the result by the dual of the projection to the physical diagonal. This costs polynomially many operations on polynomial length integers, since the expansion has at most $`(1+N)^2`$ terms and $`N\le m^2`$. It never lists all masks.

Thus the true excess is at least
```math
             \frac{R}{2(R^2+N)}=\Omega(1/\sqrt N)=\Omega(k/m).
```
Here $`N\le\max(1,m^2/k^2)`$. A uniform independent root falls in the bin with probability $`N/2^b`$ and gives zero excess outside. In the signed experiments distinctness can only reduce the substituted gain, whereas on true draws it charges the constant $`p_*`$ against a uniform lower bound. For instance the substituted excess is at most $`\sqrt N/2^b=O(1/(km))`$ before adding the $`O(m^{-4})`$ high-condition failure charged at unit cost in this larger comparison. No larger constant for arbitrary unique inputs follows.

All procedures can use polynomial clocks on malformed inputs too. Check dimensions, table sizes and the numerical bounds before allocating lists. Abort a failed reconstruction to a uniform parity. Use only the canonical or erased tables for these checks. Each trial keeps or deletes values of individual Boolean coordinates, with only polynomially many changes. The elimination, the literal and split trials, the formal projection and the sampling are uniformly polynomial in physical input length. Even the one-bit procedure pays the polynomial cost of computing its question.

## Checks on the signed input

The [degree check](../experiments/reading_the_branch_of_two_punctured_pin_lists.py) uses two blocks. At width two it tests all 512 affine polynomials and certifies ten independent columns on each side of every agreement test, out of 36 points. The largest imbalance is 16, attaining (1). At width three it checks 26 polynomials of degree at most two including constants, with 26 independent columns on each side out of 196 points.

The [signed reader](../experiments/a_short_public_key_for_the_genuine_signed_pair.py) uses reduced parameters and the full signed gate definitions. It receives 1,236,892 names and 5,118,707 clauses. It finds four centers of width three per list, 28 block positions, 48 scopes to erase and the trial guard literal $`-350763`$. Projection takes 1,045,764 affine pivots and gives five equations. All 38,416 permitted block settings are represented, between 1,195 and 1,203 per key. All 32 representatives returned two words passing every retained clause and their replacement pins. Five different split positions suffice across these keys. The true key was four, with six differing names. Solving the displacement equations changed 744 positions in each word. Both resulting words pass every **original** clause and coincide as an unordered pair with the generator's two words.

All 32 physical differences are distinct. Here the five-bit measurement therefore has full rank on the block and the uniform keys parametrize uniform substitutions. The unweighted sign means of the single random question test are $`-32/1024`$ on truth and $`-1/1024`$ on uniform substitution, giving a separation excess difference $`31/2048`$. The other test uses eight diagonal positions and eight projected vectors, with no suffix movement within a root. It asks the first linear bit of the key and uses $`R=2`$ on the selected four vectors. Over all 2,048 mask-sampling tapes, the hit counts are 1,536 on truth and 1,280 on average under substitution. These are comparisons before weighting by distinctness. The reduced input checks a finite gate computation. The growth and promise charges above use the large family.

```sh
python3 -B experiments/reading_the_branch_of_two_punctured_pin_lists.py
python3 -B experiments/a_short_public_key_for_the_genuine_signed_pair.py
D=$(pwd)
cd ../math
~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/ChargedSidesOfTwoPuncturedCubes.lean"
```

The two Python checks pass on the signed archive. Lean 4.19 checks the support lemma at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The extraction of the physical key does not estimate even one of its bits for an arbitrary unknown old assignment. That is the remaining requirement to move this construction outside the family.
