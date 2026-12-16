# The rank at which genuine SAT inputs lose their common responses

For the [whole-proof question](which-shared-gates-meet-every-accepting-proof.md), one can demand support for **many named signals at once**, including false values, even at gates outside the proof. There is a sharp transition for a fixed list of parity questions. There is also a direct test on an arbitrary signed circuit. It charges products only while their values must be kept, and gives a lower bound linear in the number of input bits. The superpolynomial bound needed for [SIZE](../OBLIGATIONS.md) is open.

## Observations after a fixed parity answer

Use $`n=8\binom v3`$ signed proper SAT permissions. A zero requires the clause. Fix positive $`\epsilon`$ and a polynomial size bound. A binary linear map $L$ is queried first, with
```math
 \mathrm{rank}(L)\le(7/8-\epsilon)n.
```

**There is one answer** on which the following holds. Even after seeing the answer, name any polynomial number of affine bits on the raw permissions. One may also use $t$ successive products of bits, each operand affine in the permissions and previous products, again with arbitrary affine names in these coordinates. If
```math
 2t+d\le c_\epsilon v/\log_2 v ,
```
for a sufficiently small positive constant also depending on the polynomial bound, there are two equally large sets, one of satisfiable and one of genuinely unsatisfiable inputs at that answer, with these properties.

1. The uniform distributions on these sets agree on the entire joint law of **any** $d$ named bits. Each chosen positive has a supporter in the other set for every such tuple. The supporter can depend on the tuple.
2. Over **every field**, the two sets have equal spans of the rows of all monomials of degree at most $d$ on the names, including the constant. Equivalently, no polynomial in this space vanishes on one set without vanishing on the other.
3. In characteristic two alone the span and support conclusions hold for $`t+d\le c'_\epsilon v`$, even allowing all affine combinations. The uniform joint probability assertion uses the smaller bound.

The answer can be fixed independently of the names. The sets can depend on them. Thus arbitrary Boolean processing of the sketch alone is allowed. No requirement of a short algorithm for choosing the sets is made.

### Applying the result to a signed proof

Include the actual signed gate names of a circuit covering the YES rows. Suppose on this answer each name is a bit in the model above, with a common bank of the charged products. Then any accepting proof on any of the selected positive rows has support, in groups of $d$ names. Indeed one may choose **any** $d$ names of the entire circuit and ask for all their values simultaneously. This uses the original values, including sharing and possible cancellations. It does not require monotonicity, dualization or replacing the original implementation.

More generally it is enough to have, on a positive row, a polynomial of degree at most $d$ nonzero there for a requested pattern of gates, vanishing on every row in the slice where the pattern fails. The span equality gives a negative row with the pattern. The polynomial, even its field, may depend on the request and the positive row. In particular this applies to a proof selected after the positive is known, with separate witnesses per gate. No statement about the gates of a hidden oracle follows from bounds on its output alone.

## Allowing ordered deductions

A useful stronger comparison is to allow arbitrarily many tests that remove decided inputs without retaining a new signal. Answer YES or NO on the **first** nonzero detector, with a common default at the end. Each detector is a polynomial of degree at most $d$ on the available names, with its own field. Its answer must be right only on rows still present. Products and detectors can be interleaved. All continuations of such a list can be read off in advance along its sole undecided path.

Neither sample can lose its first row. A nonzero event on one side occurs also on the other, by span equality. This permits tests that would be wrong on previously removed rows. A single final sign threshold of degree at most $d$ over the reals also fails. Its two mean scores agree by joint matching, impossible with strict separation on even one side. This last argument does **not** remove a sequence of sign thresholds.

### The upper bound with a table per answer

A different parity map suffices already with $`r=7n/8+v`$ questions for large $v$. There are at most $`2^r`$ satisfiable inputs. For each assignment, one permission per triple must be one. Pad this set arbitrarily to $`2^r`$ distinct vectors. By [Alon, Dietzfelbinger, Miltersen, Petrank and Tardos, Theorem 4](https://www.cs.tau.ac.il/~nogaa/PDFS/linhash13.pdf#page=3), some binary linear map into $r$ bits has at most $`M=O(r\log r)`$ of those vectors at every answer. The maximum load bound in expectation gives existence. The questions can be augmented to rank $r$ if needed.

There is one additional **fixed polynomial list of affine names** for all answers. Choose $`2n+1`$ independent linear hashes to $`b=\lceil\log_2(2M)\rceil`$ bits. For each answer and each NO there, a random hash misses the images of all YES rows there with probability at least a half, by the union bound. Thus there is a simultaneous choice with a miss for every such pair. Store per answer the occupied positive buckets of each hash. Test for a miss and return NO, otherwise YES.

Over the binary field each miss is a polynomial of degree at most $b$ in the hash outputs, by its table. Over the reals include all parities of each hash's $b$ outputs among the fixed names. There are polynomially many. Every miss is affine in those names by the character expansion of its table. The sum of misses is a **single linear nonzero detector**. The coefficients have polynomial bit cost, for instance clear the denominator $`2^b`$. This proves a leading rank fraction of $`7/8`$ for this model. The answer tables are **unrestricted advice indexed by the entire sketch**. There is no polynomial computation of these tables here.

For a self-contained upper bound at any rate strictly above $`7/8`$, a random rank-budget map with $r$ output bits sends a specified affinely independent list of $`k+1`$ vectors to the same answer with probability $`2^{-rk}`$. The number of candidate lists of positives is at most $`2^{(7n/8+v)(k+1)}`$. Taking $k$ a sufficiently large constant makes the product less than one. Then each positive list lies in an affine space of dimension less than $k$, hence is of constant size, and the same hash argument applies.

## One answer that still carries a programmable truth table

We need more than a large bucket. We construct a SAT subproblem with two groups of data bits, and an independent group setting which function of the data to compute. **Changing the programme must not change the parity answer.**

Here is the one-set version of the [safe correction argument](seven-genuine-negatives-after-a-linear-sketch-of-the-full-sat-input.md#two-disjoint-sets-of-safe-corrections). Reserve a small linear number of variables for ordinary Boolean computation. On the other $N$ variables choose a batch size $h$, a sufficiently small fixed fraction of $v$. Leave room so that
```math
 7\binom N3 \gt \mathrm{rank}(L)+6hN^2 .
```
All constants below can be accommodated by first choosing the reserved and batch fractions small enough and then the data fraction smaller again.

Freeze some data variables to true. A clause on data variables is safe as soon as it has a satisfied frozen literal. Keep independent columns of $L$ in a set $A$ of safe positions. Take a batch of $h$ unfrozen variables. For each member $p$ consider the unsafe data clauses with positive $p$ and no other batch variable. Seek a nonempty subset $`S_p`$ whose column sum belongs to the span of $A$.

If the test fails for $p$, all its considered columns extend the independence of $A$. Freeze $p$ true and add them to $A$. At most $`4(h-1)(N-2)`$ newly safe positions were skipped in this step, since any such position also uses another batch variable. If the procedure runs out of batches, finish the remaining fewer than $h$ variables without credit. At the final all-true assignment $`7\binom N3`$ positions are safe. The total number missed is at most $`6hN^2`$, contradicting the rank bound.

Thus some batch succeeds simultaneously. In each $`S_p`$ select one clause. Fix all remaining nonbatch data variables so that at least a quarter of the selected clauses have both other literals false. Uniform independent bits suffice in expectation since any already frozen literals there are false. For the retained members, requiring $`S_p`$ forces $p$ to one **under these nonbatch values**. To obtain the implication also in an arbitrary satisfying assignment, impose the nonbatch values by ordinary static unit requirements. As in the earlier construction these use two reserve variables as padding, in all four signs. Thus they never collide with $A$ or $`S_p`$. Conversely the chosen nonbatch values satisfy every correction, with any activated batch member set to one.

Use two retained members per bit and enforce that exactly one of the two is true. Pad the two binary clauses in both signs on a reserve variable. Require exactly one of the two sets $`S_p`$ according to the bit. For each set use a fixed subset of $A$ representing its column sum. Toggle those correction sets by symmetric difference for all active members. All are safe. The total syndrome of these variable requirements and corrections is zero in deletion coordinates, so the permission syndrome is constant. All varying permissions are **affine functions of the bits**. Static logic using a batch bit can always be wired through a private reserve copy, using binary equality and fresh padding.

Take an odd $m$ proportional to $v$ and encode three strings of length $m$, $`u,z,\lambda`$. Arrange the following truth condition using static clauses.

```math
 f_\lambda(u,z)=\mathrm{Maj}(u)\oplus\langle\lambda,z\rangle_2=1 .
```

There are linearly many gates. Pairwise ANDs and XORs compute the dot product. For majority reduce triples of equal-weight bits to one sum and one carry until at most two bits remain per weight, then add the two numbers and compare. Each triple reduces the bit count, and the total represented mass bounds the necessary weights. Standard Boolean gate equations of width at most three suffice. Use distinct copies at repeated operands, and pad short clauses by all signs of fresh variables. Require the result. The unit constraints and all wiring are independent of $`\lambda`$. Every assignment of the three strings extends exactly when this output is one. Distinct settings have distinct permission vectors by their disjoint batch positions.

Only now are the affine names chosen at the common answer. The raw permissions and all the raw affine parts of the named bits and product operands are affine functions of $`u,z,\lambda`$ jointly. In particular the coefficient vectors on $z$ do not depend on the value later chosen for $`\lambda`$.

## The same two samples work over all fields

Let $`\Lambda`$ be the set of coefficient vectors on $z$ just described, with zero included. For a budget $k$ write $`k\Lambda`$ for sums of $k$ members, allowing repetitions. Set $`k=2t+d`$. Choose a selector
```math
 \lambda\notin (2k)\Lambda .
```
This is possible since $`|\Lambda|^{2k}\lt2^m`$ at the indicated constant. Use the full tables with this fixed selector, partitioned by the SAT label. They have equal size, with equal numbers for every fixed $u$.

**Outside characteristic two.** Fix $u$. In a field of characteristic different from two use the characters $`\chi_a(z)=(-1)^{\langle a,z\rangle_2}`$. Every response of degree at most $d$ on the names expands in characters from $`k\Lambda`$. Indeed, fix both operands of each product in order, summing over the $`2^{2t}`$ possible transcripts. Each transcript condition is a product of $`2t`$ affine-bit indicators, since earlier products are fixed there. On that transcript the remaining names are affine bits. An affine bit over the binary cube is a linear combination of one and its signed character over the coefficient field. This proves the expansion including inconsistent transcripts, whose indicators vanish.

A polynomial supported on only one side at this $u$ is unchanged or negated by multiplication by $`\chi_\lambda`$. But the frequencies after multiplication belong to $`\lambda+k\Lambda`$, disjoint from $`k\Lambda`$. The characters are independent, since their pairwise inner sums are zero and their self sums are $`2^m`$, invertible. Therefore the polynomial vanishes throughout. This proves equality of spans by the annihilator criterion. It works separately for each $u$. Over the reals even the unnormalized sums of the response on the two sides agree, since $`\lambda`$ itself is missing. Apply this to the product of requested bit indicators or their complements to obtain joint matching.

**Characteristic two.** Instead fix $z$. A polynomial in the names of degree at most $d$ has degree at most $`d+t`$ in $u$. Eliminate products in reverse order. Multilinearize in all current Boolean values before each substitution, so replacing one product by its two affine operands costs at most one extra degree. Each of the two labels contains a full Hamming ball of radius $`\lfloor m/2\rfloor`$ about zero or one. A multilinear polynomial of degree at most that radius vanishing there is zero. Complement variables for the upper ball, then induct on subsets in the lower ball to extract each coefficient. This is the usual [algebraic immunity of odd majority, Carlet, page 366](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=366). This argument does not need a hidden frequency. For the stronger characteristic-two bound one may use any selector. Even without matching counts, the indicator of a requested tuple of $d$ names gives the support conclusion.

The two proofs certify actual distributions on a fixed set of Boolean inputs. Neither a signed pseudo-distribution nor an input whose local assignments fail to glue is used.

## A bound on retaining nonlinear signals in an arbitrary order

Here the initial parity answer is **prescribed**, so a different constant is needed. Write $`\mathbf1`$ for all permissions granted. For every affine space through $`\mathbf1`$ of codimension
```math
 r\le (1/64-\epsilon)n
```
the same conclusion holds **inside that space**, with possibly smaller constants in the budgets. This version matters for products whose operators were selected adaptively.

Here are details of the change. Write the space as $`L(\mathbf1-x)=0`$. Freeze all but $`b=\lfloor\alpha v\rfloor`$ variables at Boolean values. Let $U$ consist of the positions made safe by these values. Call a signed clause on three free variables bad if its column is not spanned by $U$. By [restoring all three literals](adaptive-parity-questions-with-a-shared-monotone-circuit-at-each-answer.md#restoring-the-three-literals), the average number of bad signed clauses is at most

```math
 \binom b3\frac{8r}{\binom{v-b+3}3}.
```

Indeed restore all three variables to make all literals true. At any resulting partial assignment there is at most one restored clause per triple. Every other restored clause was safe for a given preimage, since their triples differ. Thus the restored columns are independent, giving at most $r$ charges. The ratio of the two partial assignment counts gives the bound. Choose $`\alpha`$ small enough that $`1-64\epsilon\lt(1-\alpha)^3`$. We get positive density of triples on which all signs are spanned.

Use the [dense triple embedding](adaptive-parity-questions-with-a-shared-monotone-circuit-at-each-answer.md#using-the-available-triples-without-a-complete-subcatalogue) to place the linear-size Boolean computation above, including pins to both values for the individual data and programme bits. Each clause occurrence has its own triple, with equality paths inside the available triples. The required coefficients of the resulting deletion vector are affine in $`u,z,\lambda`$. Correct **all** these deletions, including the static clauses, using one basis of $U$. The correction vector is again affine and makes the syndrome zero. A legal assignment can take the frozen values, and the programme alone rules out the opposite label. The cost factor two in the earlier restoration argument paid for two disjoint sets of corrections preserving order. Only one is needed here.

### The charge

Consider a straight-line bank with arbitrary affine combinations over the binary field, and products of two affine combinations of earlier signals. This includes any signed circuit. An OR is the XOR of its two inputs and their product. One may also interleave the ordered nonzero detectors described above, keeping the undecided continuation. Select **one operand per retained product**. Follow the formal continuation, even if the all-ones row would have stopped. Whenever an operand is selected, fix it to its value at all ones. Every earlier product is now affine on the accumulating space, so this adds at most one affine condition. Measure the final codimension, permitting dependencies and arbitrary reuse.

* If that codimension is at most $`(1/64-\epsilon)n`$, the surviving slice in the theorem exists. Every computed signal is affine there. The field and moment guarantees apply to the entire list, including raw inputs. This gives the lower bound also on the **number** of retained products.
* Even fixing both operands of a great many products may use few conditions. Conversely, the charge is an upper certificate for the codimension needed to make these operations affine. No lower bound on the best such restriction follows just by counting products.
* The binary tests with arbitrary affine operands and detectors of constant degree may have unbounded length. For the moment and other-field conclusions bound the number of distinct affine names as in the frequency count. This does not require a polynomial bound on the number of polynomials tested on those names.

For an arbitrary circuit one can first discard gates, on the **remaining rows only**, if their value is affine in names already kept. Allow every one-sided deletion that holds on those rows. The affine expression is the continuation of the discarded gate, extended arbitrarily off those rows. This does not cause a circularity. Symbolically compute the affine conditions on the continuation, construct the SAT sample inside them, and use induction along the list. There is no first detector removing a sampled row, so every equality used in dropping a gate is valid there. In particular every **original** gate agrees there with its representative. Every YES row of the sample now has genuine negative support for every requested small group of original gate values, irrespective of how the proof branches.

### The remaining burden

This gives a concrete way to remove work from the [exact shared decision threshold](from-an-unsupported-proof-to-two-outputs-without-copying-a-gate.md). Use just the binary field with degree two detectors. One can remove every row whose quadratic evaluation vector lies outside the span of the opposite side, recompute the two spans and repeat. These simultaneous removals are also legal in sequence. The union of any pair of surviving sets with equal spans on both sides again has equal spans, so there is a largest such core. On a nonempty core every stored pair of bits takes the same set of values on both sides. In particular a product which is not already affine must see **all four pairs on each side**. If a pair is missing, the product is affine on the remaining three vertices of the square.

Superpolynomially many indispensable retained products in this test would suffice for SIZE. Conversely, a polynomial number sufficing to remove all the rows would give polynomial-size exact decision. At one stage each strict deletion lowers the sum of the two quadratic ranks. Equivalently keep just one detector at a time with a new pivot on the side it classifies. The rank at that stage is polynomial in the number of raw inputs and paid products, since all intervening affine names can be substituted. Use polynomial-size XOR networks for the remaining forms and implement the first nonzero rule by ordinary gates. This argument is nonuniform. It prices evaluating the obtained detectors, with no efficient procedure assumed for finding them. The lower bound proved here on the necessary codimension is **linear**. A general bank can exceed it.

One can also apply the test by restriction on the [linear target catalogue](one-new-permission-for-each-old-bit-behind-the-consistency-test.md). In this case count the old rank and products after substitution. The matching statements are on the actual larger inputs, since no internal names have changed. The lower bound in old input bits converts to order $`N^{2/3}`$ in target bits, and the upper lookup statement is for the old catalogue only.

## Original decision and shared-elimination controls

[One physical section](../experiments/checking_both_labels_behind_the_same_dense_parities.py) uses five majority sites, ten potential parity sites and selector mask 341. The ten additional signed correction requirements encode successive binary prefix parities in the same sketch answer. All 32,768 settings of the fifteen input sites were checked by Z3 on the 91,840-position proper catalogue. There were 16,384 true and 16,384 false. All 7,381 pairs among 122 distinct signed signal columns had identical joint counts, including the two-input nodes inside the prefix XORs. The quadratic evaluation ranks were 258 for the two classes separately and for their union. The 148 possible two-term frequencies were disjoint from their translate by 341. Fixing all ten parity sites leaves a majority on which the binary degree-two test still removes nothing and the degree-three test removes everything. The physical example is a check on a fixed section. It does not assert the large-rank bound at 42 variables.

[The shared-eliminator check](../experiments/removing_a_one_sided_response_before_charging_a_product.py) uses the prior solver's 1,024 actual SAT rows on its ten-bit promise. The sixteen extra diagnostic rows are outside this promise. The counts below apply to **binary nonzero detectors**, with free affine combinations and no final sign threshold.

* With the input bits alone the degree-one test removes nothing. The degree-two test leaves 362 positive and 214 negative inputs. The degree-three test leaves 138 and 44 after the first round, then settles everything.
* With the original signed eliminator in gate order, ignore affine aliases on the surviving rows after each stage. Both 99,669-gate versions used 72 stored products along that order for the degree-one test. For degree two, four products suffice, at gate labels 28488, 31186, 31432 and 34480.
* With freedom to choose the factors the exact degree-two cost is **two products**. One product of independent affine forms is determined, modulo old affine combinations, by the plane spanned by their linear parts. Constants and a basis change only add an affine term, and dependent parts give an affine function. All $`1023\cdot1022/6=174251`$ planes were tested after the initial deletions. No single plane leaves fewer than 304 rows. Earlier deletions cannot help more than saturating after the product is given, since the old detectors are still available.
* Number the ten bits from zero, least significant first. The two products
```math
 x_0(x_3+x_5),\qquad x_0(x_1+x_4)
```
give an ordered list of 40 detectors which was replayed on every row. They share the same control. Fixing $`x_0`$ either way makes even the raw quadratic tests sufficient. The answer itself has binary degree nine, so the ordered use of detectors matters. A single quadratic polynomial with those two products has degree at most four in the input bits.

[Lean](../lean/TheTwoSidesOfAHiddenParity.lean) verifies the coefficient extraction on a small Hamming ball and the one-sided vanishing implication from orthogonality and the shifted correlations. The programme placement, simultaneous application to the fields, rank counts and the upper detector construction are handwritten. A clean archive of `510c24c39` passed the Lean checks with `--trust=0 -DwarningAsError=true` on 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. Both Python checks ran from the same archive with Z3.

The prior comparisons were the two-set SAT correction and restoration bounds, majority immunity, bounded indistinguishability and binary linear hashing. The last of these is why the upper bound needs only about the logarithm of the number of positives, with polynomial list size at every answer. No priority claim is made for the underlying tools or for the combination. The new restriction on the unresolved computation is that it must preserve a long sequence of genuinely nonlinear operations **even after** all available quadratic one-sided responses are used. This does not rule out polynomial-size banks.
