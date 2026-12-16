# Using products hidden in the signed address before choosing a parity

December 16, 2026. Family 947, BIAS, r1871. This is a direct operation on the [full address circuit](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions). **An actual table on three names can matter even when its output has no new affine equation.** Use that table before expanding the diagonal difference. A signed three-variable table need not be labelled as a gate. The reader receives the arity and all proper clauses, with arbitrary orders, variable permutation and changes of polarity.

There are two outputs of interest. A deterministic procedure finds a perfect diagonal parity whenever one works on the table expansion specified below. Another computes a certified reduction in the number of diagonal changes and samples a parity with inverse polynomial advantage whenever the reduced number of free directions is logarithmic within its chosen clock. These are special cases of a corrected parity with an empty nonlinear support. The procedures may be composed. They do not require an actual satisfying assignment, a successful dummy, the true distance, or names for the product inputs.

## Which tables can be used

Use the [incidence and component algorithm](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#reading-the-boundary-from-the-signed-clauses). It gives all $d$ loop names, the exterior and the address inputs of the late gates. There are $`m=2^k`$ source names and $`d=2^{\lceil\log_2 k^2\rceil}`$. The exterior includes the source, the early XORs and the address, including their copies. Compute the exterior affine relaxation from its local scopes. Elimination writes each exterior name as a linear form in free seed bits, plus a constant. Denote a form up to complementation by its linear part. Two names with that same part differ at most by a known complement on every feasible exterior.

On the exterior, resolve every pair differing only in one sign to obtain binary exclusions. On each scope of three names and for each proposed output use the original rows on that scope and all these binary exclusions **involving the proposed output**. If the remaining four rows give one output per input pair and their four outputs have odd sum, record this truth table. It is a genuine quadratic Boolean function since its quadratic coefficient is the sum of its table entries. An extra restriction on just the two inputs can delete a row of a valid table, so we deliberately leave such binary restrictions out of this test. Every recorded equation holds on all true assignments. The usual AND encoding works by one ternary and the two padded implications. The procedure also allows complementing any of its three literals.

For each nonconstant linear part with a recorded output keep a single table, adjusting its output by the offset of that name. Apply a table to an address input with the same part, adjusting the offset back. Recursively do this on both of the table's inputs, if desired. At the remaining leaves use their original affine forms, with common seed variables. Truncate at a publicly fixed height $H$, even on cycles. The resulting map $A$ takes free binary inputs to assignments of the address positions. Its degree is at most $`2^H`$. The true address occurs in this image, since every step of substitution preserves it at the true seed. Completeness of the table discovery is unnecessary.

Use just a basis of pivot columns of the matrix of linear parts of the leaves as free directions. This preserves the entire range of leaf readings. There are at most $`r\le 2^H d`$ directions. This argument does not require the recursively obtained address to be legal at arbitrary seeds. In particular different truncation heights need not give nested sets.

Pin these address positions, setting the other exterior positions arbitrarily, and keep only clauses not entirely in the exterior. Outside the address itself the only exterior names occurring in this body are padding positions used in complete sign pairs. Their values do not matter. By [late propagation](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md#obtaining-the-list-from-the-formula-alone), unit propagation and at most one binary branch give the two readings, repeating a singleton. Use just the XOR $Z$ of the diagonal bits of these readings, in the recovered physical order. An unknown polarity cancels. At the true address $Z$ is nonzero.

## Two choices on these clauses

Write $`D_0=6\log_2 d\,(\mathrm{bitlength}(2d^3)+1)`$. The [position degree bound](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#testing-every-correction-on-a-small-section) applies, since the growing layout has $`K=2k^5\le2d^3`$. Each bit of $Z$ as a function of the seed directions has degree at most $`D'=2^H D_0`$. Take
```math
           H\le\left\lceil\log_2(2(\log_2 d+2))\right\rceil .
```
Thus $`r=O(k^2\log k)`$ and $`D'=O(\log^3 k)`$. Querying every seed of weight at most $`2D'`$ still costs $`2^{O(\log^4 k)}`$ propagations, polynomial in $m$. Each step has a bounded clock. The implementations decline an unreasonably large $d$ as a function of supplied arity, truncate expansions, and can return a fair parity when no certificate is obtained.

**Perfect test.** On the nonzero sampled values impose $`a\cdot Z=1`$ over the binary field, with unknown mask $a$. A solution works on **every** active address in the image. Indeed the polynomials
```math
                      Z_i(1+a\cdot Z)
```
have degree at most $`2D'`$ and vanish on all these low-weight seeds, hence identically by binary subset inversion. Zero values impose no equation. Conversely any mask working throughout passes the particular samples. Use the solved parity on the physical loop names. The equality test uses only the low-weight samples and does not count the number of possible answers.

**List and sample.** The implemented list version uses just one layer. Expand $Z$ in binary monomials by the same subset inversion and use the [additive translation test](first-disagreement-of-translated-public-polynomials.md#what-is-available-on-a-printed-pair) to compute all its periods. In the specialized code the discrepancy at a candidate shift is obtained by expanding only submonomials of each term, at most $`2^{D'}`$ apiece. Elimination on the period space gives a complementary subspace of dimension $b$. If $`2^b\le n^c`$ for the chosen constant $c$ and printed arity $n$, evaluate the polynomial on that subspace. Let $S$ be the resulting set of distinct **nonzero** differences. Exactly the same set would be obtained by using every original seed of the table expansion. If it is empty the true pair cannot be legal.

Here an arbitrary set of nonzero vectors is possible, so the earlier [chord-specific triangle count](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md#which-candidate-directions-admit-the-gain) would be insufficient. Let
```math
 \begin{aligned}
   N&=|S|,\qquad
   M=\max_{z\in S}|\{(x,y)\in S^2:x+y=z\}|,\\[0pt]
   q&=\lceil\sqrt N\rceil+M,\qquad
   W(a)=\left(q-\sum_{z\in S}(-1)^{a\cdot z}\right)^2 .
 \end{aligned}
```
The constant Fourier coefficient is $`q^2+N`$. At any $z$ in $S$ the coefficient is at most $`-2q+M\le-q`$. Use the [integer prefix sampler](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md#bounded-sampling-on-the-actual-positions) with uniform fallback. Its accepting fraction is at least one half. On **each** such $z$ the separation excess is at least
```math
                   \frac{q}{4(q^2+N)}\ge\frac{1}{8q}.
```
This takes only polynomial time and fair bits. The excess is therefore always inverse polynomial in this branch, and at least $`1/(8\lceil\sqrt N\rceil)`$ if the list contains no triple summing to zero. A change **outside** this list can have positive sign mean. Soundness of the substitutions matters.

## Signed controls

[The one-layer reader](../experiments/removing_hidden_products_and_periods_of_the_public_diagonal.py) and [the altered gate](../experiments/a_changed_product_in_a_public_diagonal_address.py) are signed at `521bc148e`. The reduced instance has 21,924 names and 91,691 proper clauses. Its four address bits are products forming a two by two matrix. Signs and both orders are scrambled. The reader saw the four diagonal names 6509, 13846, 16713 and 17229. The change count excludes zero. The reported probabilities enumerate the complete bounded tape, including the fallback.

| Supplied print | Products read | Dimension before and after periods | Changes | Success | Reusing first rule |
|---|---:|---:|---:|---:|---:|
| Four definitions | 4 | 4 to 3 | 3 | $`3/4`$ | $`3/4`$ |
| One implication replaced | 3 | 5 to 5 | 6 | $`37/64`$ | $`3/8`$ |

The altered implication allows the last product bit to disagree with its old value and forces it at the real guard. In both cases the actual pair passed every clause. Ignoring all products gave six changes and $`37/64`$ on both. An initial version that merged every binary input constraint discarded two valid tables on the unmodified print. Restricting the binary checks to those involving the proposed output fixed this. Independent controls covered 48 period calculations and all 127 nonempty sets of nonzero three-bit differences. A separate sixteen-bit address map before physical extension gave 254 distinct outputs under the affine relaxation and 46 on the product image, including zero if present. Its two period quotients had dimensions eight and six.

[The deeper test](../experiments/following_products_to_the_first_active_public_address.py) and [its formal readings](../experiments/testing_the_public_product_at_two_levels.py) are signed at `e9a6c14ec`. The address is
```math
                 (u_1,u_2,u_3,u_1u_2u_3).
```
The index bits read the linear forms encoded by 1, 2, 4 and 10, from the low bit first, through randomized XOR shares. There were 21,924 names and 91,683 clauses after either signing. With no products read, the six nonzero changes prevent a perfect parity. With only the last multiplication they still include five changes and no parity works. With both tables the eight settings give just three nonzero changes. **One parity covers all five active settings.** The two signed controls gave respectively a live actual pair and a dormant source. Their formal addresses still span dimension four. On each, the 1,466,928 clause images were evaluated on the entire six-bit private cube in parallel, with exactly the twenty prescribed nonzero guard violations per formal reading. This uses the [small degree-three core](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#verification-and-limits).

Both signed replays passed in clean archives. They are reduced tests of the actual rows. They do not enumerate a growing family. The uniform growth arguments above concern legal table substitution, the resulting degree, and the stated promises of the two tests. Neither test requires the real assignment as input.

```sh
python3 -B experiments/a_changed_product_in_a_public_diagonal_address.py
python3 -B experiments/testing_the_public_product_at_two_levels.py
```
