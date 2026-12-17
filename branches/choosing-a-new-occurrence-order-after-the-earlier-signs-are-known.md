# Choosing a new occurrence order after the earlier signs are known

December 17, 2026. BIAS, family 947, r1882. The previous [volume estimate](what-remains-after-averaging-within-the-occurrences-of-a-measured-name.md) fixes the mixing at every name before sampling. Here one may choose the next name **and both mixing matrices** after seeing all previous signs.

* There is an exact incremental price for this change. A polynomial expected total price up to the last logarithmically many names is enough for the genuine address comparison.
* On disjoint seven-clause inputs, adaptive signed permutations along single name cycles still cost exponentially much. Arbitrary rational linear changes instead give the right sign on **every** run on those inputs. Two reduced signed tests give separation $`17/32`$ against a matched $`1/2`$.
* The step producing this gain searches a table with four entries. The table already says which two final bits survive. This is a test of how much the change of estimator matters. It gives no implementation on arbitrary inputs with a polynomial total price.

## An exact cost at a partially disclosed challenge

Use the old uniquely satisfiable proper ternaries with solution $X$ and the [two incidence rows at each occurrence](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#the-observable-and-the-hidden-word). For each name, a coherent choice takes all its rows at bit zero or all at bit one. Start with both lists in their original order. The determinant of any fully coherent list, restored to occurrence order, is one at $X$ and zero everywhere else.

Measure with the uniform binary challenge row $P$ after taking account of the known offset. At each step choose an unprocessed name $j$ and two complex matrices of determinant **one** on its $d$ occurrences. Apply them to the zero and one row lists separately, giving $`A,B`$. The name, matrices and any other decisions at this stage use only old clauses, fresh coins and the past. In particular they do not use the undisclosed part of $P$. Now disclose $`P_j`$, split it uniformly into signs $s$ with product $`(-1)^{P_j}`$ and fix these rows forever to
```math
                          A+\mathrm{diag}(s) B .
```
Thus before disclosing this bit, the signs used at this step are independent fair signs. This is the order of observation in the argument even if the reduction holds all of $P$ from the start.

For a history let $`D(y)`$ be the determinant at a coherent assignment $y$ of all remaining names. The table is only for analysis unless its computation is charged. Its potential is $`V=\sum_y |D(y)|^2`$, initially one. In one step write $`y=(b,w)`$ and let $`c_w(S)`$ be the determinant with the new rows from $B$ on the indices in $S$ and from $A$ on their complement, with the suffix $w$ coherent. Then the updated table and its expected cost obey
```math
 \begin{aligned}
      D'(w)&=\sum_{S\subseteq[d]} c_w(S)\prod_{i\in S}s_i,\\[0pt]
 \mathbb E[V'\mid\text{history and choice}]
     &= V+\sum_w\sum_{\emptyset\ne S\subsetneq[d]}|c_w(S)|^2 .      \qquad (1)
 \end{aligned}
```
The two constant choices are the original entries by determinant preservation. The other terms are orthogonal on the signs. [Lean](../lean/ChargingOneAdaptiveOccurrenceSplit.lean) checks the real sum-of-squares identity from column orthogonality, applicable separately to real and imaginary coefficients.

For any fixed whole challenge $P$ the weighted sum of the remaining entries
```math
                    Z=\sum_y D(y)(-1)^{P_{\mathrm{rem}}\cdot y}
```
is a martingale. Conditional averaging over the split at the next name leaves only the two constant choices with the correct relative sign. This holds even when the order is chosen online. Stop by a rule using only disclosed data, after at most the number of names. The terminal $Z$ has conditional mean $`(-1)^{P\cdot X}`$. Moreover the undisclosed row bits are independent and uniform conditional on that stopping history before conditioning on the whole challenge. Thus the unconditional mean of $`|Z|^2`$ is one plus the expected accumulated additional cost in (1).

If only logarithmically many names remain, $Z$ is computable by direct determinants. Require a uniform polynomial clock for the strategy, signs, bit sizes and arithmetic, also on inputs off promise. For a known polynomial upper bound $`L\ge1`$ on that mean square, clip the real part to $`[-2L,2L]`$ and divide by $`2L`$. Before division the loss in signed correlation is at most $`\mathbb E|Z|^2/(2L)\le1/2`$. The bounded prediction thus has signed correlation at least $`1/(4L)`$. One can round to dyadics to error at most $`1/(8L)`$. This would suffice on all isolated old sources by the [measured parity transfer](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#the-observable-and-the-hidden-word). It uses the difference from the matched substitute. No bound on the cost for general sources has been obtained here.

## The price of a cycle at the second name

Consider the seven ternary clauses on three names with the same cyclic order, excluding the seven words other than zero. Use a single cycle of the occurrences of each name to permute its alternatives, allowing individual phases of modulus one that preserve the two coherent coefficients. A common permutation of the two lists just reindexes the rows and signs. The relative permutation traverses every occurrence once. At the first name the mixed coefficients are all zero. Each clause needs one row at that site once the other names are fixed. Along the name cycle this forces a constant choice. Thus the conditional table on the two remaining names still has just one entry of modulus one, at the true setting.

For a chosen pair of names write them in cyclic clause order as $`x,y`$, with the third name $z$. For their occurrence masks $`a,b`$, let $`a',b'`$ be the masks moved by their two cycles. In each clause the counts for the first two names are one plus the respective entries of $`a'-a`$ and $`b'-b`$ over the integers. To keep a nonzero determinant the two differences must cancel. Any nonconstant choice of either mask thus forces the other mask uniquely if it exists. A nonzero difference pattern fixes a binary sequence around a cycle, since it determines the sequence up to an additive constant. Consequently for each mixed selection at the **second** disclosure and each fixed last bit there can be at most one term from the already sampled first name. Its squared magnitude, if nonzero, is one regardless of those earlier signs. This applies in either disclosure order.

Here is the full counting test. Index the seven clauses by the three-bit words they exclude in order $`1,\ldots,7`$, with $x$ the low bit. Write $`X_0,Y_0,Z_0`$ for the three columns of these words as masks. For each pair of seven-cycles and each nonconstant $a$, use the following operations.

1. Put $`s=a\setminus a'`$ and $`t=a'\setminus a`$. Find $b$ with $`b'\setminus b=s`$ and $`b\setminus b'=t`$. Skip if none.
2. In $s$ both $y$ rows occur. They span the $`y,z`$ coordinates, so the $z$ literal must fail to supply the missing coordinate. In $t$ both $x$ rows occur and either $z$ literal row works.
3. Outside $`s\cup t`$, require the local assignment to pass. Equivalently put $`U=[7]\setminus(s\cup t\cup (a\mathbin{\triangle}X_0)\cup (b\mathbin{\triangle}Y_0))`$. Count one if $`s\cap Z_0=\emptyset`$ and $`U\subseteq Z_0`$, and one if $`s\subseteq Z_0`$ and $`U\cap Z_0=\emptyset`$.

The [integer enumeration](../experiments/choosing_the_last_occurrence_rows_after_a_partial_sign_split.py) tries all $`720^2`$ pairs. The mixed count ranges from 9 to 65, with 48 minimizers. Cyclically changing the names just renumbers the clauses. Thus the second disclosure raises the conditional expected potential from one to at least ten, even with adaptive ordering.

Take $h$ disjoint such blocks. Their potentials multiply at every history. Let $b$ count blocks which have not yet had a second name disclosed. Then $`10^b V`$ cannot decrease in conditional expectation. On disclosing a second name in one block the compensating factor drops by ten and the local potential rises by at least ten in expectation. At other steps use (1). This proves terminal mean square at least $`10^h`$ when disclosing all names, even with arbitrary interleaving. Stopping with $r$ names still undisclosed gives at least $`10^{h-\lfloor r/2\rfloor}`$ if the remaining table is summed exactly. This conclusion is specific to the indicated phase and permutation choices.

## An adaptive change of basis removes this cost

Keep the single cycle at the first name. Inspect the four entries at the remaining two names by determinants, using the current sampled rows. For a seven-clause block excluding all but any one word there is exactly one nonzero entry, of modulus one. Call its location $`(j,k)`$. This search uses neither future challenge bit.

At the second name let $A$ be its list for bit $j$ and $B$ its other list, before new mixing. In either context for the last name, contract the already fixed rows and the rows for that last bit. If they are dependent then the entire context is already zero. Otherwise take coordinates modulo their span. Each second-name list now projects to a square matrix of size $`d=7`$. A zero determinant means a nonzero linear combination of rows projects to zero.

* In the wrong context $`1-k`$ both lists are singular. Choose the first row combination in **each** list from its left kernel there. If this context was already zero choose arbitrary nonzero combinations. Every selection of mixed rows will still give determinant zero in this context because one of these first rows occurs.
* In the right context $k$ the list $B$ is singular. Include a left kernel vector there in its combinations too. If proportional to the first combination, use the first for both purposes. Otherwise make it the second. Complete both lists of combinations to bases with determinant one, rescaling a row to normalize as necessary.
* Multiply every row of the new $B$ by $`\epsilon`$ except the designated kernel row for context $k$, which is multiplied by $`\epsilon^{1-d}`$. These scales have product one, so all operations really are permissible before disclosure. Any selection using that exceptional row vanishes at $k$. Every other selection using at least one row from $B$ gains at least one positive power of $`\epsilon`$.

For $`0\lt\epsilon\le1`$, an upper bound on the total absolute unwanted contribution in the surviving context is $`\epsilon`$ times $`2^d`$ times a row-norm bound on the determinants before these last scales. One can take a product of bounds on the absolute row sums, taking the larger alternative at each site. Thus any prescribed positive error $`\delta\lt1`$ is achievable, for every sign split. For fixed blocks the rational bit cost is polynomial in the bit length of the desired accuracy and of the incoming data. This also works when $`j=1`$. Signs still multiply the list for **bit one**.

At the last name exactly one context is nonsingular. Project modulo the prefix. Change basis in the singular list so its first $`l\ge1`$ rows project to zero and the remaining projections are independent. In the nonsingular list start its projected basis with those $`d-l`$ independent images in that order. Extend and normalize both changes to determinant one. Relative to the nonsingular list the singular rows now give a strictly lower triangular matrix. Every nonempty principal minor vanishes, so every mixed choice vanishes. The last step has zero additional cost. The terminal determinant differs from the desired sign by at most $`\delta`$.

In particular for $h$ blocks use $`\delta=1/(4h)`$. With determinant signs accounted for, the product is real, has the desired sign and has absolute value at most $`(1+1/(4h))^h\le e^{1/4}`$. All computations use only polynomially many bits. The comparison to $`10^h`$ concerns the raw second moment. It does not claim that taking the sign of a monomial calculation must always fail.

## On the same printed input

The [script](../experiments/choosing_the_last_occurrence_rows_after_a_partial_sign_split.py) first uses the unique block word 1. For each of 128 first sign masks it samples a continuation. All terminal values are within $`1/4`$ of the correct sign and all differ from it before rounding. For the first mask the test also runs all 128 choices at the last name with the same middle signs.

Use the reduced [signed layout](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#direct-numerical-and-signed-checks) with a block on old positions 36 through 38 and the fourth old bit pinned. There are 1,110,940 variables and 4,614,862 clauses. In each case the reader gets the same kind of layout dictionary, recovers the seven clauses, checks the first aggregate measurement and uses three splits. It receives no solution. At signed position 422125 the prediction is positive in all three cases for word 1 and negative in all three for word 2. Both words of each actual pair satisfy every clause.

The cut is the old group parity with the [one diagonal correction](when-two-affine-tags-omit-opposite-parts-of-the-measurement.md#a-physical-correction), using agreement with the predicted bit. The comparison toggles the aggregate constant and recomputes the resulting readings, keeping the cut from the original print. The chosen correction reads the measured bit and loop only. Averaging the two possible bits gives the matched substitute. The exact rates over the high target, group mask and loop are $`17/32`$ on the real pair and $`1/2`$ on the substitute for all six trials.

The table search is explicit here, and reading the seven old clauses alone also suffices on these examples. No efficient general procedure is known here to keep the cumulative mixed mass small without enumerating the suffix contexts. This last issue is essential for any conclusion about the classes.
