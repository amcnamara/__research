# One printed parity from the rank of the trigger products

December 16, 2026. Family 947, BIAS. This is a direct test of the [two-word operation](two-public-words-with-a-local-correction-to-the-cut.md) on proper formulas. The chooser sees only the scrambled clauses and the number of positions. It returns **one ordinary parity on the received names**. It may have to distinguish the all-off pattern from any nonempty set of active tags, with no bound on the number of tags. Its advantage on a successful reset is at least
```math
                2^{-2r-1},
```
where $r$ is the rank of an available symmetric binary matrix. On the family below $r$ is logarithmic, even after recovering from certain widespread omissions. The private payload can be an arbitrary uniquely satisfiable formula subject to a syntactic condition. Neither that assignment nor the set of active tags is given. There is no guarantee on all two-word formulas.

## Which products can be used

Shorten proper triples as in the [conditional overwrite test](using-the-number-of-conditional-extensions-to-choose-a-parity.md). Choose signed literals $`x_1,\ldots,x_m`$ on distinct positions. Suppose that setting them all to zero and propagating gives a consistent partial assignment $A$ that satisfies every clause it touches. Check all of this directly. Call the literal values the trigger bits. Writing $A$ on a word satisfying the formula again gives a satisfying word. Moreover a word with all triggers zero must already agree with all of $A$ by propagation.

Suppose there are precisely two words. Either both agree with $A$, or one has a nonempty set $S$ of triggers on and the other is obtained by resetting it. Indeed there is an all-off word by the reset, and if just one is all off it must be the image of the other. In that case the two words agree outside $A$. This is the [first merger argument](which-reset-first-distinguishes-the-two-public-words.md) applied at one step. An independent uniform parity outside $A$ keeps the first case fair while having no effect in the second.

Mark an available pair $`\{i,j\}`$ when on satisfying words the product $`x_i x_j`$ equals a known affine function of the printed positions. Even a known zero works. The implementation tests a signed output literal by unit closure on all four settings of the two inputs. A conflicting setting is harmless. Require the expected value to be forced in every other case. This step is sound even if there are many satisfying words. Any sound certificate for a more general affine expression works in the following rule.

Choose a **symmetric** binary matrix $M$ with diagonal one, with off-diagonal ones only at available pairs. Use any such matrix we can actually find, of rank $r$. Compare [Chawin and Haviv, STACS 2023, Definitions 5 and 6 and Proposition 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol254-stacs2023/LIPIcs.STACS.2023.20/LIPIcs.STACS.2023.20.pdf#page=5) on fitting matrices and minrank via orthogonal bi-representations. The ordinary definition need not give a symmetric witness, and a minimum-rank oracle is not part of the input. For the needed fact about principal submatrices grant [Aliabadi, version four, Proposition 2.1 and references there](https://arxiv.org/pdf/2605.11056v4#page=2), the diagonal-range property underlying odd domination and Lights Out. The searches on probabilistic polynomials for OR, index coding, binary orthogonality dimension and odd domination leave priority open. The task here is to use an unknown active principal submatrix in one parity on public positions without knowing the set on which to solve the system.

## The cut

Choose $r$ pivot positions giving an injective projection $P$ on the image of $M$. The implementation takes leading columns of an echelon basis of the rows, using symmetry. Choose independent uniform $m$-bit vectors $`u,s`$ and an independent uniform $r$-bit vector $t$. If $t$ is zero return a fresh fair full parity. Otherwise consider
```math
 \begin{aligned}
       z&=M(u\circ x),\\[0pt]
       H_i&=x_i(1+z_i),\\[0pt]
       C&=s\cdot H+t\cdot Pz .
 \end{aligned}
```
Here the circle denotes coordinatewise multiplication in the binary field. Add the independent parity outside $A$. The display describes the computation on a word. To **return** the parity, expand it in advance. The coefficient of $`x_i x_j`$ for $`i\lt j`$ is $`M_{ij}(s_i u_j+s_j u_i)`$. Replace each such term by its certified printed expression, replace squares by the original bits and drop the overall constant. Thus even on a dummy word the returned function is a parity. The chooser never sees an active word.

Fix any nonempty active set $S$ as above. At the all-off word both $z$ and $H$ are zero. At the other word all tests $`H_i`$ vanish precisely if
```math
            M[S,S] u_S = {\bf 1}.
```
The diagonal of a symmetric binary matrix lies in its image. Indeed on a kernel vector the quadratic form is zero and the off-diagonal terms cancel in pairs. Hence the diagonal is orthogonal to the kernel. The displayed target is the diagonal, so if the active principal rank is $b$, the event has probability $`2^{-b}`$.

On failure some test is nonzero. The corresponding fair coefficient of $s$ cancels the sign, for every nonzero $t$. On success $z$ is one on $S$, so $`Pz\ne0`$. Exactly half the $t$'s give odd parity, all among the nonzero choices. Replacing the zero draw by a fair parity gains half its mass. Consequently
```math
  \Pr[\text{separate on this pair}]
         =\frac12+2^{-1-r-b},\qquad b=\mathrm{rank} M[S,S]\le r .
```
[OneParityOnTheActivePrincipalMinor.charge](../lean/OneParityOnTheActivePrincipalMinor.lean) proves the signed count from the two sign-reversing permutations and the value at zero. On failure toggle a coefficient of $s$ at a failed test. On success toggle a coefficient of $t$ at a nonzero projected position. The counts divide by the sizes of the three independent uniform spaces. This leaves the application of the diagonal theorem and the clause checks as mathematical arguments.

A failed reset test can always use fair parity. The work is polynomial in the input, including all unit trials, elimination, fair bits and parity assembly. In particular logarithmic **rank** suffices even when the number of physically distinct pins is much larger than logarithmic. The [previous rule](which-reset-first-distinguishes-the-two-public-words.md#what-can-be-learned-from-the-trigger-value-alone) with a known anchor and no further changing positions can have only exponentially small worst-case excess at any fixed correction size as the number of triggers grows. Here the new product positions carry information.

## A family with no supplied labels

Take all odd vectors $v$ of length $k$ for $`k\ge3`$ in binary arithmetic. There are $`m=2^{k-1}`$. Use the matrix $`M_{ij}=v_i\cdot v_j`$. It has diagonal one and rank $k$, since it factors through $k$ coordinates and the unit vectors give a principal identity. Compare a construction requiring a cover by cliques of available products. In any clique, subtract one of its vectors from all members. All resulting differences lie in a totally isotropic space orthogonal to that vector. The orthogonal complement of the chosen vector is a nondegenerate space of dimension $`k-1`$, so the differences span dimension at most $`\lfloor(k-1)/2\rfloor`$. A clique therefore has at most $`2^{\lfloor(k-1)/2\rfloor}`$ vertices. Even a cover would require at least $`2^{\lceil(k-1)/2\rceil}`$ cliques. This comparison concerns the graph of the directly printed products.

Start with any private uniquely satisfiable proper formula with at least $`m+1`$ names, with no two clauses on the same triple of names. Select $m$ signed literals $`e_i`$, one per distinct name. For each tag $`x_i`$ require $`x_i\Rightarrow e_i`$. On every ordered pair of different tags require
```math
                  x_i\land e_j \ \Rightarrow\ x_j.
```
On available pairs implement this with $`p_{ij}=x_i e_j`$ and $`p_{ij}\Rightarrow x_j`$. Else use the single ternary implication. Thus the product is actually used. Each short clause is padded using both signs of one unused-by-the-tags private name. The label ordering, signs of positions and clauses within the list can now be scrambled. This adds polynomially many positions and clauses in $m$.

Every solution has either all tags off or exactly the true $`e_i`$ activated, because any active tag forces all the enabled tags. In both cases each product is forced. The promise is exactly that some $`e_i`$ is true. No test for this promise is needed. One can realize every support by choosing the literal signs. These choices belong to the instance generator.

Here is the public recovery used by the [program](../experiments/choosing_a_single_parity_from_masked_trigger_products.py). The only shortened binary clauses are those from padding. None of the other triples can form a twin with a padded clause, or with one another, and the private formula has distinct scopes. A tag is the only type of name occurring in both polarities among the binaries. Its negative literal occurs once and its positive literal twice per neighbor. Each vertex has at least one neighbor other than itself. Thus signed tag literals are found by the counts alone. Their zero settings force all the product bits off, and that partial assignment protects every touched clause.

Look for the two different tag literals implied by each remaining cleared product position in its positive orientation. Trial all four inputs as above. The product implies both tags by its binary clauses. When both tags are on, the second forces its enabling literal so the product must be on. Thus the tests find the entire matrix from the public list. This proof permits arbitrary sign changes of the private positions, product bits and trigger names. The inactive assignment is discovered by scanning the formula. There is no supplied graph of odd vectors.

## Missing products

Replace both ordered gates of an omitted edge by the corresponding plain ternary clauses. This does not change which tag patterns can occur. Suppose the deleted edges form a bipartite graph with fewer than $`m/16`$ edges at any one vertex, with $`m\ge32`$. Its two colors and all erased locations are unknown. Once again the positive and negative counts recover the tag literals. Indeed even a nonconstant inner product on the odd vectors has $`m/2`$ ones before deleting any, including one on the diagonal.

Use the actual recovered binary rows $`R_i`$. The original rows $`B_i`$ form an affine space, with mutual Hamming distance at least $`m/2`$. For every $`i,j`$ there is a unique $`\ell`$ with
```math
             B_i+B_0+B_j=B_\ell .
```
Find its index by the row closest to $`R_i+R_0+R_j`$. The correct row is at distance strictly less than $`m/4`$, and an incorrect one strictly farther, by counting errors in at most four rows. For fixed $i$ the map $`j\mapsto\ell`$ permutes the indices. In each column, majority of $`R_j+R_\ell`$ over all $j$ therefore recovers $`B_i+B_0`$ since fewer than $`m/8`$ terms are wrong. Subtract these recovered differences from the rows $`R_i`$ and take another majority to obtain $`B_0`$.

The recovered matrix still contains **unavailable** products. Two-color the graph of omissions, and keep only the two principal blocks on the color classes. This yields a usable matrix of rank at most $`2k`$. Check symmetry, diagonal, support and rank against the actual list before using it. Even if the structural promise fails, using a verified supported matrix is safe. The [repair](../experiments/recovering_a_low_rank_parity_after_missing_tag_products.py) requires polynomial work, for instance a direct search over row triples using linear time per distance.

The loss without repair can be exponential. For $`k\ge4`$, pair each odd vector with its translate by the first two unit vectors if its first two bits agree, else by the next two if those bits agree, else by all first four. This fixed-point-free rule preserves its own case and pairs distinct vertices having dot product one. Removing these products adds a permutation matrix of rank $m$ to the incidence matrix, so the raw observed rank is at least $`m-k`$. For full activation the principal rank equals the raw rank and both exponents change.

## Signed trials

```sh
python3 -B experiments/choosing_a_single_parity_from_masked_trigger_products.py
python3 -B experiments/checking_the_signed_parity_of_an_odd_dominating_set.py
python3 -B experiments/recovering_a_low_rank_parity_after_missing_tag_products.py
```

The private words in the pilots are copies of the 8-bit unique instance from the [exchange tests](../experiments/testing_public_exchange_directions_after_hidden_gates.py). They enter the generator and final scoring only. The scripts ran in a clean signed archive. Lean 4.19 checked the count at trust level zero with `propext`, `Classical.choice` and `Quot.sound`.

* The [mask test](../experiments/checking_the_signed_parity_of_an_odd_dominating_set.py) checked all 15 nonempty four-tag settings with and without the product gates and all 255 nonempty eight-tag settings with them. It swept every $u$ and every $t$, tested each coefficient of the printed parity as a function of $s$, and checked a sign-changing mate on failure. At eight tags the principal ranks one through four occurred 20, 46, 40 and 149 times respectively. The worst excess was $`2^{-9}`$.
* At 16, 32 and 64 tags the full activations on 160, 552 and 2,152 positions had excesses $`2^{-11},2^{-13},2^{-15}`$, respectively. The last print has 16,760 proper clauses. The tests also checked singleton, random and no-merger cases. In the last case a free extra name supplied the only difference, and toggling its outside coefficient paired the two outputs for every $t$.
* A missing perfect matching changed the ranks on 32 and 64 tags to 32 and 64. The repair returned ranks 12 and 14 using 104 and 492 of the remaining unordered products respectively. On the 2,088-position print with all 64 tags active, the exact excess goes from $`2^{-129}`$ to $`2^{-29}`$. Omitting 93 edges at degree at most three gave 1,966 positions, and rank 62 fell to 14. The scores quoted from the rank identity are exact probabilities. A single draw need not be right.

## Why the gates cannot simply be added at preprocessing

The gate positions are part of the input in this result. On a formula supplied without them, one might try to compute the gate values on dummy words before using the parity. In the 64-tag print choose $u$ to indicate odd **indices** in the original order, $s$ its complement and any nonzero selector. Substituting the actual defining conjunctions into the returned mask gives 512 distinct quadratic terms touching 126 old variables. In general each crossing edge gives a distinct tag and payload monomial, regardless of which of the two ordered gates is used. Signs change only lower terms. A quadratic term forces both endpoints to be in the support of any nonlinear correction on the whole old cube, by taking a mixed second difference.

This number of required positions grows. In the increasing integer order the least significant index bit is the second bit of an odd vector. Each of the two classes has $`m/2`$ members. Except for at most four labels in the span of the all-ones vector and the second basis vector, the dot product on the opposite class is balanced. Thus there are at least $`(m-4)m/8`$ crossing edges, and a fixed number of old coordinates cannot support all those terms. This disproves that particular pullback. It does not exclude a different reader using the formula.

There is also a failure on the [synthetic activation comparison](what-a-separating-parity-with-a-constant-correction-would-compute.md). Under independent activation with off probability $`1-p`$ per tag, the same product identities give separation at least $`(1-(1-p)^m)(1/2+2^{-2k-1})`$ even on synthetic settings, counting the dormant case as zero. For fixed positive $p$ and growing $m$ this exceeds half. The displayed products violate the premise that the only changing coordinates touched nonlinearly are a bounded set of tags. Thus the above construction alone gives no positive real-versus-synthetic gap to decode. On the old physical layout one still needs the rank condition from its **existing** interactions or some other source of bias.
