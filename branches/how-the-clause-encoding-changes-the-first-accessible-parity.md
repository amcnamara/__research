# How the clause encoding changes the first accessible parity

December 17, 2026. BIAS, family 947, r1878.

The [small odd support test](recovering-a-genuine-address-from-small-odd-syndrome-support.md) would give the genuine measured bit if we could make two properties hold together. We need to reach the first contributing degree efficiently and leave fewer than twice the minimum possible number of odd syndromes at that degree. On the **same old clauses and same two physical trials**, one can get each property by itself. A public rank calculation rules out the size guarantee for a natural way of bringing the degree within reach.

Use $n$ old bits, $m$ proper clauses and a unique satisfying word $x$. Here $m$ counts old clauses only. Write $q$ for the first genuine affine measurement on old inputs. Given public residual bits, let $S$ be the set of syndromes with an odd number of preimages under the restriction $q=1$. The target is $`\mathbf1_{0\in S}=q(x)`$. All the sums defining moments are over the binary field.

## A first layer beyond the half-degree estimate

For clause $i$ let $`a_i,b_i,c_i`$ be the three false-literal bits at a trial word $w$. Give each clause its own input $`u_i`$ and use residuals
```math
          Y_i=u_i+a_i b_i,\qquad Z_i=u_i c_i .
```
At zero one recovers precisely the old solutions with unique lifts. In any nonzero moment one must select at least one output from each clause. Otherwise summing over a missing $`u_i`$ cancels every term. Yet $`m\ge n+1`$. Flipping each bit of $x$ needs a different clause with just one true literal, and excluding the complement needs an all-true clause. Even if one appends a single fixed bit with its own residual to make the input length even, the half-input layer is strictly too early. It is always zero.

Instead reach degree $m$ directly without padding. For a single clause, summing over $`u_i`$ gives $1$ if just $`Y_i`$ is selected, $`c_i`$ if just $`Z_i`$ is selected, and $`c_i(1+a_i b_i)`$ for both. Thus the weighted generating polynomial of degree $m$ is
```math
       P(z)=\sum_{w} q(w)
               \prod_{i=1}^m \big(z_{Y_i}+c_i(w)z_{Z_i}\big).
                                                              \qquad (1)
```
Group the factors by the old bit used last. For each bit let $u,v$ be the two local products at zero and one. With $A,B$ the running sum and running affine-weighted sum, start at $`(1,q(0))`$ and replace them by
```math
                   \big((u+v)A,\ (u+v)B+\lambda v A\big)
```
where $\lambda$ is the coefficient of this bit in $q$. This evaluates (1) over a finite binary extension in polynomial time. Individual moments of degree at most $`m+1`$ require at most one double selection. Expand its two terms, then count simultaneous affine pins modulo two by elimination. The [projection and graph removal](recovering-a-genuine-address-from-small-odd-syndrome-support.md#isolate-one-graph-at-a-time) apply unchanged at degree $m$, including the determinant correction for each removed graph. This recovers the bit if
```math
                               |S|\lt 2^{m+1}.                  \qquad (2)
```
There is no general promise of (2). In particular, a polynomial clock does not license trusting the output on a bad draw.

## Adding the ranks over all cuts

Suppose every old variable $j$ appears last in $`t_j\ge1`$ clauses. This order can be obtained by bipartite matching since the critical clauses already witness a matching, though they are unknown. Take $`q\ne0`$ as an affine function. Then
```math
                |S|\ \ge\ 2^{m-1}\prod_{j=1}^n(2-2^{1-t_j}).             \qquad (3)
```
In this situation degree $m$ is attained. Four sites last at least twice suffice to break (2), even if the actual answer is zero.

To prove (3), pair all selections of $h$ output bits with all selections of $`m-h`$ bits. The entry is the moment of their union, a dot product of two evaluation vectors on $S$. Order the row groups by decreasing $h$, with their column partners in the same order. All blocks below the diagonal vanish by degree. The sum of diagonal ranks is therefore at most $`|S|`$. One can take independent rows within each diagonal block and column combinations dual to those rows, obtaining a triangular matrix with unit diagonal.

Within each diagonal block, the only potentially nonzero entries have exactly one selected bit per clause, split across the two sides. Group the rows by their set $I$ of clauses and pair them with columns using its complement. Different such groups do not interact.

For each cut $I$ of the clauses, call the old bits appearing last on both sides shared. Let $s$ be their number. The matrix for $I$ has row features that are the products of the functions $`1,c_i`$ chosen on the row side. These span all functions on the old variables visible on that side. To see this, choose one occurrence per visible variable and use $1$ on all others. The two signed literal values still have the same span together with $1$. The column side has the same property.

Consequently (1) gives exactly the rank of a matrix indexed on each side by all assignments to its visible variables. Its entries are zero on inconsistent shared assignments and otherwise the value of $q$ on the combined assignment. There is no missing variable. For a fixed shared assignment the block consists of a row function plus a column function. If $q$ uses exclusive bits on both sides, each such block has rank two. If it uses them on one side only, each has rank one. If it uses none, a nonconstant $q$ gives rank one on exactly half the shared assignments, while $q=1$ gives rank one everywhere. In particular the cut contributes at least $`2^{s-1}`$ and the full moment is nonzero for some transversal.

Sum over all cuts. With independent fair clause sides, the sharing events for different old bits are independent and have probabilities $`1-2^{1-t_j}`$. Thus $`\mathbb E 2^s`$ gives precisely the product in (3). This lower bound survives invertible affine changes of the output labels since those just permute the syndromes.

## Trying every last position

The [finite check](../experiments/changing_the_parity_layer_on_the_measured_clauses.py) also gives an obstruction when some variables are never used last and one tries to move up to the first nonzero layer. Use three variables with the seven clauses excluding all but zero. For every one of the $`3^7`$ orders of last literals the unrestricted support size lies between 784 and 992. Over all 17,496 choices including an affine $q$ with $q(0)=1$, the range is 320 through 992, always above the cutoff 256 in (2). This is enumeration of the small verifier, not an input to the reader. For fixed $w$, on the fiber $Y=e$ the other half is
```math
                       Z_i=e_i c_i(w)+a_i(w)b_i(w)c_i(w).
```
The check toggles exactly these points.

Take $k$ disjoint copies. For any last orders and any $q$ with $q(0)=1$, write $`q=1+\sum_j q_j`$ with each $`q_j`$ a homogeneous local linear bit. Denote the local unrestricted odd indicator by $`U_j`$ and the local indicator weighted by $`q_j`$ by $`V_j`$. The full odd indicator is
```math
            \prod_j U_j + \sum_j V_j\prod_{i\ne j} U_i .
```
Each $`U_j(0)=1`$ and $`V_j(0)=0`$. If some $`V_j`$ is nonzero, fix all other syndromes to points of their unrestricted odd supports. The remaining slice is either $`V_j`$ or $`U_j+V_j`$, both nonzero. If no such $j$ exists the first product already suffices. Thus the full support has size at least $`784^{k-1}`$.

Even the first nonzero moment degree $d$ cannot make twice minimum weight a sufficient bound here. Every $`U_j`$ has a moment of degree at most nine, since its weight is less than $`2^{10}`$. Select one such moment per block. If the combined moment is zero, fix the selections in all but one block with $`V_j\ne0`$. A nonzero slice $`V_j`$ or $`U_j+V_j`$ remains under those moment sums. Some selection in that block then works, costing at most 14 more degrees. Hence $`d\le 9k+14`$ and $`784^{k-1}/2^{d+1}`$ grows exponentially. The signed gap criterion that asks for good draws on more than half of all genuine uniform affine $q$ cannot be inferred this way. This family is easy by component search. There is no bound here on exploiting large supports directly or on another reencoding.

## Perfect cancellation, inaccessible first layer

Use the clause cycles of the [private rank-two construction](isolated-words-from-private-linear-fibers.md#a-parsimonious-rank-two-boundary), also used in the [signed determinant test](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md). This time keep repeated occurrences synchronized by the old bits themselves. Give each clause three private bits $`v_0,v_1,v_2`$ and use residuals
```math
                  v_i+f_i(w)v_{i+1},\qquad i\bmod 3 ,
```
where $`f_0,f_1,f_2`$ are its false-literal bits. One may add a fixed odd vector per clause to make the zero syndrome itself a parsimonious test. The resulting parity calculation is unchanged. On an invalid old input the private map has a kernel direction, so every syndrome occurs evenly. On a valid input it is bijective. Consequently for a unique old word $x$ the odd support is empty or the whole $`3m`$-cube according to $q(x)$. This meets the size requirement at degree $`3m`$ perfectly. But the only coefficient there is
```math
                      \sum_w q(w)\prod_i(1+a_i b_i c_i)=q(x).
```
The half-input evaluator has no access to this layer in general. A general algorithm for this coefficient on unique inputs would already give the desired bit. The cancellation by itself supplies no such algorithm.

## Checks on the genuine bits

The [test](../experiments/changing_the_parity_layer_on_the_measured_clauses.py) reuses the old 32 clauses, measured first rows and complete addresses 4 and 5 from the [two signed prints](recovering-a-genuine-address-from-small-odd-syndrome-support.md#near-the-cutoff-with-no-small-linear-span). The earlier grouped reader succeeds there. Here we only rotate the order used for the private products **after** receiving the old formula. The print and the hidden word 43 stay fixed.

- Both readings admit a degree-32 pivot. The exact sum of diagonal ranks is 168,511,674,240 in each case, above the cutoff 8,589,934,592. Direct enumeration of the old inputs with the cyclic determinants returns zero and one respectively. That comparison uses exponential time.
- Across 96 small tests the direct evaluation matrices match the rank calculation. All weighted forms and individual moments tested agree with counting. The seven cases meeting (2) also pass the iterative reader.
- [Lean 4.19](../lean/MeasuringAllDegreesOnTheOddSupport.lean) at trust zero with standard axioms verifies the triangular rank charge and the local double-selection and cycle identities. The factorization over cuts and the transfer are handwritten.

The unpaid step is a construction that keeps enough cancellation at a layer one can actually evaluate on arbitrary isolated inputs. Switching between these two encodings by itself gives no uniform advantage on the actual addresses.
