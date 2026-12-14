# Compressing intermediate terminal tables by creation and deletion

A supplied contraction tree for a binary verifier can be evaluated in randomized polynomial time when each nonzero intermediate parity table has at most logarithmically many independent higher-order directions. The number of exposed wires can be linear. The algorithm discovers the directions from the two child tables, compresses the result and recovers a consistent full word whenever the root has an odd number of completions. This criterion applies to the clause and copy tensors of the [rank-three occurrence verifier](symmetric-private-equations-at-ranks-two-and-three.md). Whether arbitrary isolated inputs have an efficiently constructible tree meeting it is open.

## An intrinsic dimension and an exact normal form

For a table on $m$ exposed bits use its values as coefficients of $`F=\sum_T f(1_T)X^T`$ in the binary algebra $`A_m=\mathbb F_2[X_1,\ldots,X_m]/(X_i^2)`$. Write $`C_i`$ for multiplication by $`X_i`$ and $`D_i`$ for differentiation. For $`F\ne0`$ define
```math
 k(F)=\dim\langle F,C_iF,D_iF:1\le i\le m\rangle-(m+1).
```
At a passing word flip bits to put it at zero. These flips conjugate the displayed operators among themselves. Put $`g_i=f(e_i)`$ and $`q_{ij}=f(e_i+e_j)+g_i g_j`$ at the new origin. Set
```math
 G=\prod_i(1+g_iX_i)\prod_{i\lt j}(1+q_{ij}X_iX_j),\qquad R=GF .
```
$G^2=1$ and $R$ agrees with $1$ through degree two. Multiplication by $G$ preserves the dimension in the definition because $`G D_iG`$, as an operator, is $`D_i+g_i+g_i C_i+\sum_{j\ne i}q_{ij}C_j`$. The vectors $`R,X_1R,\ldots,X_mR`$ are independent from their degrees zero and one. Each $`D_iR`$ starts in degree two. Thus $k$ equals the rank of $`a\mapsto D_aR=\sum_i a_i D_iR`$, and lies between zero and $m$. This also identifies $k=0$ with a nonzero symmetric rank-one terminal table. [Creation and deletion on symmetric tables](cancellation-cost-for-symmetric-tables-on-repeated-native-masks.md)

Let $E$ be this derivative kernel, and take $L$ with rows a basis of $`E^\perp`$. There is a unique $`H\in A_k`$ with $R(X)=H(LX)$. Indeed extend the rows of $L$ to a basis of linear forms. This change of variables is invertible on the square-zero algebra in characteristic two. In the new coordinates, differentiating along the dual vectors for the last $m-k$ rows kills $R$, so no monomial contains any of those variables. For any right inverse $P$ of $L$, one obtains $H(Y)=F(PY)G(PY)$. Neither $P$ nor $L$ denotes a change of the verifier's Boolean input labels. They act on the coefficient algebra.

## Recovering the form from a sum of determinants

Suppose the table arrives as an XOR of $h$ binary symmetric pencils, each $`f_t(x)=\det(B_t+\sum_i x_i u_{ti}u_{ti}^\top)`$. For one term with columns $`U=[u_i]`$ the product-weight oracle is
```math
 \sum_{x} f_t(x)\prod_{x_i=0}a_i\prod_{x_i=1}b_i
 =\det\begin{pmatrix}B_t&U\mathop{\mathrm{diag}}\nolimits(b)\\ U^\top&\mathop{\mathrm{diag}}\nolimits(a+b)\end{pmatrix}.
```
For formal invertible $`a_i+b_i`$, take the Schur complement. The determinant of a sum of rank-one updates is multiaffine in the updates, so expansion gives the displayed polynomial identity, valid by specialization in every commutative binary algebra including $`A_k`$. Summing the oracles, with $`(a_i,b_i)=(1,z_i)`$, evaluates the ordinary squarefree coefficient polynomial of the complete table at field points. [Weighted determinant formula](weighted-guard-search-with-a-hidden-symmetric-form.md)

A nonzero evaluation certifies a passing point. Split the sum on one bit, retaining a nonzero weighted child, until a single term survives. A repeated random evaluation detects every nonzero polynomial with any requested failure probability by the degree-$`m`$ root bound over a field of size at least $4(m+1)$. Absorb the anchor into each constant pencil, and read its radius-two ball by ordinary evaluations of the binary table. To compute $E$, evaluate the coefficient polynomials of
```math
       P_i=D_iF+(g_i+g_iX_i+\textstyle\sum_{j\ne i}q_{ij}X_j)F .
```
These equal $`G D_iR`$. The evaluation of $`D_iF`$ is the sum of the evaluations with $`z_i=0,1`$. The evaluation of $`X_jF`$ in the square-zero algebra is $`z_j F(z|_{z_j=0})`$. These rules avoid treating substitution of field values as a homomorphism on $`A_m`$. For each independent random point collect the binary equations $`\sum_i a_i P_i(z)=0`$ by expanding the field in a binary basis. Every true kernel vector survives. A false one survives $s$ rounds with probability at most $`4^{-s}`$, so $`s=m+\lceil\log_2(1/\epsilon)\rceil+1`$ suffices simultaneously for all $2^m$ vectors. Binary elimination recovers $E$.

To recover $H$ using only binary evaluations, row-reduce $L$ so its columns on $k$ pivot sites are the identity. The right inverse $P$ embeds these sites. Evaluate the input table at all $2^k$ masks supported on the pivots. These are exactly the coefficients of $F(PY)$. Multiply by the restriction of $G$ in $`A_k`$ to obtain $H$, at cost $`2^{O(k)}`$ times a polynomial in the pencil sizes. Restricting to the pivots works after the derivative test on the full set of variables, which sees dependency directions even when their first nonzero coefficients have high degree.

## Producing small pencils for the next join

For each nonzero coefficient $`H_S`$, the summand $`G(X)\prod_{j\in S}(L_j X)`$ is the table of one binary symmetric pencil. To see this, take the symmetric matrix $M$ on the $m$ sites with diagonal $g$ and edge entries $q$. Add $`|S|`$ auxiliary vertices, with zero auxiliary block and cross matrix $`L_S^\top`$, obtaining $A$. On sites $T$ together with all auxiliaries, the principal determinant is the desired coefficient at $T$. In its involution expansion every auxiliary must pair with a different occupied site, and the remaining sites contribute the monomers and dimers of $G$.

Let $J$ have as columns the $m$ site coordinate vectors in the enlarged space. A rank-one-terminal pencil for this table is
```math
          \begin{pmatrix} A+JJ^\top &J\\ J^\top&\mathop{\mathrm{diag}}\nolimits(x)\end{pmatrix}.
```
When $`x_i=0`$ its selector must pair with site $i$, deleting both. Eliminate all remaining unit selector pivots. They cancel the added diagonal at every surviving site. This gives exactly the principal determinant above, including for an empty set of sites or auxiliaries. Undo the input flips by a diagonal constant. The rebuilt sum has at most $2^k$ terms of order at most $2m+k$. A fresh coefficient-polynomial test can check equality to the incoming sum.

## Evaluating a verifier and recovering its hidden wires

Assume a network of polynomially many bounded-arity binary relations with each internal wire joining two ports. Repeated uses of a variable are implemented by explicit equality tensors. Each leaf is an XOR of constantly many point indicators, which have diagonal rank-one-terminal pencils. At a join take every pair of child terms. Their product has a block-diagonal pencil. Each shared wire updates the two child blocks with total rank at most two. Sum over all such bits by the symmetric rank-two face formula. A zero free update yields zero, and every other free wire adds at most two constant border rows. The remaining ports still have rank at most one. The join now has at most $`2^{2K}`$ terms if both children had $`k\le K`$. Recompress using the algorithm above. A zero table may be retained as an empty sum, including at internal nodes. [Binary rank-two face formula](symmetric-private-equations-at-ranks-two-and-three.md)

For a tree and a supplied cutoff $K$, bound the runtime by stopping on a dimension above the cutoff. For input size $N$, work is $`2^{O(K)}\mathop{\mathrm{poly}}\nolimits(N,\log(1/\epsilon))`$. Allocate per-node testing error by a union bound, conditional on correct previous nodes. If every nonzero intermediate has $`k\le K`$, all computed representations are correct with probability at least $`1-\epsilon`$. Thus $`K=O(\log N)`$ suffices even on trees where many wires cross a cut. The bound is on the given tree.

At a closed root of value one, descend the stored tree. With the current external labels fixed to a passing pattern, the products of the child values sum to one over the shared wires. Pin shared wires successively, choosing a child face of odd parity by the same rank-two calculation on pairs of *stored* summands. Once every shared bit is fixed, both child tables pass. Recurse to the leaves. This finds a complete assignment in polynomial additional time for logarithmic $K$ without assuming a bound on recomputations of the tree with internal pins. For open root ports a passing anchor suffices. The original Boolean relations check the full assignment. On a closed verifier, an even number of completions can have root value zero. Random witness isolation is one possible external reduction; a usable tree and width bound would be needed on enough isolated YES instances to transfer the result to general SAT. A uniform bounded-error search of that kind would give $NP=RP$ and hence $P=NP$ under the external premise $P=BQP$.

## How contraction changes the dimension

For nonzero $F$, the annihilator of $F$ inside $`V_m=\langle I,C_i,D_i\rangle`$ has dimension $m-k(F)$ by rank-nullity. To pin bit $i$ to zero, the operators in $`V_m`$ with zero coefficient on $`D_i`$ descend to the remaining sites. Their restriction map has kernel $`\langle C_i\rangle`$. If the pinned table is nonzero, $`C_iF\ne0`$, so this kernel meets the annihilator trivially. Intersecting the annihilator with the descending hyperplane costs at most one dimension, proving that $k$ cannot increase on a nonzero pin. Flips give the same result for pinning one.

For nonzero tensors on disjoint sites $`k(F\otimes H)=k(F)+k(H)`$. After quotienting out the common line $`\langle F\otimes H\rangle`$, the first-order contributions of the two factors form a direct sum, as seen by extending each factor to a basis. Summing a shared binary wire on two sites is application of $`I+D_iD_j`$ followed by two zero pins, giving the sum of coefficients $00$ and $11$. This involution preserves $`V_m`$ under conjugation. It sends $`C_i`$ to $`C_i+D_j`$ and $`C_j`$ to $`C_j+D_i`$ and fixes the other generators. Thus any nonzero join has $k$ at most the sum of the two input dimensions, and partial contractions can lower it.

For example the two ternary copy constraints $x=u=v$ and $y=u=v$ joined on $u,v$ give ordinary binary equality on $x,y$, with a unique filling for either passing pair. Either leaf has $k=3$; the joint table has $k=0$. Insert any number of these pairs on the wires of an arbitrary network of symmetric terminal tables, plus one arbitrary ternary relation. A tree contracting the pairs first has $`k\le3`$ throughout, regardless of the width of its later contractions. Conversely any node exposing three copies of each of $r$ independently free bits with odd completion parity at every consistent pattern has $k=3r$ by the tensor-product identity. Even a constant number of global symmetric summands is a different promise: for $`m\ge3`$ the two point indicators at $0^m,1^m$ sum to $`1+X_1\cdots X_m`$, whose derivative rank is $m$. The algorithm is sensitive both to which wires are exposed and to how their higher-degree dependencies are distributed. [Finite reconstruction, joins and broad-boundary controls](../experiments/compressing_intermediate_terminal_tables_by_creation_and_deletion.py)
