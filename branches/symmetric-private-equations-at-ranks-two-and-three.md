# A rank-two algorithm and a rank-three SAT encoding for symmetric private equations

Suppose the verifier accepts exactly when $A(g)y=b(g)$ over $`\mathbb F_2`$, with a known guard/private split, $`A(g)=A_0+\sum g_i A_i`$, and all coefficient matrices **symmetric in a common presentation**. When every update has rank at most two, the parity of the completions on any Boolean guard face is a single binary determinant, irrespective of the number of guards or the connectivity of their interactions. This includes mixed alternating and nonalternating updates and an arbitrary symmetric constant matrix. A unique accepting word, or one accepting word when the total is odd, is deterministically recoverable. With rank at most **three**, even a block diagonal matrix with private blocks of order at most two can encode the perfect words of any proper signed ternary NAE formula parsimoniously. The difference of one in update rank has a concrete source: one guard can then participate in both a rank-two NAE block and a rank-one consistency test.

## Pairing complementary minors in characteristic two

For a symmetric binary matrix $`A_i`$ of rank $`r_i>0`$, compute a full-column-rank basis $`U_i`$ of its image. There is an invertible symmetric $`M_i`$ with $`A_i=U_i M_i U_i^\top`$. Taking a left inverse $`L_i`$ of $`U_i`$ gives $`M_i=L_i A_i L_i^\top`$ because $`U_iL_i`$ fixes the columns of $`A_i`$ and symmetry gives the corresponding right identity. Put $`U=[U_1\ \cdots\ U_k]`$.

For a symmetric $A$ and a subset $S$ of ports write
```math
          D(S)=\det\begin{pmatrix}A&U_S\\ U_S^\top&0\end{pmatrix}.
```
The principal-minor expansion gives
```math
          \det(A+U M U^\top)=\sum_S D(S)\det M[S,S]
```
for any symmetric $M$ over characteristic two. One proof expands by the usual bordered minor formula, initially with independent row and column subsets of $M$ of equal size. The two terms from distinct subsets in opposite orders agree because both $A$ and $M$ are symmetric, hence cancel. The same expansion on the lower block of a symmetric border gives
```math
      \det\begin{pmatrix}A&U\\U^\top&C\end{pmatrix}
         =\sum_S D(S)\det C[\bar S,\bar S]
```
for symmetric $C$, by the same transposition pairing. Neither identity requires invertibility of $A$. They also follow by monomial expansion and pairing a term with its transpose.

Pin any guard bits and absorb their updates into $A$. In the first identity set $`M=\mathrm{diag}(g_i M_i)`$ on the remaining free groups. In the sum over their Boolean settings, each group contributes zero for $`S_i=\varnothing`$ and $`\det M_i[S_i,S_i]`$ otherwise. To realize these weights as complementary principal minors in the second identity take $`C=\mathrm{diag}(C_i)`$ as follows.

* At rank one take $`C_i=[0]`$.
* At rank two start from $`M_i^{-1}`$ and toggle both off-diagonal entries to get $`C_i`$.

Every invertible binary $`M_i`$ has determinant one. By complementary minors its inverse has precisely the desired proper principal minors (including the empty determinant) indexed against nonempty $`S_i`$. Toggling the off-diagonal pair leaves these proper minors unchanged. For a symmetric binary two-by-two matrix the determinant is the diagonal product plus the off-diagonal entry squared, so the toggle changes its full determinant from one to zero. The border with these $`C_i`$ gives the true Boolean face sum, including cases with nonzero intermediate powers of many $`g_i`$. If a free update is zero the face count is zero. As usual, a fixed singular private system contributes even parity when consistent and zero when inconsistent. Fix guards to keep an odd count and solve the last invertible system. For an isolated word, the separate one-pin counts already return every guard. Verify the full word. [General private-fiber readout](isolated-words-from-private-linear-fibers.md)

This works where the [formal extreme-degree test](isolated-private-fibers-from-extreme-determinant-coefficients.md) needs linearly many exceptions on every guard basis. The symmetric star from the [circulation calculation](counting-guard-fibers-by-circulations-between-matching-components.md) is one example. The symmetric formula has no restriction on that calculation's component cycle rank. A prescribed symmetric common change of private coordinates can be applied before the test.

## Why extra private rows cannot repair the single symmetric block

There is an exact local obstruction starting at rank three. Suppose the guard has invertible symmetric core $M$ of order $`r\ge3`$. Seek a single symmetric port matrix with any number of private auxiliary rows and columns over a characteristic-two field, such that its principal minor on the auxiliaries together with a port set $T$ realizes the desired complementary weight. Normalize by a common nonzero scalar. The empty-port weight is a unit (it corresponds to using all ports in the update), so the auxiliary submatrix is invertible. A Schur complement reduces all normalized weights to principal minors of one symmetric $r$-by-$`r`$ matrix $C$. In the binary construction the required values for proper $T$ are exactly $`\det M^{-1}[T,T]`$, while the full $T$ requires zero. The same normalized statement holds over extensions for the unweighted Boolean sum.

The size-one minors fix all diagonal entries of $C$. Since $`r\ge3`$, the proper minors include every two-by-two principal minor. With the diagonals known, each of these fixes the square of the corresponding off-diagonal entry. Squaring is injective in a field of characteristic two, so $`C=M^{-1}`$. Its full determinant is nonzero. This rules out an exact **local replacement valid for all port subsets** by any one symmetric auxiliary block, including one chosen after changing the local rank factorization. It leaves algorithms that evaluate only the numerical contraction, or obtain cancellation between guards, open.

## One more rank represents arbitrary NAE tests

Start from a signed ternary NAE formula. Create an occurrence guard for each literal use. Copy the value of an original variable to all its occurrence guards with a tree of equalities. Each occurrence guard is a leaf and each internal guard has degree at most three. For two occurrences a single edge suffices, and a single occurrence needs no tree. An unused input may be kept as a free guard. For each equality edge $uv$ use one private scalar with coefficient $`1+g_u+g_v`$ and right side one. Its system has one solution exactly at equality. A pin on a reference can be imposed using an extra leaf, with a private scalar coefficient equal to the desired literal. All auxiliary guards are uniquely set by a consistent original assignment.

At a clause let $a,b,c$ be its three literal bits including their negations, and form $u=a+b$, $v=a+c$ in $`\mathbb F_2`$. Give the clause two private bits with coefficient matrix and right side
```math
                 \begin{pmatrix}u&v\\v&u+v\end{pmatrix},
                    \qquad \binom10 .
```
Its determinant on bits is $u+v+uv$, which is one on the three nonzero relative patterns and zero at $u=v=0$. In the latter case the matrix itself is zero and the right side inconsistent. These are the three invertible nonzero scalar multiplication forms associated with the quadratic field, but the displayed two-by-two calculation suffices. Each one of the three occurrence guards changes this clause block by a symmetric matrix of rank two: the changes of $(u,v)$ are $(1,1),(1,0),(0,1)$. An occurrence is on at most one equality edge, contributing at most one further rank. An internal guard touches at most three scalar blocks. Hence every full update has rank at most three and there is a unique private completion exactly at each perfect original word. The size and occurrence growth are linear.

The existing deterministic gate-to-NAE construction, with its reference orientation fixed, supplies such formulas for arbitrary Boolean verifiers with unique gate and occurrence fillings for each old accepting input. One can work before the free fourth class. Thus the rank-three construction represents the full SAT search image, including zero-or-one fibers after isolation. A uniform deterministic algorithm distinguishing zero from one on that image gives $NP=RP$ by randomized isolation. A uniform bounded-error quantum algorithm there gives SAT in BQP and then $P=NP$ under the external premise $P=BQP$. A deterministic algorithm for ordinary satisfiability of all these rank-three systems would give $P=NP$ directly. The rank-two proof supplies none of those extensions. [Native verifier and reference convention](one-relative-active-sign-of-an-isolated-native-word.md) · [Binary determinant and encoding checks](../experiments/symmetric_private_equations_at_ranks_two_and_three.py)
