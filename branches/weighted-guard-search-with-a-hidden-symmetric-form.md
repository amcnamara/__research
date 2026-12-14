# Weighted guard search with a hidden symmetric form

For a square binary private pencil $A(g)y=b(g)$ with updates of rank at most two, a common symmetric presentation can be found with bounded error if one exists even over the algebraic closure. Under that hypothesis one can recover a valid guard whenever *any* guard has a nonsingular private matrix. The total number of such guards may be even. Arbitrary efficiently evaluable right sides are permitted. This uses one determinant per evaluation of a generating polynomial, obtained by extending the [symmetric face-count construction](symmetric-private-equations-at-ranks-two-and-three.md).

## Finding the symmetric coordinates

Solve the homogeneous linear equations
```math
                 A_j S = (A_j S)^\top \qquad (j=0,1,\ldots,k)
```
for all entries of one square matrix $S$. This tests symmetry of the constant and every variable coefficient, including after independent left and right changes of the old private equation and variable bases. Indeed if $`P A_j Q`$ is symmetric with $P,Q$ invertible, so is $`A_j Q P^{-\top}`$ by congruence. Conversely any invertible solution $S$ supplies a symmetric pencil. Compute a binary basis of the solution space. Over an extension $`K=\mathbb F_{2^b}`$ take a uniform linear combination of this basis. If its determinant is nonzero keep it. Otherwise repeat. If an invertible solution over the algebraic closure exists, that determinant polynomial in the coefficients is nonzero of degree at most the matrix order $n$, and each trial fails with probability at most $`n/|K|`$. Using $`|K|\ge4\max(n,k,1)`$ and logarithmically many trials gives a chosen error bound. The output itself is verifiable by multiplying the matrices and checking invertibility. A failure to find it is inconclusive. The computation can choose the extension in deterministic polynomial time by finding an irreducible binary polynomial of degree $`O(\log(n+k+2))`$ by enumeration.

Write $`H_j=A_j S`$ and factor $`H_i=U_i M_i U_i^\top`$ in $K$, with $`U_i`$ of full column rank and $`M_i`$ symmetric and invertible. Column extraction and a left inverse give this factorization as before. For Boolean $g$ the identity $`\det H(g)=\det S\,\det A(g)`$ gives every nonsingular guard the same nonzero weight before applying guard-dependent factors.

## One determinant for arbitrary product weights

Give guard $i$ weight $`a_i`$ at zero and $`b_i`$ at one; these scalar names here are independent of the private right side. The requested value in $K$ is
```math
  F(a,b)=\sum_{g\in\{0,1\}^k}\det A(g)
                  \prod_{i:g_i=0}a_i\prod_{i:g_i=1}b_i .
```
A zero $`b_i`$ pins to zero with factor $`a_i`$. A zero update factors out $`a_i+b_i`$. On the remaining groups let $`\mu_i=b_i\det M_i`$. As in the principal-minor expansion, a nonempty selected set $D$ in group $i$ requires weight $`b_i\det M_i[D,D]`$, and an empty set requires $`a_i+b_i`$. Take a scalar prefactor $`\mu_i`$ per group. Start its lower symmetric block at $`M_i^{-1}`$. At rank one set the lower scalar to $`(a_i+b_i)/\mu_i`$. At rank two add $`\sqrt{a_i/\mu_i}`$ to both off-diagonal entries. This operation changes the determinant by $`a_i/\mu_i`$ while keeping both diagonal entries. Square roots exist uniquely in finite binary fields and are given by raising to $`|K|/2`$. Complementary minors now give exactly the required weights, including $`\mu_i\det C_i=a_i+b_i`$. Consequently
```math
      F(a,b)= (\det S)^{-1}\left(\prod_i\mu_i\right)
               \det\begin{pmatrix}H_0&U\\U^\top&C\end{pmatrix},
```
with pinned and zero updates handled as above. Any guard pin to one can instead be absorbed into $`H_0`$. This is a polynomial evaluation algorithm; the square roots need only be taken at the specified numeric field elements.

Use $`a_i=1`$, $`b_i=t_i`$. The resulting multilinear polynomial has a distinct monomial with coefficient one for each nonsingular guard. If any such guard exists, a uniform evaluation in $K^k$ is nonzero with probability at least $`1-k/|K|`$. After obtaining a nonzero value, the **same field point** suffices through the entire search: split the evaluated polynomial into its zero and one faces, the latter multiplied by $`t_i`$. At least one contribution is nonzero. Follow it, remove the fixed coordinate, and repeat. The final binary guard has an invertible matrix; solve the original binary system and check the witness. The only randomness is in finding the symmetric form and a first nonzero evaluation. This detects nonsingular accepting fibers even when the unweighted parity vanishes. A consistent singular fiber can carry genuine accepting words invisible to this polynomial, so general satisfiability of arbitrary right-side circuits is a larger problem.

The [rank-three NAE encoding](symmetric-private-equations-at-ranks-two-and-three.md) has a printed common form and only invertible accepting fibers. Extending this evaluator to every instance of that encoding would give randomized polynomial-time SAT. No universal rank reduction follows from finding a symmetrizer. [Finite weighted and hidden-form controls](../experiments/weighted_guard_search_with_a_hidden_symmetric_form.py)
