# What dropping a cube changes in a measured Pfaffian

December 17, 2026. BIAS, family 947, r1882. Use the [tangent measurement test and its four-name input](which-measurements-the-first-pfaffian-variations-determine.md). The same fourth bit stays invisible to every linear change of the free labels in this test, even taking independent combinations across changes. Removing the cubic part of the answer at each step recovers the bit. This changes the measured comparison on the specific representation. The previous split test and some other representations already read the bit.

## Applying all the linear changes at once

Use the same binary polynomials $G$, $`H_j`$ and tangent space $V$ with $k$ free labels. Write $`\ell`$ for extraction of their product with every exponent one. For an invertible linear substitution on the labels, pull the centered degree operators back to the original variables by conjugation. Apply to elements of $V$, keeping the original forest and pair vectors fixed. The span of all resulting columns is exactly
```math
        J_{\rm lin}=\sum_{i,j} L_{ij}V,\qquad
        L_{ij}=z_i\partial_j-\mathbf 1_{i=j}.
```
Indeed the chain rule conjugates an elementary diagonal matrix to a matrix of trace one. Conversely an elementary shear conjugates a diagonal projection to itself plus the corresponding off-diagonal unit. This argument already works with binary shears. These are operators on polynomials. The test allows one such operator on each tangent summand. It does not change the forest, or choose a fresh space of insertions after each substitution.

Every summand gives zero under $`\ell`$. For $`i\ne j`$ a contributing source would have degree two at $j$ and its derivative there is zero. The outputs have individual degrees at most two except possibly for a cube at $i$. Let $`\Pi`$ delete every monomial with a cube. Also test with $`\Pi J_{\rm lin}`$. This still gives zero under $`\ell`$ and contains the unprojected space **on inputs of individual degree at most two**, in the sense that any membership of such an input survives. Both spaces have polynomial size generating lists. Use the previous evaluation and rank argument. Four distinct scalar substitutions at the receiving label suffice to remove the cube by interpolation. Differentiation can likewise use interpolation. Evaluate singular points by direct Pfaffian coefficients of bounded order, for example by summing the cofactors for each varied pair. Thus the same polynomial clock and rank error accounting apply.

**Two moves explain a difference.** On a monomial of individual degrees $`a_i\le 2`$, moving one power from $j$ to $i$ and back by the two off-diagonal operators acts by $`a_j(a_i+1)`$. For odd $k$, summing over $`j\ne i`$ gives one on $`a_i=0,2`$ and zero on $`a_i=1`$. Projecting after the first move instead gives one just on $`a_i=0`$. Hence two successive moves with intermediate projection, together with a diagonal operator, can simulate the previous split test. This uses composition, which is more than the one-step test above. [Lean](../lean/ReturningALabelAfterDroppingTheCube.lean) checks the monomial multipliers after summation in characteristic two.

## Certificates at the fixed tree

Use `H4` with `TREE4` and `CYCLE4`, the same first marks, $`k=13`$. We test whether
```math
               bG+\sum_{j=1}^4 p_j H_j
```
belongs to the correction space. As before $`\ell(G)=1`$, $`\ell(H_j)=X_j`$, so any identity gives $`b=p\cdot X`$.

* For $`J_{\rm lin}`$ there is a binary linear functional $`\lambda`$ vanishing on every correction column, $G$ and the first three marks, and taking value one on $`H_4`$. It is a sum of 32,472 monomial rows including 20,344 containing a cube. Thus no query with $`p_4=1`$ passes. The old diagonal solve supplies the other eight directions.
* For $`\Pi J_{\rm lin}`$ the test passes on $`H_4`$ with $`b=0`$. The exhibited combination uses 6,890 columns across 125 ordered pairs of labels. Before projection its discrepancy consists of 8,139 monomials, each with one cubed label.

The [checker](../experiments/distinguishing_cubes_in_a_measured_label_change.py) uses the previous direct expansion. The [elimination helper](../experiments/elim_pfaffian_label_derivatives.cpp) proposes both certificates with compressed coordinates. It compiles locally with C++20 on a little-endian host. The checker recomputes the XOR against the full tangent basis before that compression for each of the 169 ordered pairs. It also checks the nominal and marked columns. These full enumerations price the finite calculation only.

Use the same two 4,614,859-clause signed prints with the public layout dictionary and measured site 422125. On recovered masks 8 and 9 the added identity supplies signs $`+1`$ and $`-1`$ respectively, using the earlier diagonal solve for the first bit. The loop correction gives separation $`17/32`$ on each genuine pair against $`1/2`$ on the matched replacement. The unprojected solve has to abstain on these two masks if it uses membership as the certificate, giving $`1/2`$ for both scores with the fair fallback.

## Crossing the opened edge

In the [connected family](which-measurements-the-first-pfaffian-variations-determine.md#many-invisible-directions-in-a-connected-input) the loss of $h$ independent directions persists for $`J_{\rm lin}`$. Use the same functional $`\lambda`$ for one copy and the extraction $P$ of all first powers outside it. The previous argument for the inserted occurrence shows that $P$ takes the global tangent space into the local one, identifying the split coordinates $`f=e`$. It also gives the same marked and nominal columns inside and only multiples of the nominal column for marks outside.

Consider $`P L_{ij}`$. If $j$ lies outside, the diagonal operator is killed and an off-diagonal derivative would have to act on degree two there. If both labels are inside, $P$ commutes with the operator. This leaves the case $i$ outside and $j$ inside.

Extract first powers outside except degree zero at $i$, then apply $`\partial_j`$. Before this derivative the copy contributes two more exterior vectors than usual. In the previous notation that is $`d+2`$ vectors from a space of dimension $`d+1`$, unless a vector of the copy was varied towards an entirely outside coordinate. In that exceptional case the other $`d+1`$ vectors must fill the opened space, including $f$. The only source of $f$ there is the second arm $`z_v c_v f`$ at the free site $v$ of index 7.

Remove the outward vector and $f$. The resulting polynomial is a multiple of $`z_v W`$ for some local tangent $W$.

* If the varied vector is elsewhere or in the first arm at $v$, insert $`c_v`$ in its place locally. This forces the local second arm at $v$ to be absent by repetition. Together with the factor $`z_v`$ this accounts exactly for the original terms.
* If it is $`c_v`$ itself, the remaining local product omits that second arm. That is the nominal column plus the tangent scaling just that arm. The nominal column is in the local tangent space by the odd number of labels. Varying $f$ outwards cannot fill $f$.

The outside determinant on the entirely outside coordinates, including the replacement, is a scalar here. The derivative now gives
```math
           \partial_j(z_v W)=z_v\partial_j W+\mathbf 1_{v=j}W
                              =L_{vj}W
```
in characteristic two. This too is killed by $`\lambda`$. Therefore $`\lambda P`$ gives the same obstruction for all conjugated centered degree operators together. The independent functionals on the $h$ copies restrict the fraction of readable uniform rows to at most $`2^{-h}`$. The original verification of invariance under forest rescaling extends by conjugation.

For the projected test the local positive identity still works after extracting just the thirteen private and connector labels of the earlier bypass. The outside factor is common and has no cubes. Projection on the local operators commutes with multiplication by that factor. This restores each fourth bit on this family. It leaves open whether a polynomial set of representations and corrections can expose enough measurements on every isolated source.
