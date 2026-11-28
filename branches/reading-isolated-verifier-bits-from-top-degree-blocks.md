# Reading isolated verifier bits from hidden top-degree blocks

An explicit binary verifier can reveal every marked parity of its unique witness through its two highest coefficient layers. The algorithm below recognizes a family even after arbitrary invertible affine changes of the input bits and invertible linear mixing of the residual equations. Lower-degree terms may couple every block to every other block. The input is the verifier's list of Boolean polynomial tests, including its targets, together with the usual correspondence between witness coordinates and public mask coordinates in the [marked native compiler](one-relative-active-sign-of-an-isolated-native-word.md). It needs no hidden basis or witness. Recovering such a test list from an arbitrary circuit or from anonymous native gates is a separate obligation.

A circuit whose final operation checks that designated residual wires are zero also suffices directly at fixed degree \(d\). Evaluate those wires at inputs of Hamming weight at most \(d\) and recover all coefficients through degree \(d\) by Boolean Möbius inversion. This is exact if the wire functions have degree at most \(d\), irrespective of their internal gate structure. One may try it even without the promise and return a candidate only after the original verifier accepts. Thus the complete method on the quartic family below can start with its circuit and mask-coordinate convention.

## A coefficient that equals the marked answer

Represent Boolean functions in squarefree algebraic normal form (ANF) over \(\mathbb F_2\). Suppose \(n=\sum_j d_j\), and in some linear coordinates \(y\) the acceptance tests \(P_j(y)=1\) have the form
\[
             P_j(y)=\prod_{i\in B_j}y_i+R_j(y),\qquad
             |B_j|=d_j,\quad \deg R_j<d_j ,
\]
where the \(B_j\) partition the coordinates. The remainders can involve every variable. Let \(P=\prod_jP_j\) after Boolean reduction, and write \([S]P\) for the coefficient whose variable set is \(S\). For \(k\in B_j\) and \(N=[n]\),
\[
                 [N]P=1,\qquad
                 [N\setminus\{k\}]P=[B_j\setminus\{k\}]P_j .
\]
The top product uses all the disjoint blocks. To contribute to the second coefficient, exactly one row must give up one degree. Its replacement term must cover precisely its own block with \(k\) omitted. Overlaps would reduce the resulting degree further.

The sum of a Boolean function over the full cube, modulo two, is its top coefficient. Therefore the XOR of coordinate \(y_k\) over **all** accepting points is
\[
            \sum_y y_kP(y)
            =[N]P+[N\setminus\{k\}]P
            =1+[B_j\setminus\{k\}]P_j .
\]
On a uniquely accepting verifier this yields the actual witness. Apply the inverse coordinate change, take the inner product with any public mask and verify the witness on the original circuit. Each recognized full split verifier has odd total fiber size, even without uniqueness. With several accepting points the coordinatewise XOR may fail the verifier. For example, the three roots of \(x_1x_2=0\) have XOR \(11\). Thus this recognizable class has an existence guarantee and an efficient isolated-word readout. Earlier [coupled quadratic block results](quadratic-triple-planes.md) use the parity of top exterior products and local binary moments for supplied blocks.

The coefficient computation costs polynomial time in the sparse input length even for growing degrees. For a requested support \(S\), sum the original polynomial over the subspace with \(y_i=0\) outside \(S\). This gives precisely the transformed coefficient on \(S\). Each original ANF monomial, after the coordinate change, is a product of affine forms on \(|S|\) free bits. Its sum is odd exactly when setting those forms to one gives a consistent system of rank \(|S|\). Apply binary elimination for each printed monomial and XOR the answers. This avoids expanding the transformed polynomial.

## Recognizing simultaneous input and output mixing

Suppose the printed zero tests are \(F_1(x)=\cdots=F_r(x)=0\), all of degree \(d\ge2\), with \(rd=n\). The highest squarefree homogeneous terms define alternating \(d\)-forms \(T_i\) on input directions \(V=\mathbb F_2^n\). They transform as exterior forms under changes of basis. Indeed the coefficient of a full-degree squarefree monomial after a linear substitution is a minor, since its expansion uses distinct indices and the permanent equals the determinant in characteristic two. Translations affect only lower degrees.

For each \(T_i\), contract \(d-2\) of its slots against every choice of distinct coordinate vectors, retaining the resulting alternating matrices \(M\). Only contractions obtained by deleting two sites from a printed degree-\(d\) monomial can be nonzero. Accumulating the matrices therefore needs polynomial time in \(n\) and the input length. Find by linear equations the matrix space
\[
             \mathcal E=\{A\in{\rm End}(V): MA
                 \text{ is symmetric with zero diagonal for every retained }M\}.
\]
The zero diagonal condition is intrinsic since \(MA\) is required to represent an alternating bilinear form. Suppose the row span of the top forms is the span of the volume forms on \(r\) disjoint \(d\)-dimensional coordinate blocks in a hidden basis. Contractions then span all elementary alternating two-forms on each block. In that basis apply the condition to the elementary form on each pair \(p,q\) in a block. The diagonal of \(MA\) forces \(A_{pq}=A_{qp}=0\). Symmetry gives \(A_{pp}=A_{qq}\) and kills the entries in those two rows at columns outside the pair. Conversely independent scalar matrices on the blocks meet all equations. Thus \(\mathcal E\) consists exactly of the independent binary block scalars.

Starting at \(V\), split the current spaces against \(\ker A\) and \(\ker(A-I)\) for each basis matrix of \(\mathcal E\), always taking intersections. The nonzero children have direct sum, so at most \(n\) spaces survive at any level. Require their final direct sum to be \(V\), with exactly \(r\) spaces of dimension \(d\). Distinct final spaces differ on some basis matrix's eigenvalue. For such spaces and any contracted two-form, \(M(Au,v)=M(u,Av)\) gives \(M(u,v)=0\) across them. Multilinearity extends this to contractions by arbitrary vectors. Hence all mixed-block evaluations of each \(T_i\) vanish even when the initial instance was given without a promise. Evaluate \(T_i\) on a basis of each discovered block, or use the subspace coefficient test above. Require the resulting \(r\)-by-\(r\) matrix to be invertible. Invert it on the *full residual list*, producing one monic highest block per zero test. Adding one gives the acceptance predicates required in the first section. These checks recognize the stated split top-span condition. No computation enumerates the possible output combinations.

## A dense cyclic family

For \(r\ge2\) take four hidden binary coordinates \(u_{i1},\ldots,u_{i4}\) per block and use the acceptance predicates
\[
 P_i(u)=\prod_{k=1}^4(1+u_{ik})
       +u_{i1}\sum_{j\ne i}(1+u_{j1})u_{j2}.
\]
The all-zero word passes. If a nonzero block passes, it has \(u_{i1}=1\) and needs some nonzero triggering block \(j\) with \(u_{j1}=0,u_{j2}=1\). Such a block cannot itself pass, proving uniqueness. Every ordered pair of different blocks contributes a lower-degree term. Each single predicate nevertheless has full affine accepting hull. At block value zero every exterior assignment passes. With one exterior trigger, every block value with \(u_{i1}=1\) passes. Those block projections span all four directions in combination with the exterior subspace.

Use \(u=Lx+t\) with arbitrary invertible \(L\) and offset \(t\), and apply any invertible row mixing to the zero tests \(1+P_i\). Because degree is four their expanded ANF size stays polynomial. These verifiers have arbitrary isolated witness \(L^{-1}t\), and the recognition and coefficient algorithm recovers it from the mixed equations. Compiling their forward evaluations with the native mask and reference produces the corresponding marked answer on the same graph for every mask. The finite control also checks a smaller coupled verifier down to its four-class printed rows. [Reproducer](../experiments/reading_isolated_verifier_bits_from_top_degree_blocks.py)

## A local elimination when only some outputs are available

Consider an explicit list of polynomial residuals of bounded degree. Select a small list of \(r\) outputs, allowing invertible output rebasings supplied by a polynomial search list. Compute the space \(A\) of common translation periods of **all the other outputs**. For degree at most \(e\), start with every direction \(a\), for which each \(\Delta_a f(x)=f(x+a)+f(x)\) has degree at most \(e-1\). On a space where all these differences have degree at most \(j\), their degree-\(j\) coefficients are linear functions of \(a\). This follows from the addition identity for differences since \(\Delta_a\Delta_b f\) has degree at most \(j-1\) there. Compute those coefficients on a basis, take their joint kernel, and descend through \(j=0\). Substitution and expansion are polynomial at fixed degree. The resulting kernel is the full period space.

In coordinates \(t\) on \(A\) and complementary \(z\), write \(D\) for the sum of degree bounds of the \(r\) selected outputs and let \(s=\dim A\). Form \(H(t,z)\) as the product of their acceptance indicators. All other tests are independent of \(t\). If the full target is isolated, \(s\le D\), since an isolated point in its \(t\)-fiber requires odd parity. When \(s=D\), the parity \(\sum_t H(t,z)\) is constant in \(z\), being the coefficient of all \(s\) fiber variables in a polynomial of degree at most \(s\). On an isolated YES it is one. Every solution of the unselected system therefore extends and that quotient has a unique solution. At its solution the \(i\)th hidden coordinate equals \(\sum_t t_iH(t,z)\), affine in \(z\) since summation removes every term missing some \(t\)-coordinate. Evaluate at zero and the unit exterior vectors to record these affine equations in \(2^s\operatorname{poly}(\text{input size})\) time. Drop the selected outputs, set \(t=0\) in the others, and repeat. The saved affine readouts lift the quotient word in reverse order. This permits logarithmic saturation blocks, or a logarithmic remaining dimension searched by enumeration, without a globally split verifier. Uniformly finding useful tests on all isolated inputs remains open.
