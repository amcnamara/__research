# An affine orbit test for choosing a native pair relation

Given generators of affine Boolean symmetries of a signed NAE loss, one can decide in polynomial time which words have **no** representative satisfying a proposed pair relation. Those words form a single explicitly computable affine flat. At most \(n+1\) actual products of the generators suffice to transport every other word to the relation, with different words allowed to use different products. For any fixed rank bound, a polynomial procedure on the printed loss supplies generators capturing the orbits of all affine loss symmetries whose linear part differs from the identity by at most that rank. The [nonlinear cut-flip construction](normalizing-native-pairs-with-conditional-flips.md) also exhibits native instances on which all affine loss symmetries together miss useful representatives.

## The exceptional flat

Use bits \(z\in\mathbb F_2^n\) and the vector space of affine forms of dimension \(n+1\). A desired pair relation is \(f(z)=0\), for example \(f(z)=z_i+z_j+p\). The procedure works for any affine form. Given invertible affine generators \(G\), initialize with \(h=1+f\). Compute the smallest linear space containing \(h\) and closed under pullback by every generator. Keep independent **actual** pulled forms rather than their row-reduced replacements, using a separate echelon basis for membership tests. Process each retained form once, trying all its generator pullbacks. Store its parent pointer and last generator.

The retained forms \(h_j\) span all \(h\circ g\), for \(g\) in the generated group. Indeed all generated products occur in the stable span by linearity, and in a finite group each inverse is also a positive power. Conversely every retained form belongs to the orbit. A word whose whole orbit misses the desired relation lies in
\[
                      B=\{z:h_j(z)=0\text{ for every }j\}.
\]
This follows since \(h(g(z))=1\) precisely when \(f(g(z))=0\). Solve the linear system for \(B\). It is empty precisely when the span contains the constant one. For any \(z\notin B\) some retained form is one at \(z\); its pointer chain gives a transport of length at most \(n+1\). One does not need a solution in hand to conclude that restricting to \(f=0\) preserves satisfiability whenever \(B\) contains no perfect word.

Check \(B\) against the printed clauses. A row forced monochromatic throughout \(B\) suffices to discard it. More generally substitute a parametrization of \(B\) into the two signed disagreement bits \(L_{ij},L_{ik}\) of each original row. A passing word obeys \((1+L_{ij})(1+L_{ik})=0\). Reduce Boolean squares to linear terms. If the constant one lies in the linear span of these polynomials in the free parameters, then no perfect word is in \(B\). This test uses at most quadratic many columns. Other sound source refutations apply, and \(\dim B=O(\log n)\) permits direct enumeration. If a witness is found there, return it. If the test is inconclusive, \(f=0\) and \(B\) together are a complete two-branch search up to transport. Pair contractions can be made successively by recomputing valid symmetries on the restricted problem. Independently certified choices for different relations need not hold simultaneously on one representative.

## Finding generators directly from the printed loss

Let \(c_\omega\) be the coefficient of \((-1)^{\omega\cdot z}\) in \(4V-m\), using zero for absent characters. Its nonconstant support has at most \(3m\) elements. Native pair contractions and even general affine substitutions preserve sparsity by transporting and combining characters. A translation \(z\mapsto z+a\) preserves the entire loss exactly when \(a\) is orthogonal to every supported nonconstant character; include a basis of these translations.

Consider now a conditional complement
\[
             T_{a,\ell,b}(z)=z+a(\ell\cdot z+b),\qquad a\cdot\ell=0 .
\]
It is an involution. Each character with \(\omega\cdot a=0\) stays fixed; otherwise it moves to \(\omega+\ell\) with sign \((-1)^b\). For each nonzero candidate \(\ell=\omega+\omega'\) from two supported nonconstant characters and either bit \(b\), solve
\[
       a\cdot\ell=0,\qquad
       a\cdot\omega=0\quad\text{whenever }\omega\in\operatorname{supp}(c),
                       \ \ c_\omega\ne(-1)^b c_{\omega+\ell}.
\]
These equations are necessary and sufficient. Because \(\ell\cdot a=0\), both members of a potentially exchanged pair are active together, so the check on supported terms also excludes pairing an active term with a missing term. For fixed \(\ell,b\), these maps compose by adding their vectors \(a\); include only a nullspace basis. Signs of coefficients and cancellations matter. The output list and computation are polynomial in \(n,m\).

If a loss-preserving conditional complement moves any supported character, its \(\ell\) was tried. Otherwise at every point it acts like one of the unconditional translations. Thus these generators cover its point orbits even when they omit the map itself.

## All affine symmetries of fixed displacement rank

Here is a broader algorithm, including maps with unrelated affine shifts. Put \(W=\operatorname{span}\{\omega:c_\omega\ne0,\ \omega\ne0\}\). An affine bit map has action \(\omega\mapsto F\omega\) and sign \((-1)^{t(\omega)}\) on characters, with \(F\) invertible linear and \(t\) linear. A loss symmetry preserves the support and hence \(W\). It suffices that \(\operatorname{rank}((F-I)|_W)\le r\) for fixed \(r\). On individual inputs every such symmetry is represented up to the translations \(W^\perp\) by its action on \(W\): extend this latter action by identity on a chosen complement and extend \(t\) by zero there. Both maps agree on the values of all characters in \(W\), up to their common signs.

Enumerate subspaces \(L\) generated by at most \(r\) differences of supported characters, including zero. The true image of \((F-I)|_W\) is one of these since the support spans \(W\); it is \(F\)-invariant. Decompose \(W=U\oplus L\), writing a character as \((u,q)\). A map with image of its displacement contained in \(L\) acts as
\[
       (u,q)\longmapsto (u,Sq+Du),\qquad t(u,q)=p(u)+b\cdot q .
\]
Enumerate the invertible \(S\) on \(L\) and the covector \(b\) there. The unknowns \(D,p\) are linear in \(u\). For each occupied coset \(u+L\), list every \(d\in L,e\in\mathbb F_2\) satisfying
\[
              c_{u,Sq+d}=(-1)^{e+b\cdot q}c_{u,q}
                     \quad\text{for all }q\in L .
\]
The constant coefficient at the origin can be left in the table or set to zero, since an invertible linear map fixes that character and assigns it sign \(+1\). If the list is nonempty it is an affine flat: relative to one listed entry, the allowed differences \((h,j)\) are exactly the translations satisfying \(c_{u,y+h}=(-1)^j c_{u,y}\) for every \(y\). They form a linear subspace. The coset table is fully enumerated including missing coefficients as zeros. Empty-support cosets give no restrictions.

Convert each local list to linear equations on \(d=Du,e=p(u)\), and solve the combined linear system. For each nonempty solution space retain a base solution and its translates by a basis of the direction space. These actual maps generate the whole family for the fixed \(S,b,L\). On augmented character coordinates \((u,q,s)\), composing each variation with the inverse of the base gives \((u,q+\Delta D\,u,s+\Delta p(u))\); these relative shifts compose by addition. Inverses are available in the finite group. Any generated product preserves the loss, although its displacement rank may grow. Include the unconditional translations in \(W^\perp\).

This yields exactly the point orbits of the group generated by **all** affine loss symmetries with visible displacement rank at most \(r\). Subspace and local enumeration take at most \((1+|\operatorname{supp}(c)|)^{2r}2^{O(r^2)}\operatorname{poly}(n,m)\) time. Enumerating every coordinate change on all sites would have exponential cost even at small \(r\); the finite coset tables remove that search. One can also work on a complement to \(L\) in the full character space, leaving equations on unused directions unconstrained and keeping \(W^\perp\) translations.

## Two native applications

Attach \(\operatorname{NAE}(A,B,C)\) at an existing site \(A\), with \(B,C\) otherwise private. In bits put \(p=B+A,\ q=C+A\). Flipping \(C\) conditional on \(p=1\) acts as \(q\mapsto q+p\), and flipping \(B\) conditional on \(q=1\) acts as \(p\mapsto p+q\). Both preserve the full printed loss and are covered by discovery. For the desired relation \(p=0\), the orbit contains all three forms \(p,q,p+q\), which cannot all be one. The exceptional flat is empty, even on the full cube. After this merge, every perfect word requires \(q=1\). This chooses one of three possible minority patterns per attachment and works simultaneously for arbitrarily many disjoint attachments, even if the rest of the source has many solutions. Individual pairs of a satisfiable attachment were not forced before the choice.

For a nonempty exceptional flat, suppose \(\operatorname{NAE}(A,B,C)\) is the sole clause connecting a private set \(U\ni C\) to the exterior containing \(A,B\). Allow any internal signed NAE scopes in \(U\) and any exterior source. Flip **all** of \(U\) when \(A+B=1\). In that branch the boundary row already passes; internal losses are invariant under total reversal. The full transformation is a loss-preserving conditional complement for an arbitrarily large set. For this generator alone and desired relation \(C=A+1\), \(B_{\rm exc}=\{C=A,\ B=A\}\), forcing the boundary row to fail. Hence every solution can be normalized to \(C=A+1\). Additional discovered generators can only shrink the exceptional flat. This proof can be implemented from sparse coefficients even if the private set is unknown. Both examples allow arbitrary variable switches and clause complements.

These tests concern finding a representative, whereas [forced-pair certificates](finding-small-spectral-subspaces-for-nae.md) constrain all perfect words. Their running time does not bound the residual rank or certify a passing representative on every gap-YES input. [Finite closure and transport checks](../experiments/affine_orbit_tests_for_native_pair_merges.py)
