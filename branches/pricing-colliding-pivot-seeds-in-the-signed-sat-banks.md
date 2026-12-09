# How shared pivot seeds change the optimized signed SAT score

This independent review uses the two physical printers, the bank objective, and the registered degree of the [whole-pivot seed construction](sharing-one-random-seed-across-a-registered-sat-pivot.md). A pivot with \(b\) disjoint exterior pairs in each of two banks has \(4b\) literal-false bits. Its minimum loss over its own pivot bit is the smaller number of critical pairs in the two banks. A pair is critical if both its exterior literals are false. The registered value is \(b=15\). All statements about an oriented exterior apply again to its complement, with the literal signs changed.

## Sharp second-derivative bounds at a pivot

Write \(G(x)\) for the expected minimum when the \(4b\) literal-false bits are independent with given individual probabilities \(x_i\). It is multilinear. Its Hessian \(H\) has zero diagonal. Every entry is a mixed finite difference of the Boolean cost extended multilinearly. The whole matrix at \(x\) equals the mean of its matrices at Boolean corners drawn with means \(x\). A physical site gauge conjugates the Hessian by a diagonal sign matrix. It therefore suffices to bound the eigenvalues at literal-false Boolean corners.

For \(b\ge1\) let \(L_b\) be the unique root greater than \(2b-1\) of
\[
                 (L-2b+2)(L^2-1)=2bL.
\]
Every eigenvalue of \(H\) lies in **\([-L_b,2b+1]\)**, and both endpoints occur at corners. In particular the absolute Hessian bound for the sixty-site star is 31. Its sharp lower bound is \(-29.0344813481\ldots\). These constants price the local curvature over arbitrary conditional probabilities. Achieving the curvature at a point does not establish a globally optimal fair sampling law.

To see the entries, inspect an endpoint in bank A. Its mate coupling is \(1_{k<l}\), where \(k\) counts full pairs in A excluding its own pair and \(l\) counts all full pairs in B. If its mate is zero, every inter-pair coupling vanishes. If its mate is one, its marginal is \(1_{k<l}\). For an endpoint in another A row with mate one, the coupling is \(-1\) precisely when \(k-l=t-1\), where \(t\) is the full-pair indicator of that other row. For an endpoint with mate one in B, the coupling is \(+1\) precisely when \(k-l=-t\). This follows by toggling the other endpoint between zero and one. Thus for \(k=l\), the inter-pair absolute row sum is at most \(2k+b-l\). For \(k=l-1\) it is at most \(b-1-k+2l\). Together with the mate term the row sum is at most \(2b+1\). At the all-ones corner every site couples positively to its mate and all \(2b\) opposite-bank sites. The constant vector attains the upper eigenvalue.

For the lower endpoint, reverse the signs of all coordinates in B, making every nonzero inter-pair entry negative. The mate terms stay positive. Classify a row as full, half or empty according to its two bits. Let \(a,a'\) be the full-row counts in A and B. The following cases exhaust the corners by exchanging the two banks.

* If \(a-a'\ge2\), only disjoint mate entries survive. The eigenvalues are at least \(-1\).
* If \(a=a'=t\), the two sites of a full pair have identical inter-pair neighbors and mate entry \(+1\). Their antisymmetric direction has eigenvalue \(-1\). On the remaining subspace the two coordinates agree. In the equation for a full site the diagonal contribution there is \(+1\), and the inter-pair absolute row sum is at most \(2t+(b-t)\). In the equation for a half site's coordinate with mate one the absolute row sum is at most \(2t+(b-t)\), and such a site requires \(t\le b-1\). The other coordinates have zero inter-pair contributions. Applying the eigenvector equation at a maximum-magnitude coordinate bounds all eigenvalues below by \(-(2b-1)\).
* Suppose \(a=a'+1\), and let \(h\le b-a+1\) count the half rows in B. The coupled coordinates in A are its \(2a\) full sites, joined across different pairs. The \(h\) half sites in B with mate one form a clique, each joined to all \(2a\) A sites. Each has its mate attached as a leaf. All other sites are isolated vertices or isolated mate pairs. A sign change on the leaves makes all edges of this component negative. Its negative extremum is minus its adjacency spectral radius. When \(a\le b-2\), the maximum degree is at most \(2a+h\le2b-1\). If \(h=0\), the radius is at most \(2a-2\).

For \(h\ge1\), the positive Perron vector is constant on the A sites, B centers and leaves within each class, by permutation symmetry. The three eigenvalue equations give
\[
           (L-2a+2)(L-h+1-1/L)=2ah.
\]
The nontrivial component is connected. Increasing \(h\) at fixed \(a\) can only increase its radius by graph inclusion. For \(a=b-1\) and \(b\ge2\), take the maximal \(h=2\). At \(L=2b-1\) the product on the left is \(3(2b-2-1/(2b-1))>4(b-1)\). Both factors are positive and increasing there, so the radius is smaller. For \(a=b\), the maximal \(h\) is one. The equation becomes the defining cubic for \(L_b\). At \(2b-1\) its left-minus-right in the cubic is negative, and at \(2b+1\) it is positive. The two factors of the preceding equation are strictly increasing and positive above \(2b-1\), giving the claimed root and unique relevant extremum. This corner is attained by a full first bank and a second bank with \(b-1\) full pairs and one half pair. At \(b=1\) this is the three-leaf star, giving \(L_1=\sqrt3\).

Replacing 59 by \(L_{15}\) in the lower-direction Taylor estimate of the original proof changes the pure-pivot floor to
\[
  \mu-\frac{15L_{15}}{2D},\qquad
  \mu=\frac{405989817103029675}{2^{57}},\quad D=3{,}571{,}320.
\]
Here \(\mu\) is the independent-fair mean per pivot, obtained by summing the two independent \(\operatorname{Bin}(15,1/4)\) counts. The new lower bound is between 2.81705929268 and 2.81705929269, above the strict cutoff \(45/16\). Its first sufficient integer degree on regular linear geometry is **47,132**. This integer comparison is separate from the admissible degree requirements of the actual compiler. With both neighbor and pivot seeds the exterior-neighbor term still sets the floor at the registered degree, between 2.81413886177 and 2.81413886178. The bounds are rational enclosures, using bisection of the cubic and squaring the positive terms in the square-root comparison.

The independent numerical check takes genuine mixed differences by toggling individual literal bits in the exact integer cost. It exhausts 4,368 labeled corners through three rows per bank and 20,091 permutation orbits at bank sizes 1–6 and 15. The eigenvalue checks are floating point corroboration of the classification above. The degree thresholds use rational arithmetic and the degree constant imported from the original compiler. [Literal curvature and degree checker](../experiments/check_sharp_curvature_of_optimized_sat_banks.py)
