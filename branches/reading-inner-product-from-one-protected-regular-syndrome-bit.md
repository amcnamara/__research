# Reading inner product from one protected regular syndrome bit

There is a uniform sequence of binary matrices \(M_m\), with exactly three ones per row and column, and one marked coordinate \(p\), with the following properties. Write \(N\) for the side and \(t=N/8\).

* The minimum weight of a kernel word containing \(p\) is finite and exceeds \(2t\). Some unmarked kernel words have weight two.
* On **every** \(s=M_m e,\ |e|\le t\), one deterministic polynomial-time computation gives \(e_p\). It yields a uniform exact private switch for arbitrary interacting callers.
* Any one threshold of real-weighted affine parity checks on \(s\) giving this bit throughout the reached set has at least \(2^m\) terms, counting a possible constant. This holds even with unrestricted preprocessing of the written matrix. Here \(N=O(m^{12})\).

The separation concerns one-step majority logic and more generally a single threshold of parities. The polynomial algorithm uses list decoding, symmetry, linear systems and a distance test. The source of the difficulty for a vote is already visible on a *linear* family of syndromes. On that subspace the bit is just the parity of \(m\) pairwise products.

## Operation and previous results

Use the [regular sparse disclosure interface](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md), 7736fb60 and 8b55d908. With seed \(x\) uniform, the file is \(w=M^\top x+h{\bf e}_p\). The caller can make \(t\) coherent XOR queries before the external class bit \(h\) arrives, then continue, including reading every entry. An arbitrary reference can stay entangled throughout.

For column degree at most two the [shell vote](../experiments/three_sparse_checks_for_affine_prism_disclosure.py) computes \(2t\) fixed cut parities after one graph search. Each other column changes at most one vote. The marked column changes all of them. Strict majority with ties returning zero is exact. Row degree at most two admits direct orientation of graph components. The [known-caller simulation](simulating-a-written-caller-of-interleaved-affine-prism-files.md) can instead invoke the caller's gates and their inverses. Here the private circuit receives no caller description, including on the growing inputs below.

We grant the [two-column tensor distance estimate](protecting-a-forced-prism-sign-with-three-tensor-indices.md), [three-check compilation](../experiments/regular_three_check_amplification_of_binary_tensor_triples.py), the scalar list decoder and the usual threshold-density bound for bent functions. The construction arranges an inner-product phase and a rank exclusion at *every* contraction on the same matrix. The latter lets us recover all phases by solving a decoding problem above the minimum relative distance of the unrestricted tensor cube.

## A zero-diagonal kernel

Let \(L=2m,\ m\ge1\). Work over the binary field. Take all symmetric three-index tensors on \(L\) labels with
\[
                       T_{iij}=T_{ijj}.
\]
The cubic power \(a^{\otimes3}\) of every binary vector belongs to this space. Let \(S\) be the subspace with **all** \(T_{iii}=0\). For a first-coordinate linear form \(x\), set \(A_x=\sum_i x_i T_i\) where \(T_i\) is the corresponding matrix slice. On \(S\) we have
\[
           A_x x=\operatorname{diag} A_x,\qquad x^\top A_x x=0.       \tag{1}
\]
Indeed the mixed terms cancel in pairs in each component of the first identity. The remaining \(T_{ijj}\) equal \(T_{iij}\). In the second identity the off-diagonal terms of \(x^\top\operatorname{diag} A_x\) cancel and the diagonal is zero. A nonzero symmetric rank-one matrix would equal \(vv^\top\). The first identity would force \(v^\top x=1\), contradicting the second. For each fixed \(x\), the symmetric matrices satisfying (1) form a linear space \(V_x\), and **every nonzero difference** there has rank at least two.

Use the least power of four \(Q\ge 65536L\) and \(n=Q^2\). Encode an \(L\)-bit vector as the coefficients of a polynomial of degree below \(L\) over \(\mathbb F_Q\), evaluated at every field element, followed by every binary linear form on each value, including zero. Let \(E\) be this \(n\)-row binary matrix. Every nonzero codeword has relative weight in \([d,1/2]\) for \(d=499/1000\), by counting roots. An irreducible polynomial for the field can be found by trial division in polynomial time in \(Q\). Use the first under a fixed ordering, and fixed orders for elimination and coordinates below.

Put \(B=n^3\). For nonzero \(T\in S\), some raw \(T_i\) has two independent columns. By symmetry the flattening from the first slot to the other two has rank at least two. For any two independent columns, their two encodings and the encoding of their sum cover each active index twice in total. Therefore at least \(3dn/2\) of the first-mode encoded slices are nonzero. Each comes from a matrix in \(V_x\) for the corresponding row \(x\) of \(E\). The same two-column count gives at least \(3dn/2\) nonzero rows in such a slice, each of weight at least \(dn\). In particular
\[
 \frac{|E A_x E^\top|}{n^2}\ge\frac32 d^2\quad(A_x\ne0),\qquad
 \frac{|E^{\otimes3}T|}{B}\ge\frac94d^3>\frac{34}{128}.             \tag{2}
\]

## Linear syndromes on one regular matrix

Use checks \(H\) for the encoded symmetric space with the repeated-index equalities, followed by \(L\) checks reading the raw \(T_{iii}\) by a linear left inverse. These latter checks are independent modulo the first ones by the single-coordinate cubes. Use a basis for the first checks. Thus \(\ker H=E^{\otimes3}S\). The linear offset \(y\) reads
\[
                        \sum_{i=1}^m T_{i,i,i+m}.
\]
It is nontrivial on the kernel. For example, add the cubes of two paired unit vectors and of their sum. This gives zero diagonal and changes exactly one summand. For \(a=(u,v)\) take \(e(a)=(Ea)^{\otimes3}\). Then
\[
       He(a)=(0,a),\qquad |e(a)|\le B/8,\qquad y\cdot e(a)=u\cdot v.       \tag{3}
\]
One can likewise place any chosen sum of degree-two and degree-three squarefree monomials on this linear set by changing the offset. A nonzero nonlinear part supplies an odd kernel word by summing cubes over a minimal nonlinear support.

Apply the parent's **exact regular** compiler to \(H,y\), once, without using \(a\). Group the first-mode forms as in its function field_triples, holding the evaluation point and remaining two indices fixed. Pair consecutive bits of a nonzero form and rotate each pair by \((s,t)\mapsto(t,s+t)\). The orbits have length three and sum to zero. Omitted zero forms vanish. This applies to every encoded tensor, on the supported nonzero syndromes as well as on the kernel.

Let \(D\) be the parent's fixed core cost including taps, \(k=\max(2,\lceil128D/B\rceil)\) and \(N=kB+8D\). Its rows only use \(H,y\) and the triples. The new syndrome of (3) writes \((0,a)\) in the check positions of each core, with zeros elsewhere. Call it \(\sigma(a)\). It is linear. The lift costs at most \(kB/8+D=t\) and its marked bit equals \(u\cdot v\). The kernel projects onto the old kernel, preserving the offset at the mark. Every old coordinate in a triple appears on \(k\) chain copies. Free tap pairs and final padding do not affect this statement. Hence a marked kernel word costs more than \(kB(34/128)\ge2t\), and the old odd direction lifts. Each tap pair on its own gives a weight-two unmarked difference. There are at most \(B\) dense checks, at most \(O(B^2)\) partial-sum bits and \(O(B)\) repetitions per coordinate in the core. Thus \(D=O(B^2)\) and \(N=O(B^2)\). The matrix is explicit and polynomial-time uniform. We use its generated ordering. For a family recognition rule regenerate the possible \(m\le N\) and compare the entire public input, rejecting malformed matrices by a fixed default.

### What one vote costs

Restrict the threshold to \(\sigma(a)\). Every term becomes a Walsh character times a real coefficient. Combine duplicate characters, retaining \(K\) terms, and normalize their absolute coefficients to sum to one. Let \(g\) be the resulting sum, and \(f(a)=(-1)^{u\cdot v}\). Use the convention that the output sign is \(f\), reversing all coefficients if necessary. Ties may return a fixed bit. Then \(gf=|g|\) even at ties. The Walsh coefficients of \(f\) at \((c,d')\) are \(2^{-m}(-1)^{c\cdot d'}\), by summing over \(u\) first. Consequently
\[
 \frac1K\le \sum_\alpha w_\alpha^2=\mathbb E g^2
 \le\mathbb E|g|=\mathbb E gf\le 2^{-m}.
\]
This is the [Bruck spectral bound, Theorem 5.1](https://www.paradise.caltech.edu/cns188/bruck90.pdf#page=7). Even the minimum normalized margin is at most \(2^{-m}\). A randomized choice of one signed parity has average success at most \((1+2^{-m})/2\). The threshold statement concerns one fixed exact Boolean reader. It permits any parity supports and signs, and does not bound general randomized circuits.

For the common Fourier-register construction a deterministic wrong relative sign is detectable with certainty. Superpose the idle schedule and a schedule of the small lifted word, using minus responses on its support. After full disclosure, the product of the caller's interference sign and the character of that word on the disclosed file is fixed by the ideal operation. A wrong relative phase reverses it. A common phase on the idle branch can be normalized away. Thus requiring error below one on every caller in this architecture still requires the correct relative signs. The test imposes no threshold architecture on general private circuits.

## A deterministic decoder on every reached syndrome

We first correct the dense code \(E^{\otimes3}S\) through relative radius \(17/128\), with arbitrary corruptions. In the unrestricted tensor cube there are nonzero pure cubes of relative weight at most \(1/8\), including exponentially many near zero in our encoding. [Gopalan, Guruswami and Raghavendra, Theorem 2.1 and §2.1.2](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/tensor-interleave.pdf#page=4) give the general tensor list bound at the smaller scaled radius and the strategy of guessing decodings on sampled rows. We use the same sampling idea. Here (1) changes both the uniqueness test within a slice and the number of other slices able to hide a wrong answer.

**Scalar lists.** At relative radius \(2/5\) the code \(E\) has polynomial-time lists of length at most 2,048. This step is standard concatenated [Reed–Solomon and Hadamard decoding](https://people.csail.mit.edu/madhu/papers/2000/concat-full.pdf). For explicit constants, collect at each evaluation point the symbols with Hadamard correlation at least \(1/10\). Parseval gives at most 100. A word in range has mean correlation at least \(1/5\), so at least \(Q/9\) correct symbols are present. Interpolate a nonzero polynomial in \(X,Y\) vanishing at every collected point, using monomials of \(X\)-degree below \(Q/16\) and \(Y\)-degree at most 2,048. There are more monomials than equations. Substitution of any correct coefficient polynomial for \(Y\) leaves degree below \(3Q/32<Q/9\), hence gives the zero polynomial. Enumerate the roots with the [coefficient recursion used here](one-nonadaptive-batch-of-correlated-physical-gibbs-estimates.md) and check bit coefficients and actual distances. After dividing out the common \(X\)-power at each step, a root at \(X=0\) of multiplicity \(j\) creates a child of specialized degree at most \(j\), so the sum of degrees per level is at most 2,048. The list bound is independent of \(m\).

**Selecting reliable positions.** We use two fixed pairs \((\alpha,\beta)\), each with \(\alpha>\beta+1/100\). Suppose that at least \(\alpha n\) lists contain their true item, and each false item passes a compatibility test with the true item on at most \(\beta n\) positions. True items always agree. Guess a logarithmic number of indices and one candidate from each of their lists. Discard every candidate failing any of these tests. One can deterministically include a guess for which exactly the correct listed items remain.

Here are the cost and existence details. Use the [eight-neighbor graph on \(\mathbb Z_Q^2\), Hoory, Linial and Wigderson, §8, Theorem 8.2](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69). Make the walk half lazy and take a constant power so that its transition \(P\) is positive semidefinite with all nonconstant eigenvalues at most \(1/100\). For a set of measure \(z\), a uniform-start walk of \(r\ge2\) positions stays in it with probability between \(z^r\) and \(z(z+1/100)^{r-1}\). In fact the restriction of \(P\) to the set is positive semidefinite of norm at most \(z+1/100\), by separating the constant part. On the normalized set indicator its quadratic form is at least \(z\). Apply convexity to the \((r-1)\)-st power in its eigenbasis. The bound for the empty set is immediate.

Take \(r\) large enough that \(2048n(\beta+1/100)^r<\alpha^r\). An all-good walk exists which avoids staying wholly inside any one false item's compatibility set. Enumerate all walks and slot choices. There are \(n C^{r-1}2048^r=n^{O(1)}\) trials for a fixed degree bound \(C\). Repetitions are permitted. We need no information about the actual good set to run the trials. The exponents here are large.

**Matrices.** For each first-mode row \(x\) of \(E\), try to decode its received matrix to some \(E A E^\top,\ A\in V_x\), within \(37/200\) relative errors. At most one such matrix exists by (2), since \(2(37/200)<3d^2/2\). List-decode every row by the scalar rule and compare any two row candidates at their transposed entries. If a qualifying matrix exists, at least \(1-(37/200)/(2/5)=43/80\) of its true rows are listed. A wrong candidate differs from the true row by a nonzero scalar word, so can agree with true candidates at a fraction at most \(1-d\) of all positions. The preceding test works with \((\alpha,\beta)=(.53,.502)\).

For each trial with at most one surviving candidate per position and at least \(\alpha n\) surviving positions, solve the linear equations imposing the surviving rows in \(V_x\). There is at most one solution since a nonzero difference has at least \(dn\) nonzero rows. Check the full received distance. Output the matrix if certified and an erasure if none passes. This includes \(x=0\). For every \(x\), even on a badly damaged slice, any output belongs to the required space.

**Tensors.** At overall distance at most \(17/128\), the fraction of true matrices recovered is at least
\[
                 1-\frac{17/128}{37/200}>.28.
\]
A wrong candidate and the true matrix in that position differ by an encoded nonzero member of \(V_x\). Hence they disagree on at least \(3dn/2\) whole rows. Compare positions \(i,j\) by equating row \(j\) in slice \(i\) to row \(i\) in slice \(j\). The test uses symmetry of the *first two* slots of the tensor. It works with \((\alpha,\beta)=(.28,.252)\) since \(1-3d/2=.2515\). With enough surviving positions, solve for \(T\in S\) from those exact slices. A nonzero difference cannot vanish on that many positions by the flattening estimate. Verify the whole dense distance, which gives uniqueness by (2). Thus the computation returns the unique tensor whenever one exists in the radius and otherwise reports failure.

**From a received syndrome to one marked phase.** Solve \(Mz=s\) by elimination, with any fixed solution rule. For analysis let \(e\) be a true short word. In \(z+e\) the homogeneous core equations hold. Each chain repeats the three corresponding dense coordinates on all \(k\) layers. Omitted dense coordinates of this kernel word vanish. Read one layer at a time out of \(z\), filling omitted positions with zero. Its difference from the dense projection of \(z+e\) is the corresponding restriction of \(e\). At least one layer has at most
\[
                  t/k=B/8+D/k\le(17/128)B
\]
errors. Run the dense decoder on every layer.

For every reported dense word \(w\), compute its lift and minimize the weight of \(z\) plus this lift over the remaining kernel choices. This final check matters when another layer happens to decode to a different word. By the [core and chain equations](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md), the primary dense coordinates determine both cores, including the marked wire, the partial sums and every chain. The taps vanish, and each free pair toggles together independently. Minimize separately on each pair. The final circulant has kernel given by the recurrence \(v_{i+2}=v_i+v_{i+1}\) with wraparound. Test its four possible initial pairs. Verify the syndrome and weight on the resulting full word and return its marked bit if the weight is at most \(t\). The light layer necessarily passes this minimization, and all passing layers give the same bit. Use a fixed default on failure, including an inconsistent linear system. This handles arbitrary reached syndromes, including errors inside chains, taps and padding. No signed record of a caller or earlier query path is required.

All loops and linear solves have polynomial clocks also on invalid syndromes. Reversibly accumulate the column syndrome of the active responses in the private seed's Fourier basis, using explicit table scans. Compute the bit, apply its class phase, and erase the computation. Invert the seed transform and supply all future responses using the same seed and class. On every Fourier history through \(t\) calls the missing factor is exactly \((-1)^{h e_p}\). Linearity gives the joint state for the correct class for any entangled caller. The additional Walsh transforms, the \(t\) column lookups and the reversible simulation have polynomial size under the [private gate convention](what-it-costs-to-switch-an-affine-prism-file-in-private.md).

## Boundary and checks

The same decoder handles a known linear subspace of the dense diagonal-zero kernel by checking subspace membership before regular lifting. Even a larger dense kernel with a logarithmic-dimensional diagonal image can be processed by enumerating the polynomially many diagonal cosets, subtracting a representative in each and testing all resulting lifts. This extension requires the stated marker protection. It supplies no such bound on the diagonal image of an arbitrary SAT instance. The [forced-label proof](protecting-a-forced-prism-sign-with-three-tensor-indices.md) excludes rank one on slices retaining a forbidden label. Here every contraction needed for candidate filtering excludes rank one. In a general compatible-label space the total diagonal parity can vanish while the diagonal vector is nonzero. The identity \(x^\top A_x x=0\) then fails at some \(x\). This is a missing step for the general transfer from regular three-check inputs to ordinary SAT.

[Literal regular check](../experiments/check_inner_product_in_one_marked_regular_prism_coordinate.py), aa075bf5. The finite encoder uses all binary forms directly at widths two and four. At width four the 511 nonzero unmarked and 512 marked kernel tensors each gave minimum weight 1,152 in their class, with 15,120 active contractions. The Walsh checks covered 87,380 coefficients through \(m=8\). For width two the 64-bit source has a unique nonzero kernel word of weight 18. After regularization \(D=8,311,\ k=16,622,\ N=1,130,296,\ t=141,287\). All lifted syndromes and all column degrees were checked on the complete matrix. Toggling one free tap pair gave weights \(2,133266,133266,133268\) on the four selected histories. Only check pairs \((61,1213)\) and \((62,1214)\) carry the two input bits, indexed from zero. The minimum marked kernel weight was \(299846>2t\). A single seed through both files gave the expected signs on all eight lifts. The finite controls test the algebraic inputs to the argument, with the asymptotic polynomial bound proved using the larger field encoder above.
