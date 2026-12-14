# Physical stabilizer symmetries and the unique missing three-site state

Iteration 18. A proper site cut of the physical code with at most one shared binary dimension is necessary for two different even logical states to be missing in a three-readout problem. Beyond those cuts, the only possible missing state is fixed by every physical symmetry. The group that acts independently at the physical sites and preserves the code is constructible by ordinary polynomial-time binary linear algebra. In particular an indecomposable locally quaternary-linear three-logical-site code attains **all 36** even logical states, and each has a deterministic polynomial-time physical witness. There are arbitrarily large examples beyond local CSS and all the earlier low-order cuts. [Affine normalization and back-transport](shortened-css-readouts.md) · [Logical port and shared-dimension definitions](symplectic-shore-compression.md) · [Limitation of tests acting through the logical interface alone](transverse-port-flats.md)

## PS-SPLIT. Two missing states expose a physical cut

Take an isotropic binary direction K on n two-bit physical sites, with dimension n−3. Its full logical affine space consists of words a satisfying ⟨a,k⟩=q(k) for all k∈K, modulo K, where q(x,y)=x·y. A logical label is attainable when its physical coset contains a word with no local 11. There are 36 even labels, characterized by q(a)=0. For a shore H write b_K(H)=dim π_H K+dim π_{Hᶜ}K−dim K. This quantity survives invertible changes at individual sites.

Suppose two distinct even cosets a+K and a'+K are both missing. Their union is an even affine isotropic fiber with direction S=K+⟨a+a'⟩, of defect two. By SC-FACTOR's normalization, a product of guard-preserving local affine maps sends this union bijectively onto the words (x,Ax) of a simple graph with two independent affine equations Px=t on the selectors. Since the fiber is impossible, the empty word forces t nonzero and every unit word excludes the label t on individual vertices. The two other nonzero labels u,v=t+u must both occur by rank two. Denote their nonempty vertex classes by X and Y, with all other vertices unmarked.

Here the negative decision of SYM-TWO provides more than a rejection. Every vertex of X is adjacent to every vertex of Y, because a nonedge would give a two-site solution. After removing all X–Y edges, no connected component meets both X and Y: a shortest such path has unmarked interior and restoring its missing endpoint edge gives an induced even cycle of label t. Thus partition the components into shores H and J with X⊆H and Y⊆J. All cross edges are exactly X×Y. The two *homogeneous* equations Px=0 say precisely that |x∩X| and |x∩Y| are both even. Therefore the cross adjacency contributes zero to Ax on both sides. In this local chart the homogeneous direction S is the direct sum of the graph words on H with the X-parity zero and the graph words on J with the Y-parity zero. Since K has codimension one in S, b_K(H)≤1. In the original frame it is the same site cut. If K projects surjectively at every site, each of X,Y has at least two vertices: the homogeneous equation at a singleton class would fix one physical coordinate of every K word.

Consequently a locally surjective defect-three region with b_K≥2 on all proper cuts has at most one missing even logical state. This is a structural bound on the true profile. The earlier response-pair procedure could determine any number of missing states if there were at least two, while leaving an ambiguity when all queried pairs succeeded. The new statement proves when the former case is impossible and recovers a physical decomposition whenever it does occur. The example with adjacency masks (118,225,57,84,205,135,27,50) and probe masks (54,186,13) has minimum shared dimension at least three on cuts with at least two sites per side and locally surjective projections. Direct full-port enumeration finds exactly one missing even logical label. Thus one cannot increase the guaranteed 35 to 36 at this connectivity. [Earlier strict graph and cut](symplectic-shore-compression.md) · [Constructive two-readout path test](affine-tables.md)

The same proof gives a higher-defect variant. At defect e≥2, if a totally even affine (e−2)-flat of logical labels is wholly missing, its physical lift has defect two. Applying the preceding graph argument supplies a cut with b_K≤e−2, as K has codimension e−2 in that lift. If local projections are surjective the two shores again have size at least two. At e=4 a locally surjective code with b_K≥3 on such cuts therefore has a Sidon set of missing even labels in the eight-dimensional binary affine logical space: four distinct even labels with zero sum would form a completely even affine plane. Nonzero pairwise differences give at most 255 possibilities, so there can be at most 23 missing labels.

## PS-ORBIT. A physical change of basis constructs a witness

Let g be a product of local invertible binary maps with gK=K. Put f=11 at every physical site, and define Φ_g(w)=f+g(w+f). This affine map fixes the forbidden pair and preserves the local quadratic at each position, permuting the three allowed pairs. It permutes the full affine logical space: if q(w+k)=q(w) on K then the same is true at Φ_g(w) on gK=K. It sends even labels to even labels and preserves their attainable status.

To decide a target coset a+K moved by this action form its union with Φ_g(a)+K. This is a defect-two even affine isotropic fiber. Normalize it and run SYM-TWO. Any witness belongs to one of the two labels. If needed, apply Φ_{g⁻¹} to return it to a+K. Rejection proves the target impossible. In a region of PS-SPLIT with no small cut a moved target is always attainable: otherwise its whole orbit would contain at least two missing labels. On such a region only even points simultaneously fixed by all available physical symmetries can be exceptional. The method needs no randomness or computation of a witness count.

## PS-UNITS. Recover the whole sitewise linear group

The physically meaningful maps used above require no supplied field structure. Compute the unital algebra
```math
       B=\{(Q_1,\ldots,Q_n)\in M_2(\mathbb F_2)^n:\ QK\subseteq K\}
```
by binary linear equations. Its dimension is at most 4n. Its units are exactly the tuples invertible at every coordinate. Indeed such a tuple is an invertible action on the whole finite physical space, and an inverse is a positive power, hence belongs to B. We give a polynomial construction of a generating set.

For each site project onto B_i⊆M₂(F₂). This is an algebra with at most sixteen elements. Enumerate its maximal proper two-sided ideals and the resulting simple quotients. Pull the kernels of each quotient map back to B and remove duplicate kernels by Gaussian elimination. Distinct maximal two-sided ideals are comaximal; the map to the product of these simple quotients is surjective by the Chinese remainder argument for pairwise comaximal two-sided ideals. For example to isolate one factor, products of elements congruent to one in that factor and zero in each of the other factors give its coordinate idempotent modulo the common kernel.

Write J for the intersection of these pulled-back kernels. Then J²=0. At a site the intersection of all maximal two-sided ideals of B_i is its radical, since the algebra is finite-dimensional over a field. Its square annihilates the faithful two-dimensional representation: a composition series has length at most two and the radical kills every simple factor. Alternatively these claims on B_i can be checked by enumerating the unital subalgebras of the sixteen matrices. Products of two members of J consequently vanish at every site.

Compute a basis of J. The units reducing to the identity in the quotient are generated by 1+j for the basis vectors j, since their product adds radical coordinates. At each simple factor enumerate its units (at most sixteen quotient elements), and use linear equations to lift each such value together with identities at all other factors. Every lift of a quotient unit is a unit: a lifted inverse is inverse modulo J and 1+J consists of units since J²=0. These lifts together generate B*. Construct all the physical maps and their actions on the at most 64 logical labels by elimination. The latter is constant-sized, so the complete orbit and an explicit moving product, when one exists, can be found in polynomial time. The computation includes all sitewise actions; it need not find permutations of the physical sites.

## PS-QUATERNARY. Every even state on an indecomposable quaternary-linear three-site code

If K is preserved by a product Q of local order-three matrices, then Q²+Q+I=0 on the entire physical vector space and on the direction K-perp/K of the logical space. In particular Q−I is invertible on this six-dimensional direction space. The affine logical action Φ_Q has exactly one fixed point, its other orbits having size three. The 36 even logical states form a union of orbits and 36 is divisible by three; the sole fixed point must therefore be odd. Every even label is moved and PS-ORBIT decides it. Equivalently local choices of the two order-three matrices give local F₄ coordinates in which K is linear, allowing individual field conjugations. With all local projections surjective the existing simultaneous linear test also recovers this quaternary chart directly. The more general PS-UNITS solver can be applied without separately detecting it. [Linear recognition equations for the quaternary chart](quaternary-offsets.md)

In the quaternary chart every shared binary dimension is even: restrictions and kernels are quaternary linear spaces. An indecomposable K has no cut with b_K=0. Hence two missing even states would contradict PS-SPLIT, and a missing state cannot constitute an order-three orbit. Every even logical state actually occurs. This applies to arbitrary dense readouts: from the supplied graph and three equations on x compute K={(x,Ax):Px=0}, its affine target, and the local algebra. Work for exact pins can instead start after affine shortening. To generate ordinary graph inputs from these codes, SC-FACTOR's normalization on any supplied even affine coset returns a simple graph and three independent affine readouts with exactly the same guarded solutions. Therefore the witness algorithm operates in the graph's original input measure in either presentation.

A concrete strict nine-site direction has the following three F₄ generator rows, using 2=ω and 3=ω+1, ω²+ω+1=0:
```math
 (1,0,0,2,2,3,1,2,0),\quad
 (0,1,0,2,2,1,0,3,3),\quad
 (0,0,1,1,2,0,3,2,3).
```
The rows are Hermitian-orthogonal including their self-products. The minimal shared dimensions on smaller shore sizes 1,2,3,4 are 2,4,4,6. The sitewise algebra B has binary dimension two and equals the scalar field F₄. It has no nontrivial idempotent, whereas a local CSS chart would make the physical projection onto all first axes an element of B distinct from zero and identity. Thus the previous local CSS test fails. The path solver after the physical order-three action constructs a word in each of the 36 even cosets.

## PS-WIDTH. The quaternary class survives all nontrivial cuts through order five

For arbitrarily large odd n there are three-logical-site quaternary codes with these simultaneous properties:

- every single site has shared dimension two and every pair has shared dimension four;
- every cut with at least three sites on each side has shared dimension at least six;
- the branch-width measured by shared binary dimension is linear in n;
- no choice of separate local binary coordinates makes the direction CSS.

For the proof put n=2t+3. Give the n-space over F₄ the standard nondegenerate Hermitian product, with involution x↦x², and choose a uniformly random totally singular t-space K. Under one quaternary coordinate per binary pair, the binary symplectic form is the trace of this Hermitian form. The binary orthogonal of a quaternary-linear space therefore equals its Hermitian orthogonal: vanishing of the trace against both v and ωv forces the full product to vanish.

Let N(n,t) count the possible spaces. The number of nonzero singular vectors in a nondegenerate m-dimensional Hermitian space is
```math
s(m)=(4^m+(-2)^m)/2-1 .
```
Indeed such a form admits an orthonormal basis by Gram–Schmidt: unless the space is zero it has a vector of norm one, because norm zero identically would force the trace pairing, also on scalar multiples, to vanish. An orthonormal coordinate contributes norm one exactly when nonzero. The even-weight enumerator then gives the displayed formula. Each partial singular j-space has a nondegenerate Hermitian quotient of dimension n−2j in its orthogonal. Counting ordered bases gives
```math
 N(n,t)=\frac{\prod_{j=0}^{t-1}4^j s(n-2j)}
                  {\prod_{j=0}^{t-1}(4^t-4^j)}
         =\Theta(2^{2nt-3t^2}).
```
The constants are absolute for 0≤2t≤n. After removing the powers of two, the denominator factors are 1−4⁻ʲ for j≥1 and the numerator factors are 1+(−1/2)ᵐ−2/4ᵐ for m≥2, drawn without repetition. Both products are bounded above and away from zero.

For each fixed nonzero anisotropic v the probability that K lies in v-perp is N(n−1,t)/N(n,t). For isotropic v the numerator becomes N(n−2,t−1)+4ᵗN(n−2,t). The first term counts spaces containing v. The others project injectively to v-perp/⟨v⟩ and are graphs of linear functionals into its radical line after choosing a vector-space section. Each probability is O(2⁻²ᵗ) for n=2t+3. The expected number of words of weight between one and n/10 in K-perp is at most
```math
 O(2^{-2t})\sum_{1\le j\le n/10}{n\choose j}3^j=o(1),
```
because H₂(1/10)+(log₂3)/10<1. With probability tending to one, every site set X of size at most n/10 has full projection of K (by duality), and supports no nonzero word of K since K⊆K-perp. Thus b_K(X)=2|X| there.

For a fixed larger cut, write x=|X|, y=n−x with both x,y≥n/10. Suppose b_K(X)≤4 and write k,l for the dimensions over F₄ of the spaces supported by the two shores. Then b_K(X)=2(t−k−l). The local deficits x−2k and y−2l are nonnegative and sum to 3+b_K(X)≤7. After choosing the two locally supported spaces, the remaining t−k−l≤2 directions form a subspace of the Hermitian quotient of their orthogonal by their sum, of dimension at most seven. There are only constantly many extensions. The number of bad K is at most a constant times the sum of N(x,k)N(y,l) over these boundedly many deficits. As k=(x−O(1))/2 and l=(y−O(1))/2, division by N(n,t) bounds the probability by
```math
 2^{(x^2+y^2-n^2)/4+O(n)}=2^{-xy/2+O(n)}.
```
A union bound over at most 2ⁿ cuts tends to zero. This proves the first two properties. In any subcubic branch decomposition there is an edge with a side of size between n/20 and n/10 up to rounding: root at a leaf and take a lowest subtree larger than n/10, then its larger child. That edge has shared dimension linear in n by the small-cut calculation.

Finally in a local CSS chart K=U×V. In that chart the scalar ω acts at each coordinate by an order-three binary matrix, both of whose off-diagonal entries equal one. Applying it to (u,0) and (0,v) gives U⊆V and V⊆U respectively. Thus U=V=C is binary self-orthogonal of dimension t. Its number of possible ordered sequences of independent generators is at most the product of 2^(n−j) for 0≤j<t, by orthogonality to the preceding generators. Dividing by |GL(t,2)| bounds the number of C by O(2^(nt−3t²/2+t/2)). Including every local change of coordinates multiplies this by at most 6ⁿ. The result is 2^(n²/8+O(n)), negligible against N(n,t)=2^(n²/4+O(n)). Hence all properties hold simultaneously with probability tending to one. Randomness is used only in the existence proof. Recognition of a physical quaternary symmetry and witness construction on a given instance are deterministic.

## Reproduction

Run `python3 experiments/physical_port_symmetries.py`. The checker constructs actual legal words by graph normalization, a two-label path search, and inverse transport. It recovers cuts of shared dimension at most one in 667 pairs of directly missing cosets on 60 small graph shortenings. It checks the generated physical unit groups against all 428 units on 20 small codes. It verifies the nine-site strict example and the singleton missing representative in the eight-site sharpness example, which has only the identity physical unit. A second locally surjective nine-site quaternary example has exactly 30 attained and six missing even states, demonstrating the role of indecomposability in the universal positive statement. Finally the same constructive algorithm returns witnesses for all 36 even labels on a 27-site input without enumerating its 24-dimensional physical binary direction. [Executable finite checks](../experiments/physical_port_symmetries.py)
