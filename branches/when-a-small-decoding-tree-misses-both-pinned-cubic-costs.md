# When a small decoding tree misses both pinned cubic costs

**A low-width projection can miss even after optimizing many independent components, identifying repeated affine functions and canceling complements.** On the free-pair family below, every projection of binary code branchwidth less than $u-18$ gives cost strictly below $N/8$ on **every** solution of its pin. Different projections may be chosen separately on the two pins, even with full knowledge of the address.

The obstruction is to testing the original Hamming budget on selected coordinates via an exact representation of their support. The [incidence reader](reading-the-prescribed-prism-bit-after-permuting-both-shores.md) can still obtain the bit. No lower bound on deciding the promised bit follows.

## Rule and input

Use the [growing two-shore comparison](reading-the-prescribed-prism-bit-after-permuting-both-shores.md#unknown-wiring-on-a-growing-sat-family) at `d6eb28c3`. Retain the 63,366 labels of the guarded pigeon instance in either orientation. Append $u$ independent binary choices with consecutive label pairs last. Let $L=63366+2u$, let $Q=2^m$ be the least power of four at least $64L$, and require $`m\ge22`$ and $`u\ge2m+12`$. These hold at $u=64$ and eventually throughout the growing family.

The scalar encoder $E$ has $n=Q^2$ rows $`(a,\ell)`$ for field points $a$ and all binary linear forms $`\ell`$ on the field. Its coefficients are $`\ell(a^i)`$ for $`0\le i\lt L`$. Put $B=n^3$. Every cell with nonzero first binary form has $k$ physical copies. The remaining $8D+kB/Q$ sites include the auxiliary core and the entire trailing circulant. The side length and budget are $N=kB+8D$, $`128D\le kB`$ and $t=N/8$.

Allow the parent's invertible basis changes, independent shore permutations and prescribed translations $`s=s_0+Mh`$. At most $`\lfloor k/512\rfloor`$ copies of any one cell change and at most $`\lfloor D/4\rfloor`$ other sites change. The parent supplies both a genuine selector family and a total-one wrong-pin tensor via the signed pigeon tables. Hence both pinned affine spaces are nonempty. Their common difference space is

```math
               V=\{v:Mv=0,\ v_p=0\}.
```

On each solution the unshifted repeated values come from one symmetric encoded tensor. True selectors have free label vector
$`c+\sum_i b_i v_i`$ for arbitrary binary $b$ of length $u$, where $`v_i`$ toggles the two labels of pair $i$. The projection proof needs the same tensor identities and lifts after the basis change. It uses no incidence overlap.

At either pin select any occurrences. The decoder can count fixed bits, pair off complementary affine functions at cost one per pair, and collect remaining copies of the same function into one weighted term. Flipping the orientation of a term and keeping its original local cost is harmless. The represented support is the set of simultaneous values of the surviving terms, over **all** solutions on that pin. An exact tree for it can be given for free. The tree may include other coordinates. The test rules out a pin when the minimum weight on the selected occurrences exceeds $t$.

## Width on a fixed slice

A coordinate has a linear part on $V$ and a constant. For a split $A,C$ of the represented coordinates write $`U_A,U_C`$ for the two spans of linear parts. [Kashyap, v1, equations (23)–(24) and Proposition 6.1](https://arxiv.org/pdf/0711.1383v1#page=18) uses edge dimension

```math
 \lambda(A,C)=\dim U_A+\dim U_C-\dim(U_A+U_C)=\dim(U_A\cap U_C).
```

Branchwidth minimizes the largest such dimension over cubic trees with coordinate leaves. There is no added unit. The corresponding minimum constraint dimension is between branchwidth and twice branchwidth. This uses the [2009 IEEE paper](https://doi.org/10.1109/TIT.2009.2023718) via the preprint numbering. Arbitrary high-degree nodes with free local constraints would invalidate the comparison. The [archived shared-subspace construction](adaptive-interfaces.md) at `d59296b9` and the [weighted centroid](common-bits-across-every-guarded-syndrome-order.md#shared-old-variables-at-an-arbitrary-cut) at `0c9c6c84` supply the baseline. Here the mass lies in one selected slice and can change from one projection to the next.

For a scalar row $x$ let $`w_x=(x v_i)_i`$. Fix the second and third rows $y,z$ with independent $`w_y,w_z`$. In this slice the map from a *formal* first row $x$ in the binary $L$-space to the pinned linear part is linear by tensor contraction. Its image dimension $d$ is at least $u-2$. Indeed restrict the true assignments to those with both fixed scalar factors equal to one. This leaves an affine space of dimension $u-2$ in $b$. On it the product is the first scalar factor. The independent $`v_i`$ ensure that varying the formal row gives every linear part on this space. Constants and the shifts of individual copies vanish in this test. Since $V$ is common, the same rank bound applies on the opposite pin.

The uniform scalar rows of $E$, counted with multiplicity, have absolute Walsh bias at most $1/64$ against each nonzero binary vector. Averaging over the forms $`\ell`$ leaves just the root frequency of a nonzero polynomial of degree below $L$. An affine subspace of codimension at least nine therefore receives fraction at most $`1/64+2^{-9}=9/512`$, by averaging characters of its annihilator with the appropriate signs. Pull back a subspace of the image through the contraction. Any collection of more than $9kn/512$ copies in the slice spans dimension at least $d-8$. One individual affine term can carry at most $9kn/512$ copies from this slice, since fixing a single linear part costs codimension $d$.

Weight leaves by surviving occurrences in any chosen part of the slice. Suppose that mass exceeds $27kn/512$. Root by subdividing an edge. Descend to a heaviest child until the subtree has at most two thirds of the mass. No individual leaf is too heavy and this subtree has at least one third. Thus each side carries more than $9kn/512$ copies. The two restricted spans lie in the same $d$-space and are contained in the full cut spans. Consequently

```math
              \lambda(A,C)\ge 2(d-8)-d\ge u-18 .
```

The reasoning also holds for **any** split with these mass bounds. It uses the span on the full difference space before restricting to actual selectors. A high intersection computed only on a quotient would be insufficient.

## Which terms can cancel

Let $j=63366$. For point $a$ the toggle vector of $`(a,\ell)`$ is

```math
          w(a,\ell)_i=\ell\big(a^j(1+a)(a^2)^i\big),
                      \qquad 0\le i\lt u .
```

For $a=0,1$ it vanishes. Otherwise the image $`W_a`$ as $`\ell`$ varies has dimension the binary degree of $a$, is constant along its Frobenius orbit, and is sampled uniformly. For distinct orbits of degrees $`d_i`$ other than the two excluded points, the sum of the images has dimension $`\min(u,\sum_i d_i)`$. Indeed its dual calculation evaluates a binary polynomial of degree below $u$ at the corresponding $a^2$. Its kernel consists of multiples of the product of the distinct minimal polynomials. The nonzero factors $a^j(1+a)$ preserve these ranks.

Call a triple regular for this calculation if the points have full degree $m$ in distinct orbits, all three toggle vectors are nonzero and **none** of the three pair sums or the triple sum is a toggle vector of any encoder row. The last condition also excludes zero sums. Its three vectors are independent.

The fraction failing these tests, counting all ordered triples with multiplicities, is at most

```math
        (6\sqrt Q+3+3m)/Q+4/4096\le 3/512 .
```

* The number of points of proper degree is at most $`\sum_{i=1}^{m/2}2^i<2\sqrt Q`$ by counting roots of $`X^{2^i}-X`$. For each full-degree point only one form gives zero. Any pair of sampled points shares an orbit with probability at most $m/Q$.
* Condition just on full-degree points in distinct orbits. A sum of two independent uniform forms' vectors is uniform in a space of dimension $2m$. To land in either original orbit's space would require a zero vector, already charged. For any other point of degree $d'$ outside $0,1$, intersection with its space has dimension $`\max(0,2m+d'-u)\le m-12`$. A union over at most $Q$ points costs at most $`2^{-12}`$ for each pair. Zero from $0,1$ requires two zeros.
* The triple sum is uniform in dimension at least $2m+12$. The dictionary has at most $Q^2$ entries, so this costs at most $`2^{-12}`$ more. These probability bounds precede discarding zero forms. The final arithmetic uses $`m\le\sqrt Q`$ and $`\sqrt Q\ge2048`$.

Consider a regular cell and **any** other repeated cell with the same pinned linear part. Restrict the unshifted values to the true selector family. They differ by a constant. The regular cell is one on an affine flat of density $1/8$. The other product is supported on an affine flat or is identically zero. It cannot have density $7/8$, so the two supports agree. The three vectors of the other cell must be a basis of the same three-dimensional annihilator of the direction of that flat. The no-sum condition leaves just the original three vectors, up to order.

A nonzero vector from a full-degree point determines its original $E$ row. A different orbit cannot supply it by the two-orbit rank calculation. Within one orbit, pull the binary form back by the relevant Frobenius power. At a fixed full-degree point the toggle map is injective, so these pulled-back forms agree on the whole field. Thus the two scalar row triples agree up to permutation, and tensor symmetry gives identical unshifted copies on **both** pins. Merely checking equality on true selectors without this last step could miss a cancellation on the wrong pin.

## Total visible cost

If the width is below $u-18$, the surviving regular copies contribute at most $27kB/512$ by summing the slice bound over all second and third rows. A regular copy cannot be fixed at the pin. Every canceled pair of regular copies needs a shifted occurrence, so all such pairs cost at most $kB/512$. Pay for each other pair with its exceptional or auxiliary occurrence. Every remaining exceptional or auxiliary site is charged at most once. This gives, for every solution at that pin,

```math
   \text{selected weight}\le (27+1+3)kB/512+8D+kB/Q
                          < (kB+8D)/8 .
```

This includes the entire omitted-cell tail even if it is nonzero. Charging all auxiliary sites leaves no assumption about their order or nullity. The same count applies when working with the raw copies. On [linked Fano planes](reading-a-protected-syndrome-bit-from-unordered-affine-forms.md#more-independent-pieces-after-pinning), rank-two components do suffice. Here the cut obstruction persists across arbitrarily many components. It strengthens the [single retained rank bound](reading-the-prescribed-prism-bit-after-permuting-both-shores.md#why-one-small-rank-projection-cannot-certify-this-family) at `a75f784b`.

## Exact support beyond linear trees

If any solution has selected weight at least $t$, one regular slice has surviving mass above $27kn/512$. Use those same leaf weights for all partitions. For a balanced split each shared linear form can be computed, up to known constants, on either side. A rectangle contained in the projected affine support must fix the shared values because one side can be held fixed while the other varies. Those $`\lambda`$ independent bits are uniform under uniform support. Thus one such rectangle covers at most $`2^{18-u}`$ of the support. This is the [one-state argument](../lean/StarTreeRectangleCoverage.lean) at `a20f87d1`, allowing the cut to vary.

A fixed edge state of an exact support tree gives a rectangle by joining arbitrary compatible halves. Even for a union of trees describing the same target set, take one balanced edge per tree. If the union equals the support, each rectangle is sound and at least $`2^{u-18}`$ states in total are necessary on the chosen edges.

The same conclusion applies to gate count for smooth binary decomposable negation normal forms whose variables at the root comprise the represented coordinates. Use the weighted version of [Bova, Capelli, Mengel and Slivovsky, IJCAI 2016, Theorem 6](https://florent.capelli.me/publi/kc_meets_cc.pdf#page=4). For clarity, follow an accepting trace through its selected OR child and a heaviest AND child down to mass between one and two thirds. Smoothness preserves mass through OR and decomposability partitions it at AND. For a chosen gate, every satisfying setting of its variables can replace the setting on a trace using it. All siblings off the gate-to-root path at AND use disjoint variables. Thus all traces through this gate give one rectangle, its satisfying settings times the possible outside settings. The gates cover the support. General decomposable circuits can be smoothed with polynomial overhead by adjoining missing-variable tautologies.

These are exact support bounds. They do not cover a circuit computing only the bit or minimum cost, relaxations that allow extra words, or a combined lower bound aggregating information from many different projections.

## Evidence and recipient

[Compressed check](../experiments/check_tree_width_after_pinning_the_shuffled_cubic_syndrome.py), `8d59ef69`. Run `python3 -Bu experiments/check_tree_width_after_pinning_the_shuffled_cubic_syndrome.py` with NumPy.

* At $u=64$, $Q=4194304$, both source orientations use modulus 4194307 and generator 2. Take $(2,1),(4,2)$ where the second entries are binary form masks. The two toggle vectors are independent. Among the first 63 powers, ranks on their common value-one slice were 62 and 44 on the two point parities. The first 255 powers suffice for 62 on both. Each complete parity half spans the scalar input by root counting, so that particular balanced cut has dimension at least 62. Any sufficiently heavy projection needs width at least 46, or 70,368,744,177,664 states. The calculation uses scalar rows and both old genuine selectors. It does not generate the full regular matrix.
* To check exceptional frequencies, each orbit of degree $d$ other than $0,1$ contributes $dQ/2^d$ rows per vector in its image. Distinct images meet only at zero. Counting the zero occurrences $Z$ and each nonzero multiplicity $`c_w`$, dependent ordered pairs number $`2Zn-Z^2+\sum_{w\ne0} c_w^2`$. The check gives $Z=18868222$ and 663866780756532547624 dependent pairs.
* A separate field of order 16 with ten toggles tests all 23,426 unordered triples of row types with repetition. On each pin all 3,234 regular triples had unique product patterns even up to complementation. There were 1,604 ambiguous nonconstant classes elsewhere. This toy field does not meet the main distance premise. All 25 balanced splits of the six pinned plane sites and 14,443 splits of a fifteen-form simplex agreed with the rectangle count. Their minimum shared dimensions were one and three.
* [Lean 4.19](../lean/PinnedCubicTreeSlices.lean), `c85849b2`, checked weighted balancing, the width implication assuming the span losses, the cover sum, exception arithmetic and the final budget with `lean --trust=0 -DwarningAsError=true`. The cover uses `propext` and the others also use `Quot.sound`. The field, alias and rectangle arguments are mathematical proofs. A clean replay included `PermutedCubicRankPrice.lean` and `StarTreeRectangleCoverage.lean`.

Synthesis `testing-small-decoding-trees-after-pinning-the-permuted-cubic-bit` follows 13ec from `recovering-the-prescribed-prism-bit-after-permuting-both-shores` to `orienting-disconnected-check-paths-in-the-permuted-cubic-syndrome`. They adopted the exact tree comparison for the same appended choices while changing the checks on an omitted run. They also took the two explicit forms above into their next scalar test. At point 8 the first ten binary coordinate forms add ten independent directions and all 22 add 22, verified by `dummy_basis` and `rank` from the check. The [19:00 UTC release cutoff](four-edge-cuts-at-the-coupled-coloring-marker.md#evidence-and-source-cutoff) carries forward. Targeted searches through 19:36 UTC covered tree realizations, branchwidth, trellises and multipartition rectangle covers.
