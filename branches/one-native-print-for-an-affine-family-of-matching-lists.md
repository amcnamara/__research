# One native print for an affine family of matching lists

On the sign-balanced Boolean compiler with \(G\) gates, suppose an injective binary affine parametrization of its feasible matching lists is given. Both original five-row printers at \(t=2^{-256}\) admit an unconditioned extension of size \(O(G(\log G+p))\) whose projection has reverse second moment at most \(\exp(2^{-p})\) against the original matching conditional. Conditional on membership, the projection is exactly the original full microscopic law. The construction gives the exact partition and an exact expected-polynomial-time draw of the **entire augmented print**. The size holds at every affine dimension when the supplied family is exhaustive, and even when it is any inclusion-maximal affine family of realizable matchings. For a general supplied subfamily the construction uses an additional term depending on its dimension and codimension, given below. The nearby input-only collision penalty uses quadratic size on some of the same unique-list examples. [Original flat compiler](flat-native-weights-on-boolean-matching-explanations.md) · [Lower and upper size bounds for one known list](how-many-rows-make-a-matching-explanation-visible.md)

## Input and cancellation of the original source weights

There are \(s=1792G\) proper signed source rows on \(n\) named raw bits. Row \(i\) has incidence vector \(A_i\) and received parity \(b_i=1+\#\{\text{negative literals}\}\pmod 2\). The error list is the vector \(e(x)=Ax+b\), of rank \(\rho=\operatorname{rank}A\) in its linear part. The public input consists of an origin \(e_0\) and the columns of an injective map \(C\), describing
\[
                 \mathcal L=e_0+C\mathbb F_2^d .
\]
Every listed vector must be the error set of a raw word and its erroneous rows must have pairwise disjoint supports. Both promises can be checked in polynomial time without enumerating the family. Reduce the raw equations carrying all \(d+1\) affine right-hand coefficients. A vanishing left side must carry zero on every coefficient. At each raw site discard identically zero error forms. Two remaining forms can avoid being simultaneously one only when they are complementary. Indeed different nonzero linear parts are independent over \(\mathbb F_2\), and a constant one forces every other form to be zero. These tests and a rank test for \(C\) certify the supplied subfamily. Exhaustion of all matchings is a separate input promise.

Write \(H_j\) for the fixed-anchor private table at \(j\) true literals, excluding the factor two for the closing pad. Let
\[
      O=H_1^3H_3,\qquad E=H_0H_2^3,\qquad r=E/O<2^{-252}.
\]
Keep the base rows in their original order. For each append its other seven sign patterns on the same scope, giving all eight corners once. The integrated product per old scope is \(EO\), independently of its raw bits and the common anchor. Given an old raw word and the anchor, all of its original private blocks retain their literal conditional kernels. This uses private names distinct across rows. On the original compiler every matching raw word already has histogram \((4,1332,12,444)G\). Its weight at fixed anchor is \(2^sE^{4G}O^{444G}\). Therefore cancelling the old raw likelihood on the entire cube preserves all relative raw weights within the promised union. The absolute original partition of this union is
\[
                 2^{s+1+n-\rho+d}E^{4G}O^{444G}.
\]
This step uses the flatness hypothesis. A varying original likelihood within the desired union would require its own comparison. [Numbered private contraction](the-full-five-row-partition-and-its-quartic-parity-bound.md) · [Literal histogram and matching fibers](flat-native-weights-on-boolean-matching-explanations.md)

## Two lists and the general selector construction

Retain a basis \(I\) of the **original rows** of \(A\), considering all coordinates with constant error form first. Given a selector \(z\), enforcing \(A_i x=b_i+e_{0i}+C_i z\) at those \(\rho\) original triples is equivalent to enforcing every row, by the verified consistency of the affine right sides. For a fixed selector all \(\rho\) raw row parities can instead be prescribed arbitrarily, with exactly \(2^{n-\rho}\) realizations each.

For two lists use one selector. A constant coordinate needs one orbit of four proper signed ternaries on its three old bits, repeated \(B\) times. Use the four forbidden corners of parity opposite the desired raw parity. The resulting weights are \(O^B\) on agreement and \(E^B\) on disagreement. A moving coordinate is a four-spin parity on three old names and the selector. With a fresh mediator, favor even parity on the first two old bits and the mediator, and the desired right side on the remaining old bit, selector and mediator. Put \(q=r^B\). Summing both mediator bits gives \(O^{2B}(1+q^2)\) on agreement and \(2O^{2B}q\) on disagreement. The same two normalizers apply to both selectors and every old triple, including after the original private names are restored.

More generally let \(k=\rho-\rho_0\), where \(\rho_0\) is the rank of the rows whose error coordinates are constant on \(\mathcal L\). The \(k\) moving basis rows contain \(d\) independent selector forms. Use these forms as the \(d\) public selector coordinates in the extension. For a retained row of coefficient weight \(w_i\), use a chain of \(L_i=1+w_i\) proper ternary parities on its three original and \(w_i\) selector bits, with \(L_i-1\) private mediators. The first constraint sets a mediator to the parity of two leaves. Merge each subsequent leaf into a fresh mediator until three names remain, and impose the final ternary with the row's right side. Each mediator belongs to just this row. Put \(M=\sum_i L_i\). The \(d\) independent selector forms now have weight one. Every remaining moving row has weight at most \(d\), so
\[
                         M\le \rho+d+d(k-d).
\]
No list is enumerated. Each four-sign orbit is printed \(B\) times.

Let \(f\in\mathbb F_2^M\) record which elementary ternary checks fail. For **every** \(f,z\), XOR the flags in each chain and correct that row's right side by their parity. Exactly \(2^{n-\rho}\) old words solve the resulting equations. For each, the intermediate values are determined consecutively by the individual flags. This accounts for every incorrect internal assignment, including two faults that leave both endpoints correct. Thus all elementary flags are independent with odds \(q\) in the normalized raw extension, and \(z\) is independently uniform. At fixed old word and selector the chain sum, divided by \(O^{BL_i}\), is respectively
\[
       \frac{(1+q)^{L_i}+(1-q)^{L_i}}2,\qquad
       \frac{(1+q)^{L_i}-(1-q)^{L_i}}2
\]
on a correct or incorrect endpoint parity. In particular conditioning on a specified correct list and its selector gives exactly that list's original conditional.

## The complete physical law and its projection

There are \(N=8s+4BM\) ordinary signed ternaries. Conditional on the flags, the joint selector, raw word and mediator fiber has \(2^\kappa\) points, where \(\kappa=n-\rho+d\). Summing also the private sites, closing pads and the single common anchor gives the exact unconditioned partition
\[
                 Z=2^{N+1+\kappa}(EO)^s(O^B+E^B)^M .
\]
The formula is computable with polynomial bit cost at the fixed native strength. Draw the independent rational flag coins, a uniform selector and a uniform affine solution for the old bits. Fill every mediator by its own flag and draw the common anchor and the private kernels of every printed row. All steps use exact arithmetic with expected polynomial fair-bit cost. The original ordinary clauses contribute exactly one violated corner per eight-row batch, and a failed parity costs exactly \(B\) ordinary clauses. Hence the augmented raw minimum is \(s\), attained by every zero-flag solution. The five-row minimum extension preserves that value. [Native minimum completion](sat-loss-at-five-row-private-junctions.md) · [Executable row stream, partition and full draw](../experiments/affine_matching_lists_in_one_native_print.py)

Let \(Q\) discard the new names and retain precisely the old raw names, the common anchor and all the original private names. Let \(P\) be the true old conditional on \(e(x)\in\mathcal L\), and \(V=\operatorname{im}C_I\) in the retained row coordinates. The row parities relative to the offset have law \(C_I z+F\), where \(F_i\) is the XOR of chain \(i\)'s flags. The distribution is invariant under translation by \(V\). Membership is exactly \(F\in V\). Conditional on membership each requested list is equally likely and each old raw kernel fiber is uniform. Given the old word and anchor the private kernels are unchanged. Thus \(Q(\cdot\mid e(x)\in\mathcal L)=P\), and the exact success probability is
\[
 \pi=2^{-(\rho-d)}
       \sum_{h\in V^\perp}
       \left(\frac{1-q}{1+q}\right)^{\sum_{i:h_i=1} L_i}.
\]
This identity follows by summing the binary characters of \(V^\perp\). The sampler and its cost bound require no evaluation of this sum. Total variation is \(1-\pi\). Both the maximum density ratio and \(\sum P^2/Q\) equal \(1/\pi\), including for atoms specifying every original private bit. Since all flags zero is sufficient, \(\pi\ge(1+q)^{-M}\). For \(p\ge0\) choose \(B=\max(1,\lceil(\operatorname{bitlength}(M)+p)/252\rceil)\). Then \(Mq\le2^{-p}\). The two-list print uses \(O(G(\log G+p))\) rows. In general the selector construction uses \(O((G+d(k-d))(\log G+p))\) rows since \(k\le\rho=O(G)\).

## Constant rows suffice for every maximal affine family on this compiler

Fix all coordinates that are constant on \(\mathcal L\). Among realizable error lists these conditions define an affine set \(\mathcal U\) of dimension \(k=\rho-\rho_0\) containing \(\mathcal L\). On the flat compiler **every member of \(\mathcal U\) is a matching**. Each clean row is identically correct on \(\mathcal L\). In each crossing quartet the possible error vectors on \(\mathcal L\) are unit vectors, exactly one per group. An affine set of unit vectors has at most two elements, since the sum of three distinct units has weight three. All other addresses have been fixed to zero. For every raw assignment, the XOR of the four raw row parities in this quartet vanishes (each site occurs twice), while the received table is odd. An arbitrary raw preimage of \(\mathcal U\) must therefore select exactly one of the at most two remaining addresses. Distinct crossing groups occupy disjoint raw fibers by construction. Together with the fixed clean rows this proves the assertion.

Consequently \(k=d\) for every exhaustive or inclusion-maximal affine family. For an arbitrary supplied family the equality test \(k=d\) certifies that these constant coordinates suffice. Keep only a basis of their \(\rho_0=\rho-d\) original triples. Use direct parity orbits, with **no selectors or mediators**. Every flag vector has \(2^{n-\rho_0}=2^\kappa\) raw preimages. The partition and sampling formula apply with \(M=\rho_0\), and now \(\pi=(1+q)^{-\rho_0}\) exactly. The ordinary row budget is
\[
                    8s+4B(\rho-d)=O(G(\log G+p)).
\]
The native prints use 19 or 25 clauses per ordinary row. For fixed accuracy the order \(\Theta(G\log G)\) is sharp as \(G\) grows, by the clean-pivot lower bound for any augmentation assigning even inverse-polynomial mass to a matching. The input-only three-channel collision construction can need \(\Theta(G^2)\) rows on unique-list chains. The present result attains the optimal order throughout the public exhaustive affine family, including unbounded dimension and exponentially many lists. It leaves the construction for an arbitrary Boolean matching sector without a list description open. [Comparison on the same gate source](how-many-rows-make-a-matching-explanation-visible.md)

The old raw verifier sees loss \(4G\) on every requested member, below its cutoff \(3s/32\). If the enlarged ordinary source is itself to admit a word below \(3N/32\), use \(B\ge4\) as well. In both assemblies \(M\ge306G\), the rank of the constant clean equations. Hence \(BM\ge2s/3\) and the explicitly attainable minimum \(s\) is below the enlarged cutoff. This extra requirement costs only a constant factor. With \(B=1\) on the one-gate compact fixture the minimum \(1792\) exceeds \(3(15572)/32\). The two verifier scopes give different finite tests. [Clean rank calculation](how-many-rows-make-a-matching-explanation-visible.md)

## Literal controls

Run `python3 -B experiments/check_affine_matching_lists_in_one_native_print.py` and `python3 -B experiments/check_flat_literal_corners_on_matching_gates.py`. The first checker sums the true four-corner rows in 128 four-spin cases. On three disjoint signed toy rows it exhausts all 32,768 raw, selector and mediator assignments and all 128 possible fault vectors, checking the exact conditional chain tables and four absolute native partitions. Twelve complete microscopic proposal atoms are scored against the exact partitions at three temperatures. The toy tests use the unconditioned orbit algebra. Preservation of the original matching weights is tested on the actual flat compiler.

The connected tautological gates \(0=x_j\mathbin{\rm AND}0\) have all \(2^G\) lists. A dense invertible recoding at dimensions \(1,2,4,8,16\) gives \(\rho=310G,\ \rho_0=309G\), with 15,572 ordinary rows per gate for the tested precisions. Requiring even parity of the \(G\) independent wires leaves all constant coordinates unchanged. At \(G=2,4,8,16\) the rank test detects the extra admitted lists and the selector construction restores the requested subfamily, with a longest chain of \(G\) elementary factors. All six pairs among the four distinct AND lists are maximal proper affine families and pass the constant-coordinate test. Four complete cold draws on the actual gate, across both assembly methods and both printers, score 1,370,688 native clauses and retain all original private letters. Additional sparse-name controls cover both an unconstrained print and a three-repetition direct check. [Full checks](../experiments/check_affine_matching_lists_in_one_native_print.py)
