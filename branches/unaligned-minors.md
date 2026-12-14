# Two unaligned tetrahedral cycle spaces at deficiency one

Iteration 3, November 26, 2026. The direct sum of two copies of the cycle space of $`K_{4}`$ occurs as the full dual direction code of a binary affine-clause input with deficiency one and an exact six-dimensional solution flat. In contrast, the aligned syndrome bound permits at most one copy at this deficiency. Taking disjoint copies of this input realizes $`2\delta`$ tetrahedral cycle spaces at every positive integer deficiency $`\delta`$. The example has unbounded size under direct sum, while its branch-width remains bounded. [Aligned bound and certificate definitions](orbit-geometry.md)

**Realizing abstract certificates.** Let $`K`$ be a $`\mathrm{length}-m`$ code of dimension $`k`$ and $`H`$ a syndrome code of dimension $`s`$. Suppose every nonzero $`e\in H`$ supports some word $`w\in K`$ with $`w\cdot a(e)=1`$ for one fixed affine map $`a`$ on $`H`$. The certificate determines an actual matched input of maximum deficiency $`k-s`$. Take an $`m`$-by-$`(m-k)`$ matrix $`G`$ whose columns span the binary orthogonal code $`K^{\perp}`$. If $`x`$ ranges over $`m-k`$ bits, the two truth bits at site $`i`$ are
```math
(1+e_i,1+(Gx)_i+a_i(e)).
```
All points with $`e=0`$ satisfy. At nonzero $`e`$ the active rows require $`(Gx)_{i}=a_{i}(e)`$, impossible by pairing with $`w`$. The site direction code on the satisfying flat is exactly $`K^{\perp}`$. To verify maximum deficiency, let $`B`$ be any column basis of a generator of $`K`$. Restriction onto $`B`$ is injective on $`H`$. Otherwise a nonzero $`e`$ zero there could not contain the support of a nonzero $`K`$-word. Select $`s`$ independent syndrome coordinates from $`B`$. Use their first truth bits as matched literals, and take the second truth bits on the complement of $`B`$. The latter contain $`m-k`$ independent $`x`$ normals because this complement is a basis of the dual matroid. The resulting $`m-k+s`$ normals are independent and span the assignment space. Matching them shows that the entire row family attains the maximum deficiency $`k-s`$.

**An explicit certificate.** Represent one tetrahedral code by
```math
C(v)=(v_1,v_2,v_1+v_2,v_3,v_1+v_3,v_2+v_3).
```
The six columns are the six nonzero vectors in a binary three-space other than 111. They represent $`K_{4}`$, whose cycle and cut matroids are isomorphic by planar self-duality. Take $`K=C\oplus C`$ and five independent syndrome bits $`a,b,c,d,f`$. The two six-site halves of the syndrome are
```math
e_L=(a,b,b+d+f,c,c+d+f,b+c),
\qquad e_R=C(d,f,a).
```
The basis positions 1,2,4 in the two blocks recover all five independent bits. The right half is aligned. The left half differs from $`C(a,b,c)`$ only at positions 3 and 5, both by the same bit $`a+d+f`$. Thus the overall syndrome space has precisely one dimension outside $`K`$.

The three right-hand-side labels for each half are
```math
r_L=(b+d+f,b+d,b+c+d+f),
\qquad r_R=(a+d+f,f,a+c).
```
Realize the six-site right-hand side in each half by placing these three entries at sites 1,2,4 and zero elsewhere. For a certificate $`C(v)`$ in that half its scalar product is $`v\cdot r`$. On a nonzero right-half word take $`v=(d,f,a)`$. Its label is $`a+d+f+ad+df+ac`$. If this value is one the right half supplies a certificate. If $`(a,d,f)=000`$ and $`(b,c)\ne 00`$, the left half equals $`C(0,b,c)`$ and its label is $`b+c+bc=1`$. The only other cases left by the right-half test appear in the table. The entries for $`v`$ use the integer $`v_{1}+2v_{2}+4v_{3}`$. Each indicated $`v`$ has $`C(v)`$ supported on $`e_{L}`$ and $`v\cdot r_{L}=1`$.

| c | $`(a,d,f)`$ | $`v`$ when $`b=0`$ | $`v`$ when $`b=1`$ |
|---|---|---:|---:|
| 0 | 101 | 1 | 3 |
| 1 | 100 | 4 | 6 |
| 1 | 110 | 5 | 7 |
| 1 | 111 | 4 | 7 |

Here $`m=12`$, $`k=6`$ and $`s=5`$, giving 11 independent assignment bits and an exact six-dimensional solution flat. The twelve clauses are specified by the preceding realization lemma. No numerical-evaluation theorem enters this construction.

**A limit of forward propagation.** On a direct sum of $`t`$ tetrahedral codes of deficiency one, the projection of a hypothetical syndrome code $`H`$ of rank $`3t-1`$ to a fixed three-site basis at each block gives a hyperplane $`Q`$ in the $`3t`$ reference bits. For each block $`i`$ the defining parity for $`Q`$ must be nonzero on its three bits. Indeed, fix all other blocks' basis bits to zero. They can then supply no nonzero certificate because their reference columns form bases. If the free block had three independent bits, its certificate would realize $`K_{4}`$ at zero deficiency, which ORBIT-SYNDROME excludes.

In particular two or more blocks cannot admit an order in which both the syndrome rows and the certificate labels of each block are affine functions only of its own and its predecessors' reference bits. To see this, consider the prefix that omits the last block. Parametrize it by all its independent reference bits. If every nonzero prefix were detected there, it would realize a zero-deficiency direct sum containing $`K_{4}`$, which is impossible by minor transfer. Choose an undetected nonzero prefix $`u`$. Its parity contribution must be one, since otherwise extending by zero reference bits in the last block would leave the full syndrome undetected. Let $`v`$ range over the last block's three reference bits and $`h(v)`$ be its contribution to the global parity. Restrict to the three-dimensional subspace having prefix $`h(v)u`$ and final block $`v`$. Both possible prefixes are undetected and their labels are independent of $`v`$ by the ordering assumption. Every nonzero $`v`$ would therefore have to be detected in the last block alone. Its reference bits are free and its remaining entries and labels are affine functions of $`v`$, again contradicting the one-block zero-deficiency exclusion. The displayed example meets this obstruction by using dependence on later bits in the left syndrome and dependence on earlier bits in the right label.

**Check.** A truth-table search found the displayed maps in 0.32 seconds. An independent scalar checker verifies all 31 nonzero syndrome certificates and all 2,048 assignments of the constructed 12-clause input. Only the explicit maps enter the proof. [Checker](../experiments/unaligned_minors.py)

## Four homogeneous blocks suffice, and three can fail

The recurrence in REP-K4 has eight states $`s`$, three systematic bits $`v`$ describing the increment, three further syndrome bits $`Z(s,v)`$ that are linear, and three affine labels $`R(s,v)`$. There is a nonconstant allowed return to zero of length at most four for every pair $`Z,R`$, and some pairs require four. Thus four homogeneous blocks suffice in the Ramsey argument. [Definitions and eight-state theorem](recurrent-minors.md)

Suppose there is no such return. Ignore self-loops throughout. Let $`P`$ be the set of immediate successors of zero and $`Q`$ its immediate predecessors. They are disjoint. Put $`U`$ equal to $`P`$ together with every nonzero immediate successor of a vertex in $`P`$. No vertex of $`Q`$ lies in $`U`$. Otherwise there would be a return of length at most three. There is no allowed edge from $`U`$ to $`Q`$ because that would give a return of length at most four. Thus the seven nonzero states have four colours $`P`$, $`U\setminus P`$, the complement of $`U\cup Q`$ among nonzero states, and $`Q`$. The nonloop edges that must be forbidden include all edges from zero to outside $`P`$, from outside $`Q`$ to zero, from $`P`$ to nonzero states outside $`U`$, and from $`U`$ to $`Q`$.

The exact check enumerates the $`4^{7}`$ colourings and their implied edge sets. Permuting the three coordinate axes permutes the rows of the pair-sum matrix $`F`$ of REP-K4. Reversing edges replaces $`(s,v)`$ by $`(s+v,v)`$, preserving linearity of $`Z`$ and affinity of $`R`$. These symmetries leave 1,613 distinct representatives among the required edge sets. At an edge with $`v`$ a unit vector, only $`w=v`$ can be a certificate, so every row $`j`$ with $`(Fv)_{j}=1`$ must have $`Z_{j}(s,v)=1`$. Enumerate each of the three linear rows of $`Z`$ among the 64 six-bit masks satisfying these requirements. At every required edge test all seven candidate $`w`$ for support in $`(v,Z)`$. A missing candidate eliminates the map. A unique candidate forces $`w\cdot R(s,v)=1`$, one linear equation on the 21 label coefficients. For every remaining map these forced equations are inconsistent. An independent enumeration of all 262,144 maps without coordinate or reversal symmetries gives the same conclusion. After retaining only inclusion-minimal edge masks, 8,528 masks remain and 15,552 mask/map pairs have a supported candidate at every required edge. On all 15,552 the singleton equations already contradict one another.

For a sharp example write $`u=v+8s`$ using three-bit encodings, let the three rows of $`Z`$ be the six-bit scalar product masks 62,12,50, and let the rows of $`R`$ be 64,58,72 using the seven-bit input $`u+64`$. Direct evaluation rules out every nonconstant length-two and length-three return and permits the four transitions through states (0,1,3,2,0). The Python verifier checks both bounds and the earlier twelve-clause example in 0.75 seconds. [Checker](../experiments/unaligned_minors.py)
