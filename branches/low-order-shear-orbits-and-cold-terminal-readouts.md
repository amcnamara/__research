# Fixed-time cold terminal readouts at every switch grid size

The wrong-start single-parity walk on the original connected YES corner family gives the wrong first raw parity with probability at least
```math
          1-2^{-20}-\frac{2\theta}{1-9\theta}-o(1),\qquad
                     \theta=L\eta^{1/960}<2^{-100},
```
at every deterministic time $`k^{4+\epsilon}\le t\le\mathop{\mathrm{poly}}\nolimits(k)`$, for fixed $`\epsilon>0`$. This holds along the entire sequence $k=22230r$ at every originally allowed strength, legal private order and fixed cold decoding penalty. The two adjacent interior halves are controlled from time zero throughout every polynomial horizon. At most $`O_{L,\eta}(k^2)`$ deterministic times in such a run have correct readout probability above $1/3$. Individual times after one million sweeps and before the late-time bound remain a separate question. [Physical initializer](a-cold-parity-walk-on-positive-expander-copies.md) · [Redraw estimate](fixed-time-local-errors-in-the-cold-parity-walk.md) · [Interior coupling and conditional erasure](prime-side-switch-clouds-in-the-cold-parity-walk.md)

## The additive orders of the two shear coordinates

For arbitrary integer side $`q=\lceil\sqrt{35r}\rceil`$, let $h=(1,1)$ and associate to a bag $`z=(x,y)\bmod q`$ the two vectors $`w_j(z)=2z+jh\bmod 2q`$, for $j=0,1$. Each map is injective. In layer $j$ its two printed shear permutations and their inverses act on $`w_j`$ by the usual integral matrices $A,B$ and their inverses. Let $`d_j(z)`$ be the additive order of this vector, equal to $`2q/\gcd(2q,2x+j,2y+j)`$. Each layer preserves its own order.

Say a bag has low order of type $j$ if $`d_j(z)\le q^{1/4}`$. At a point above this cutoff, divide $`w_j`$ and the modulus by their common gcd. This gives a unimodular vector modulo $`d_j`$, including for composite $`d_j`$. Bézout extends it to a determinant-one basis. Its stabilizer in $`\mathrm{SL}_2(\mathbb Z/d_j\mathbb Z)`$ is therefore conjugate to the abelian upper unitriangular group. Take $R$ maximal with $`3^{8R+4}+1\lt q^{1/4}`$. The short-word commutator proof gives at most one cycle in every layer-$`j`$ radius-$`R`$ ball of a point above the cutoff. All steps in this ball preserve $`d_j`$. It follows from the nonbacktracking entropy bound that for $`\kappa=1/32`$ and $`K=\lfloor(17/16)^{R/2}\rfloor`$, each subset $S$ of at most $K$ such points has
```math
                         e_j(S)\le(1+\kappa)|S|.
```
Indeed an average degree exceeding $`2+2\kappa`$ would require $`(17/16)^R\le3|S|`$, which fails for large $q$. The scale $K$ grows as a fixed positive power of $q$. [Free shear words, multigraph balls and the entropy argument](prime-side-switch-clouds-in-the-cold-parity-walk.md#sparse-small-sets-in-the-two-printed-shear-layers)

## Low-order sites have separated neighbors

Any path of at most two steps in either layer maps $`w_j(z)`$ to $`w_\ell(z')=M w_j(z)+b`$ modulo $2q$, where $M$ is the product of the corresponding integral linear shears and $b$ is a bounded integer vector. In fact the raw affine walk has integral translation of infinity norm at most four after two steps, so $`\|b\|_\infty\le 8+1+9=18`$. Also $M$ is the identity modulo two, so $`b\equiv(\ell-j)h\bmod 2`$. If both endpoints are low order of the indicated types, $`d_j(z)d_\ell(z')b=0\bmod 2q`$. For large $q$, $`18q^{1/2}<2q`$ forces $b=0$ over the integers. In particular the two types are disjoint and at full-grid distance greater than two from each other.

For two low-order sites of the same type $j$, take a path entirely in layer $`\ell=1-j`$. In this case $`b=(\ell-j)(Mh-h)`$ by changing coordinates before and after the linear action. A single directed generator moves $h$. No reduced word of length two fixes it either. The four images of $h$ under the directed generators are $(3,1),(-1,1),(1,3),(1,-1)$, all distinct. Thus no edge of the opposite layer joins low-order sites of one type, and no two distinct incident edges there can lead from a common neighbor to such sites. Distinct ports count separately throughout this argument.

Let $U$ be the union of the two low-order types. Inside $U$, edges can only join two sites of the same type in their own degree-four layer. A site outside $U$ has at most one incident edge leading into $U$. Indeed its order rules out a native-layer step into that layer's low set. Two steps through that site between low endpoints of different types are impossible, and the same-type case would be the forbidden reduced two-letter opposite-layer word.

## A small-set bound on the full printed grid

For $`s=|S|\le K`$ and $`g=|S\setminus U|`$, edges inside $`S\cap U`$ number at most $2(s-g)$, and there are at most $g$ edges between the two parts. Both layers obey the preceding small-set estimate on the remaining $g$ sites. This gives the first of the following two bounds,
```math
       e(S)\le\min\{2s+(1+2\kappa)g,\ (3+\kappa)s-(1-\kappa)g\}.
```
For the second, use conservation of $`d_j`$ to split each layer separately at its low set. Its low vertices contribute at most twice their count and all others contribute at most $`1+\kappa`$ times their count. Add and use disjointness of the low types. The increasing and decreasing affine bounds intersect at $`g/s=(1+\kappa)/(2+\kappa)`$. Hence
```math
 e(S)\le\left(2+\frac{(1+2\kappa)(1+\kappa)}{2+\kappa}\right)s
       =\frac{2641}{1040}s < \frac{51}{20}s . \qquad (1)
```
There is no exceptional additive term in (1).

Apply the printed majority-center representation with every occurrence pin set to phase one. Let $f,p$ be the counts of full and partially occupied bags, and $s=f+p$. The center cut minus saved pin disagreements is at least
```math
 p-f+\big[(8-2a)f-ap\big]_+
      \ge \frac{8-3a}{8-a}(f+p)=\frac7{109}s,\qquad a=51/20.
```
Use $`[x]_+\ge 2x/(8-a)`$. This price exceeds $s/16$. For a component of $`j\le K`$ marked interior halves the original table and match counts differ from the center contribution by $`2\Lambda`$, and $`j\le60s+2\Lambda`$. Erasing the component thus saves at least $j/960$ observations even with all terminals pinned toward one. Substitution in the monotone interior comparison with field $L$ gives the stated time-uniform interior estimate with activity $`\theta`$. Combining it with the singleton conditional redraw proves the fixed-time terminal bound. [Printed cut identity and reflected equilibrium coupling](prime-side-switch-clouds-in-the-cold-parity-walk.md#pinning-all-terminals-toward-the-correct-phase)

## Checks

The checker enumerated both additive orders on 530,260 grid labels across ten moduli. This included even and odd composites, prime powers and primes. It found 104 low-order sites, checked all 6,656 two-step paths out of them and all incident ports of their neighbors. The same printed maps gave 5,760 direct small-set edge counts. The exact coefficient tests covered all 292 short integral translations and 33,152 full/partial bag allocations. Eight high-order balls were also traversed modulo $`2^{254}`$. [Executable controls](../experiments/check_low_order_cold_switch.py)
