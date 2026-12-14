# Which digits of a routed ground count can carry the SAT signal?

The routed zero-energy count $`Z`$ on a graph of terminal spins and zero pins equals the sum of $`2^{\mathrm{cut}}`$ over the free spins. Its first logarithmically many ternary digits can be computed exactly on any plane terminal graph. Its residue modulo any fixed power of five is computable on arbitrary terminal graphs. Yet for both $`p=3`$ and $`p=5`$, a specified *single* base-$`p`$ digit at position $`4m`$ on a planar graph encodes the mod-$`p`$ count of a formula reduced to $`m`$ planar exact-one clauses. Every lower digit vanishes. The count on every boundary assignment is a positive integer and the absolute physical minimum is attained for every original source word. This gives a quantitative distinction between accessing a low residue and removing a known common power from the integer. [Prime residues and physical transfer](modular-ground-counts.md)

## Summing the first ternary digits on a plane graph

Use the identity
```math
2^{\mathrm{cut}(x)}=\prod_v(-1)^{\deg(v)x_v}\cdot\prod_{uv}(1-3[x_u\ne x_v]).
```
In the ring modulo $`3^{k}`$ any term selecting at least $`k`$ second-product correction edges vanishes. From a plane drawing peel its outer vertex layers, and color each layer by its depth modulo $`L=2k-1`$. Every surviving selected edge set has at most $`2k-2`$ endpoints and misses at least one color. For each nonempty set $`J`$ of forbidden colors compute the partition with correction edges touching those colors omitted. Sum the answers with sign $`(-1)^{(\lvert J\rvert +1)}`$. A correction set missing $`s`$ colors is counted $`\sum_{i=1}^{s}`$ $`(-1)^{(i+1)}`$ $`\mathrm{binom}(s,i)=1`$ when $`s\gt 0`$. Edges selected in a term can be parallel. Isolated vertices and pins retain their full degree-dependent one-site factors throughout.

For a fixed $`J`$, sum the spins at erased vertices by their independent unary weights. The remaining bands have at most $`L-1`$ consecutive outer layers, hence treewidth $`O(k)`$. Edges link only the same or successive outer layers: deleting one layer exposes the neighbors of its boundary vertices. The induced band after removing earlier layers is at most $`(L-1)`$-outerplanar, and further deletions preserve this bound. Use a bounded-width tree decomposition and ordinary conditional sum/product recursion over binary bag labels, now in the residue ring. At $`k=1`$ the surviving graph is empty. This costs $`2^{O(k)}`$ $`\mathrm{poly}(N,k)`$, including the sum over $`J`$, and handles arbitrary fixed terminal labels. A graph embedding can be computed in polynomial time. [Constructive tree decompositions of outer-layered graphs](https://arxiv.org/abs/1301.5896)

For modulus $`5^{k}`$ let $`i`$ be the fourth root satisfying $`i^{2}=-1`$ and $`i=2`$ modulo 5, lifting one base-5 digit at a time since $`2i`$ is a unit. Put $`\epsilon=2/i-1`$. Expand
```math
2^{\mathrm{cut}(x)}=i^{\mathrm{cut}(x)}\prod_{uv}(1+\epsilon[x_u\ne x_v]).
```
Terms containing $`k`$ or more corrections vanish. For each set of fewer than $`k`$ selected edges, their unequal-endpoint restrictions and the external pins are affine equations over the binary field. Substitute their solutions into the mod-four cut phase and perform the quadratic Gauss-sum elimination from the companion proof in the ring modulo $`5^{k}`$. Its identities use addition and multiplication by fourth roots; no division by a zero divisor is required. This gives time $`\sum_{j\lt k}`$ $`\mathrm{binom}(\lvert E\rvert ,j)`$ $`\mathrm{poly}(N,k)`$. It does not give the logarithmic-digit running time above for modulus five.

## Printing one hard digit

Set $`b=p-1`$ and replace each edge of a switch star by one primitive for $`p=3`$ or by two parallel primitives for $`p=5`$. Its unequal-terminal weight is then $`b`$. The switch has $`s`$ terminals. Add $`h`$ similarly bundled edges from it to private zero-pinned leaves. Its total filling count at terminal occupancy $`j`$ is
```math
F_s(j)=b^j+b^{h+s-j}.
```
To cancel a chosen occupancy $`j_{0}`$ select $`0\le h\lt 2p`$ with $`h+s`$ odd and $`h+s=2j_{0}`$ modulo $`p`$. Since $`b=-(1-p)`$, expansion through $`p^{2}`$ proves for **every** $`j`$ that $`p`$ divides $`F_{s}(j)`$ and
```math
F_s(j)/p=(-1)^j(h+s-2j)\pmod p.
```
Put three $`s=2`$ switches with $`j_{0}=2`$ on the pairs of a clause and one $`s=3`$ switch with $`j_{0}=0`$ at its center. This is the same planar disk shape as in the prime-residue construction. Divide the product of their four integer counts by $`p^{4}`$. The quotient vanishes modulo $`p`$ on every wrong clause occupancy, including the fully occupied row at $`p=3`$. On a one-hot row it equals 32 modulo $`p`$: the central factor contributes 2, the unused pair contributes 4 and the two other pairs each contribute $`-2`$. These constants are nonzero for both primes.

Applying the disk at each clause gives the exact statements
```math
p^{4m}\mid Z,
\qquad Z/p^{4m}=32^m\cdot\#\mathrm{SAT}(F)\pmod p.
```
The corresponding base-$`p`$ digit (position zero is the units digit) vanishes exactly when this residue vanishes. All sites, including the private switches, still admit zero-energy center fillings for any data assignment. The complementary-event square compiler multiplies $`Z`$ by a known power of two. At both odd primes the same digit of the *physical* minimum-error count thus gives the same decision after an invertible scaling. An efficient quantum zero test of this digit on all reduced instances would give SAT in BQP by random isolation. [Parsimonious planar source](https://doi.org/10.1137/S0097539793304601) · [Isolation reduction](https://ics.uci.edu/~vazirani/ValVaz.pdf)

There is a local obstruction to turning the divided ternary table into a units-digit gadget inside this family. At $`p=3`$ any planar or nonplanar gadget summed over private edges has a product of unary weights on the boundary, possibly zero identically. At $`p=5`$ its support is empty or affine over the binary field. To see the latter, retain the boundary variables in the quadratic elimination. An even pivot supplies a linear constraint. Eliminate a hidden bit from it if one is present, otherwise keep the boundary constraint. Odd pivots supply a nonzero scalar times a quadratic phase on the surviving variables. Restriction to an affine subspace preserves this form. The resulting support cannot equal the three one-hot assignments. This obstruction applies to ordinary zero-pinned routed gadgets and their unnormalized boundary counts. The divided table above escapes it at its first surviving digit.

## One high binary digit

For a separate binary test use the original ground-count table 125,400,320,64 and the unguarded planar formula with $`d`$ variables. Choose a repetition $`R`$ with $`2^{d}(4/5)^{R}\lt 1/16`$. At $`A=400^{(Rm)}`$ the total $`Z`$ obeys $`0\le Z/A-\#\mathrm{SAT}\lt 1/16`$. On the promise of zero or one solution this suffices for a single binary digit. Choose a multiplier $`c`$ as follows. If A divided by its largest lower power of two is at most 3/2, take $`c=1`$. Otherwise take $`c=3`$, obtained by adjoining a free bit joined to a zero pin by one tight cell. In the latter case the mantissa of $`3A`$ is between 9/8 and 3/2. With $`j=\mathrm{floor}(\log_{2}(cA))`$, on NO one has $`cZ\lt 2^{j}`$ and on a unique YES one has $`2^{j}\le cZ\lt 2^{(j+1)}`$. The digit can be computed from the graph if that one count bit is available. In the compiled physical instance the known power-of-two scale simply shifts $`j`$ by its exponent. Thus random isolation also yields SAT from a specified single high binary digit even though the low physical bits have a separate exact algorithm. [Physical low-digit algorithm](binary-digits-square-minima.md) · [Finite arithmetic controls](../experiments/routed_count_digits.py)
