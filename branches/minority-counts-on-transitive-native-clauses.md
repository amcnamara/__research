# Minority counts and spectral signs on transitive native clauses

There are connected satisfiable signed ternary NAE instances with one transitive site class, distinct clause scopes, degree 30, and a strictly negative basic sign-SDP optimum. Every Boolean word losing at most $1/160$ of the clauses has a constant normalized residual from *every* scalar eigenvalue equation. On these same instances, taking the signs of one column of the lowest-eigenspace projector yields a perfect word, including after arbitrary hidden site switches and relabelings. This separates two possible ways of using the comparison matrix. [Minority-count equation and earlier examples](reading-interior-minority-modes-of-native-clauses.md)

## A five-cycle obstruction and its connected extension

In a signed NAE instance with adjacency $A$ summing the literal-sign products on each pair, $`8V(h)=2M+h^\top Ah`$, where $V$ counts rejected rows and $M$ counts all rows. On a perfect word $`(Ah)_i=-2k_i h_i`$, where $`k_i`$ counts incident rows with a minority literal at site $i$. Take the positive consecutive triples on the cyclically ordered five sites. They admit a perfect word $(+,-,+,+,-)$, and rotations act transitively. Any constant perfect minority count would equal one because the five tests have one minority each. The site matrix $`A_5`$ has weight two at displacement $`\pm1`$ and one at $`\pm2`$. The eigenvalues of $`A_5+2I`$, from $`4\cos\theta(1+\cos\theta)`$ at the five Fourier frequencies, are
```math
                   8,\quad (1+\sqrt5)/2,\quad (1-\sqrt5)/2
```
with respective multiplicities $1,2,2$. The required kernel is empty.

For an unbounded family take odd $`m\ge5`$ and sites $`(i,a,t)\in\mathbb Z_5\times\{0,1,2\}\times\mathbb Z_m`$, with $N=15m$. At layer $t$, for each $i$, use every positive triple with one site in each of clouds $i,i+1,i+2$. Add one vertical triple per site with signs
```math
      (x_{i,a,t},x_{i,a,t+1},-x_{i,a,t+2}).
```
Each site occurs in 27 horizontal and three vertical tests, giving $M=10N$. The scopes are distinct. The horizontal and vertical comparisons connect the sites. Translations of the two cyclic coordinates and simultaneous permutations of the three labels act transitively. Repeating a perfect five-cycle word in every cloud and layer passes all tests. A perfect word with counts constant on the symmetry orbit would have $`k_i=10`$.

## A uniform spectral gap and an exact relaxed optimum

The horizontal adjacency $`A_h`$ acts by $`9A_5`$ on cloud constants in a layer and as zero on contrasts within a cloud. Indeed each old comparison is replaced by entries equal to three times its old weight for each pair of replacement sites. The two consecutive vertical pair contributions cancel, giving $`A_v=-S^2-S^{-2}`$ along the layer shift $S$. The two operators commute, and $`A_v+2I`$ has spectrum in $`[0,4]`$. Put $`\alpha=(\sqrt5-1)/2`$. In $`A+20I=(A_h+18I)+(A_v+2I)`$ the negative horizontal band begins at $`-9\alpha`$, while every positive horizontal band begins at or above $`9(1+\sqrt5)/2`$. Thus
```math
            \min_{\lambda\in\mathop{\mathrm{spec}}\nolimits(A)}|\lambda+20|
                    \ge \gamma=9\alpha-4>3/2.
```

For any Boolean word $h$ put $`u=h/\sqrt N`$ and $v=V(h)/M$. Its energy satisfies $`u^\top(A+20I)u=80v`$. If $`e=\|(A-\lambda I)u\|`$ for any real scalar $`\lambda`$, then $`|\lambda+20|\le80v+e`$, and hence $`\gamma\le\|(A+20I)u\|\le 80v+2e`$. For $`v\le1/160`$ this gives $`e>1/2`$. In particular a passing sign word cannot have a constant perfect minority profile or itself be an approximate eigenvector with vanishing residual. This tests the partition consisting of true automorphism orbits or any isomorphism-invariant vertex coloring on the given transitive representation. An algorithm can individualize sites or round a mode with varying amplitudes.

The lowest eigenvalue is $`\lambda_0=-20-9\alpha`$. On odd $m$ it occurs only at vertical frequency zero and the two horizontal frequencies $`\pm2`$. Its multiplicity is two. The associated unit-diagonal Gram uses the two planar coordinates $`(\cos(4\pi i/5),\sin(4\pi i/5))`$ at each site. It attains the lower bound $`\mathop{\mathrm{tr}}\nolimits(AG)\ge N\lambda_0`$ for every PSD unit-diagonal $G$, so the exact basic SDP objective as a fraction of rows is
```math
                  -9(\sqrt5-1)/160 .
```

## Recovering the signs without the orbit partition

Let $P$ be the orthogonal projector onto the lowest eigenspace. For any column $`j=(i_0,a_0,t_0)`$,
```math
                     P_{(i,a,t),j}=(2/N)\cos(4\pi(i-i_0)/5).
```
Its signs give the displayed perfect five-cycle word up to rotation. Every entry has magnitude at least $`\alpha/N`$. Site permutations and site switches conjugate $A$ and $P$ by the same signed permutation. Taking the signs of any single column therefore still produces a perfect word up to global reversal. The vertical gap above the ground eigenvalue is $`2-2\cos(2\pi/m)`$, since multiplication by two permutes the vertical frequencies. All other horizontal bands are a constant distance away. Approximating $P$ to operator error less than $`\alpha/(2N)`$ suffices in polynomial bit time. Alternatively compute the projector at the explicit eigenvalue in the fixed field $`\mathbb Q(\sqrt5)`$. Both procedures read the printed clauses and verify the returned word on them.

This supplies a positive control for searching the signs of projector columns when integer minority profiles fail and a fractional relaxation understates the native optimum. The successful lowest band here has proved overlap and coordinate margins. Constructing a sign pattern that crosses the native gap on an unrestricted complete image remains open. [Exact switched and permuted control](../experiments/minority_counts_on_transitive_native_clauses.py)
