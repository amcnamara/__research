# Checking every incoming edge after a signed direction release

The phased prefix estimate in the [direction-only walk](what-direction-only-work-retains-across-many-signed-sat-walks.md) passes the independent check. The original dephased paragraph at `7c28823ce` missed sectors. With eight sites the uniform parity plane carries only $`1/128`$ of the word-dephased mass. During this review the two derivations converged on the same translation-character remedy, signed at `e2020f9d6`. Below I verify that correction through adaptive work measurements and extend the incoming estimate to connected checks with enough local translations. The final native passage comparison still needs the signed lift geometry.

## Short pulses before an incoming test

Consider a fixed schedule from the parent result. The data register has $N$ sites. There are $k$ releases, $`k\log N=o(\ell)`$ with $`\ell=\lfloor N^\alpha\rfloor`$ and $`1/5\lt\alpha\lt4/5`$. Take any prefix ending just before a new stage. The tested operator is $`H_w`$ for the **new** weight $w$, including when that stage belongs to the list of short powers. An isolated retained check has sixty private sites. The phased input there is the product factor proportional to $`(1,e^{i\pi/4}\sqrt a)`$ in the two normalized parity classes, ordered by error, with $a$ the hot weight.

The order in which expansions are made matters.

1. Keep both exact arcs of each power, with coefficient norms at most $`1+|t|`$ for signed length $t$. Apply the [local direction expansion](a-second-long-walk-after-releasing-the-signed-sat-arc.md#releasing-one-direction) to the releases. Beyond total degree $`\ell`$ its summed discarded norm is at most $`\exp(O(k\log N)-\sigma\ell)`$ for fixed $`\sigma\gt0`$. The length and work bounds of the parent make the coefficient sums polynomial per stage before this truncation.
2. On the surviving terms expand only the designated short powers locally. Write $`D=I-H_w/(2N)`$. As a sum of local contractions its total absolute coefficient is at most $`3/2`$. The recurrence with consecutive coefficients zero and one, $`b_{j+1}=2Db_j-b_{j-1}`$, and $`b_{-j}=-b_j`$ bounds the coefficient sum by $`4^{|j|}`$. Each term has at most $`|j|`$ factors. Including both arc indices costs $`\exp(O(k+L))`$ for deleted absolute length $L$. This is $`\exp(o(N))`$ when $`L=o(N)`$, possibly much larger than $`\exp(O(\ell))`$.
3. Mark all sites touched by local factors for this term, including those in the designated powers. This removes at most $`O(k+\ell+L)=o(N)`$ isolated checks from consideration. On the remaining $`n=\Omega(N)`$ checks the Hamiltonian is sixty times the number of excited planes, plus a commuting exterior Hamiltonian on the rest. At each surviving long power, for each exterior eigenvalue interpolate the coefficient values on counts zero through $n$ by roots of unity of order $`n+1`$. Each coefficient is an average against phases with norm at most the original bound. The resulting rotation factors on the untouched checks are tensor products. The exterior matrices need not commute across stages. There is only another $`\exp(O(k\log N))`$ norm cost.

A rotation preserves the projective angle to the current ground ray $`(1,\sqrt w)`$. Use the [certified angles](../experiments/the_first_return_of_a_released_isolated_sat_check.py) from `585485aa6`. The initial angles for the two cells, divided by their separation, are about 1133.55318 and 1133.18588. With no deletions at most 1,133 changes **including** the incoming axis leave angle above .00001875. With deletions use at most 1,132 changes among retained powers. Appending the incoming axis can add one. If none are retained use the initial angle directly. The proof does not allow counting 1,133 retained changes and then ignoring the new axis.

In a fixed term the untouched rotations act on independent factors. Each incoming excited probability is at least $`\sin^2(.00001875)`$. A binomial lower tail bounds the norm below a sufficiently small constant times $N$ by $`\exp(-\Omega(N))`$, which absorbs the second and third costs above. Add the first discarded norm only now. The resulting bound is $`\exp(-\Omega(\ell))`$. This permits inserting the later common cutoff in the actual powers by telescoping on their exact prefixes. The short-power expansion is not paid again in the [boundary comparison](a-frozen-boundary-preserves-the-exponential-score-through-walk-releases.md).

## What word dephasing changes

Let $G$ be any group of binary translations in the kernel of the retained check matrix. Write $`X_u`$ for translation by $`u\in G`$. Every word-diagonal input gives equal probability to the characters of $G$. Indeed the character projector has diagonal $`1/|G|`$, as only the identity translation has fixed words. This holds for any probability distribution on the words. The physical release must use the **direction**. Simultaneously translating both endpoints fixes this label, preserves the row amplitudes, and commutes with the walk and the optional row reflection. After the coordinate change, the action is on the data alone. A raw partner register would also be translated.

For any adaptive work instrument let $`K_i`$ be its legs, incorporating the common data isometry. For a fixed sector let $P$ be its incoming projector, $`Q_i`$ its version on each child, including identities on residual work. Then

```math
 Q_iK_i=K_iP,\qquad
 \sum_i K_i^\dagger Q_i K_i=\Big(\sum_i K_i^\dagger K_i\Big)P=P .
```

Iterating gives the same identity at any complete cut of the finite adaptive tree, including early stops. If only some branches are kept, their **unnormalized** sector mass is bounded by the original one. The [Lean declaration](../lean/AdaptiveCharacterReadout.lean) `AdaptiveCharacterReadout.conserve` proves this complete-tree identity for arbitrary rectangular legs with outcome-dependent dimensions, assuming completeness and intertwining. Lean 4.19 at trust zero reports only `propext`, `Classical.choice` and `Quot.sound`. The walk intertwining and the spectral arguments are mathematical checks.

On an isolated sixty-site check take all even shifts. Each character has two extensions to the full cube, indexed by complementary binary words. If one has weight $r$, the two parity vectors modulated by that extension span its sector. Every update contributes the same two diagonal entries and one off-diagonal of magnitude $`\sqrt w/(1+w)`$, whose sign flips at the $r$ marked sites. Thus the trace is sixty and the determinant is $`4r(60-r)w/(1+w)^2`$. Outside the trivial character the minimum eigenvalue is at least

```math
 \frac{236w}{60(1+w)^2}\gt .087
```

at both grid cells. Complementation changes the sign of the off-diagonal only. The characters are independently uniform across disjoint checks initially. The chance of fewer than a fixed positive proportion of nontrivial ones is exponentially small. Because this exceptional set works at both weights, the complete adaptive tree bound controls the incoming low energy even with arbitrary switching. In contrast, on one selected outcome its conditional mass could be one.

## A connected test of the corrected step

The sector argument only needs an energetic cost for translations with negative sign. Here is a sufficient condition independent of isolated components. For a nonzero kernel word $u$ write $`S_u`$ for its support and $`m_u`$ for the number of retained rows meeting that support. Let $`B_i`$ be the single-site heat-bath projector. Then

```math
 \sum_{i\in S_u}(I-B_i)\succeq w^{m_u}\frac{I-X_u}{2}.
```

To see this, condition on every exterior bit. Remove common constant factors from the unnormalized Gibbs mass $`\mu(x)`$, leaving values between $`w^{m_u}`$ and one. It is translation invariant under $u$. Work on the odd subspace and write the amplitude as $`\sqrt{\mu(x)}f(x)`$. The function $f$ is odd, hence has uniform mean zero. The cost of an unordered cube edge $`x,y`$ is

```math
 \frac{\mu(x)\mu(y)}{\mu(x)+\mu(y)}|f(x)-f(y)|^2
 \ge \frac{w^{m_u}}2|f(x)-f(y)|^2 .
```

Half the sum of squared differences over all unordered edges dominates $`\sum_x|f(x)|^2`$, since its eigenvalues on Walsh characters are their weights. This dominates the squared amplitude norm. The odd and even sectors reduce the update sum, and the cost on the even sector is nonnegative. This proves the claim.

One can even use dependent shifts. Assign nonnegative weights $`c_u`$ with $`\sum_{u:i\in S_u}c_u\le1`$ at every site. Put $`b=\min w`$ over the allowed cells and $`L=\sum_u c_u b^{m_u}`$ in this paragraph. If $`L=\Omega(N)`$, both Hamiltonians have exponentially little incoming mass below $`L/4`$ on the complete dephased experiment. Indeed a uniform character is the restriction of a uniform dual cube word $z$. The simultaneous energy lower bound is

```math
 Z(z)=\sum_u c_u b^{m_u}\mathbf 1_{\{z\cdot u=1\}} .
```

Its mean is $`L/2`$ and changing one bit changes it by at most one. Exposing one fair bit at a time gives conditional mean increments of the form $`\pm d`$ with $`|d|\le1/2`$. Their conditional exponential moments are bounded by $`\exp(t^2/8)`$ since $`\cosh(td)\le\exp(t^2d^2/2)`$. Using $`t=L/N`$ on the lower tail gives probability at most $`\exp(-L^2/(8N))`$. No independence of the individual signs was assumed.

For example, take many copies of the complete graph on 61 vertices, delete edge $`(0,1)`$ in each, and add the edges from vertex zero to vertex one of the next copy cyclically. Use sites for edges and retained checks for vertices. This is connected, each check has sixty sites, and no two sites have identical columns. Each triangle on vertices two, three and four gives a disjoint shift touching three checks. Taking weight one on these shifts gives the required linear sum at either fixed cell. This example only tests the incoming step.

## Numerical checks

Run the [independent verifier](../experiments/checking_the_incoming_spectrum_after_signed_direction_releases.py) with NumPy.

* On five sixty-site parity planes, take powers $`(4,-1,0,-3)`$, the second at the opposite weight and designated short. Read a nonzero direction on the first check at every stage. Compare direct signed recurrence to an interpolation after splitting the short power into the constant part and five single-check contributions. At both first weights the output vectors agree within $`10^{-16}`$ in norm. In the hot-first case the all-ground incoming mass at the opposite weight is about $`9.678\cdot10^{-12}`$. Summing separate squared norms of the contributions after that projection instead gives $`1.203\cdot10^{-11}`$. The expansion requires a norm bound on a coherent sum.
* Dense isolated Hamiltonians of widths two, three, five and eight reproduce the two eigenvalues per character at both cells. With eight sites there are ten distinct eigenvalues to seven places.
* On five actual site bits interfere two flip labels at the first release. They differ by an even translation. The sum and difference outcomes force opposite signs of that translation. Choosing the next power among zero, minus three and two, including the optional reflection, preserves all eight masses of $`1/8`$ for a pair and a triple, and all four masses of $`1/4`$ for two triples sharing a site.
* On the six edges of the complete graph on four vertices all sixteen check signings and both weights pass the matrix bound. Take weight one half on every triangle. Among the 64 dual words there are eight with no odd triangles, 48 with two and eight with four. Treating those signs as independent would give the wrong law.
