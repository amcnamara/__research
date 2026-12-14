# Where the graphic rank cost remains after splitting the comparison stars

November 29, 2026. On the successful spaced signed SAT lift, pin any $`g\le b/8`$ exterior parities, where $`b=\lfloor H/20\rfloor`$ is the short-star independence horizon. Partition any $M$ retained comparison columns into parts. This includes every partition respecting their original stars. Write $`r'_i`$ for the rank of part $i$ in the quotient by the pin span, $r'$ for the whole quotient rank, and $`\Delta=\sum_i r'_i-r'`$ for the excess rank in treating the parts independently. At least
```math
                M-16(N+\Delta)-16g/15
```
columns lie in parts for which a further binary perturbation of rank $`k_i`$ to a graphic representation satisfies
```math
         k_i+g \ \ge\ \left\lfloor\frac{b}{2\lceil\log_2(M+1)\rceil+1}\right\rfloor .
```
For a cographic representation the same parts require $`k_i+g\ge\lfloor b/2\rfloor`$, for sufficiently large original inputs. Here $`N=60P/D,\ D=3{,}571{,}320`$ and $`b=\Omega_D(P^{4/5})`$. These are individual part prices, even for partitions chosen after seeing the complete signing. [Original star independence](every-whole-star-order-has-a-wide-interface-on-the-spaced-sat-lift.md) · [Graph cycle and cut packing on these columns](rank-distance-of-the-original-sat-comparisons-from-graphic-matroids.md)

Call a nonempty part of size $`m_i`$ dense when $`m_i\ge16r'_i`$. All other parts together have fewer than $`16\sum_i r'_i\le16(N+\Delta)`$ columns, with a weak inequality when the collection is empty. If a dense part has $`m_i\le b`$, its original columns are independent. Projection loses at most $g$ dimensions, so $`m_i\le16g/15`$. The same bound holds on the *total* size of these small dense parts. Otherwise take a first collection crossing $16g/15$. Its union has size at most $`32g/15\le b`$. Its original rank is its size, while its quotient rank is at most one sixteenth of its size by subadditivity. This would lose more than $g$ dimensions. For $g=0$ no such small part exists.

Every other dense part contains more than $b$ columns. Its original rank is at least $b$, and consequently $`m_i\ge16r'_i\ge16(b-g)`$. Consider a proposed graphic matrix $`B_i`$ whose difference from the quotient columns has rank $`k_i`$. Lift through a linear section of the projection and add back the pin coordinates. Its difference from the unprojected part now has rank at most $`k_i+g`$. If $`k_i\ge m_i/16`$, then $`k_i+g\ge b`$. Otherwise $`\mathop{\mathrm{rank}}\nolimits B_i\le r'_i+k_i\lt m_i/8`$. The graph packing proof supplies at least $`m_i/(2\ell_i)`$ disjoint cycles of length at most $`\ell_i=2\lceil\log_2(m_i+1)\rceil+1`$. Take $`\lfloor b/\ell_i\rfloor`$ of them. Their syndromes under the original columns are linearly independent, since every nonempty combination has nonempty support on at most $b$ columns. Each syndrome belongs to the perturbation image. Replacing $`\ell_i`$ by the larger displayed denominator proves the claim. No representation of the return word is assumed.

For the cographic case, the same packing proof gives at least $`5m_i/72`$ disjoint cuts of size one or two. Since $`m_i\ge16(b-g)\ge14b`$, there are enough for $`\lfloor b/2\rfloor`$ independent syndromes. More generally, any independent local kernel vectors of weight at most $`\ell`$ admit the preceding Hamming lower bound on $`k_i+g`$. In particular, taking Knauer's regular-matroid circuit-basis theorem as an external result gives $`k_i+g=\Omega(b/\log M)`$ on these same dense large parts for every regular binary $`B_i`$. [Knauer, arXiv v2, Theorem 1.4](https://arxiv.org/html/2609.02080v2)

For all $19P$ columns and logarithmically many pins, an exact direct-sum decomposition has over $`99.998\%`$ of its columns in individually expensive parts for sufficiently large $P$. Still over $`99.8\%`$ do when $`\Delta\le M/10{,}000`$. If all parts after the shared pins admit a graphic correction of logarithmic rank, their excess rank must instead satisfy
```math
               \Delta\ \ge\ (M-16g/15)/16-N .
```
A small global rank budget cannot be distributed among cheap graph parts on this lift. The estimate applies also after native bridge reduction, using the surviving original-slot forest and its measured $M$. Affine right sides leave the rank calculation unchanged. A global nonlinear readout or an approximation that changes the retained comparisons remains open.

The finite checker tests all set partitions at lengths five through seven on free and single-circuit representations, every one-bit quotient and three density thresholds, for 571,104 comparisons. A rank-two pin on a Fano plane collapses three singleton points, illustrating the need for the short-independence condition in the small-part argument. Eighteen large-integer tests price the actual lift parameters. [Executable rank-excess controls](../experiments/check_dense_comparison_parts_after_shared_parity_pins.py)
