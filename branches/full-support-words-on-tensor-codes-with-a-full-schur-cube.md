# Full-support words on tensor codes with a full Schur cube

There are growing, connected, simple column matroids on which Ragavan and Shutty's quantum Theorem 7.4 gives constant success and their classical Algorithm 8.3 returns Failure on every run. Every target and every list of forbidden letters on these same matrices has a deterministic classical constructor. One numerical family over a fixed prime field has length strictly subquadratic in the rank. A second numerical family works over $`\mathbb F_3`$, starting already at a 36-row matrix. Tensor labels can accelerate construction. They are unnecessary for polynomial-time recognition of the local repairs. [Ragavan–Shutty v3, §§7–8](https://arxiv.org/pdf/2610.00502v3) · [Preceding regularity and fine-bound test](regular-column-directions-in-the-quantum-full-support-kernel-test.md)

## Two fixed matrices

Let $`B_0`$ be a full-row-rank $`r_0`$ by $`m_0`$ matrix with projectively distinct nonzero columns, distance $`d_0`$ in its row code, and Schur dimensions $`a_2,a_3`$. The numerical seeds have the following proved parameters.

| Field | $`r_0`$ | $`m_0`$ | $`d_0`$ | $`a_2`$ | $`a_3`$ | First power meeting the coarse distance test |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $`\mathbb F_{1009}`$ | 4 | 14 | 11 | 10 | 14 | 3 |
| $`\mathbb F_3`$ | 6 | 56 | 30 | 21 | 56 | 2 |

For the first seed all first coordinates are one. The remaining triples are
~~~
703 721 567     425 307 591      75 133 100     175 994 878
860 427 434     215 890 813     881 137 716     795 181 731
649 303 367     114 294 380     675 532 624     331  81 826
686 104 224     971 796  99
~~~
All 1,001 four-column minors are nonzero modulo 1009. Consequently a hyperplane contains at most three columns, and a hyperplane through any three attains three. For the ternary seed, enumerate projective vectors by increasing position of their first nonzero coordinate, normalized to one, and lexicographic ternary suffix. Take these zero-based indices.
~~~
1 34 52 53 56 70 80 83 89 93 98 99 105 108 114 121 124 135
142 147 149 150 151 153 166 169 174 179 195 218 227 237 246 258
260 268 271 280 281 282 291 292 293 294 297 305 306 309 313 325
331 334 335 336 353 361
~~~
Direct evaluation at all 364 projective linear functionals gives minimum weight 30. Gaussian elimination on all degree-two and degree-three row products gives the displayed ranks. The checker independently represents every unit vector by a literal homogeneous cubic and evaluates it at every column. [Seed matrices and constructors](../experiments/tensor_syndrome_words_with_full_schur_cube.py) · [Exact checks](../experiments/check_tensor_syndrome_words_with_full_schur_cube.py)

## What the two algorithms do

For $`B=B_0^{\otimes k}`$ the row code is $`W_0^{\otimes k}`$. Products of pure tensors separate by axis. Conversely, tensor products of generators of $`W_0^{\langle j\rangle}`$ are $j$-fold products of tensor codewords. Therefore $`m=m_0^k,\ r=r_0^k,\ s_2=a_2^k,\ s_3=a_3^k=m`$. The distance is $`d_0^k`$. For two factors, view a nonzero codeword as a matrix. A nonzero row has at least the row-distance number of nonzero columns, each such column has at least the column distance, and a tensor of minimum words attains the product. Induct. Proportional nonzero pure tensors require proportional factors in every position, so all physical column directions remain distinct.

The coarse quantum condition is
```math
 \log_q(q-1)\ \ge\space
 2(r_0/d_0)^k+(a_2/d_0)^k+2/d_0^k .
```
The right side decreases with $k$. Integer powers check the last missing and first passing $k$ in the table. In contrast, Algorithm 8.3 draws a vector perpendicular to the Schur cube and checks the rank of $B$ on its support. The full cube forces that vector to zero, giving support rank zero for every positive $k$. This concerns the algorithm as printed. For the prime-field seed $`m=r^{\log_4(14)}`$ with $`\log_4(14)<2`$. The ternary numerical seed has $`m=r^{\log_6(56)}`$. In both families regularity after column deletion costs at least $`m_0^k-a_2^k`$ columns by the companion note.

The prime-field matroid is connected since its seed is uniform. The ternary seed is connected because a nontrivial direct sum without loops would give two nonzero dual coefficient evaluations supported in disjoint components, each of weight at least 30 on only 56 sites. Each one-axis fiber contains a copy of the seed column matroid. Moving one index at a time connects any two tensor positions through these connected restrictions.

## Producing a classical word

Translate the forbidden letters to zero and solve the unrestricted linear system. If a forbidden coordinate belongs to a circuit of length $`\ell\lt q`$, take a kernel vector with that circuit as support and adjust by a scalar multiple of it. Each affected coordinate forbids one scalar, so some adjustment makes all of them nonzero and leaves the syndrome unchanged. Along each axis in the prime-field family every five positions with distinct axis indices form a circuit. Enumerating subsets of size at most five finds a move for every coordinate using the supplied matrix. At most one successful repair per coordinate is needed.

Over $`\mathbb F_3`$, a six-site rank-three block can realize all 27 syndromes in its span with its six letters nonzero. Verify this by enumerating its 64 sign words. In the ternary numerical seed every site lies in such a block, and copies of the same blocks lie in the tensor fibers. Given any initial word, replace the letters of one block by a nonzero realization of its *current* partial syndrome. Every repaired letter stays allowed when another overlapping block is processed. Enumeration of six-subsets and constant tables costs polynomial time on every input. A faster search on simple matrices enumerates triples of independent columns and looks up the 13 projective directions of their ternary planes. More generally it suffices that the union of the detected blocks span the column space. Set all other letters to one, solve the residual unrestricted system on the union, and then repair every block. All these tests are invariant under invertible row operations, independent column scalings and reordering. A failed detection can be returned in polynomial time; every stated family passes it.

If the tensor presentation is given, invert one axis at a time. Each fiber of a target tensor asks for one prescribed syndrome of the fixed seed, which the seed constructor handles. After expanding all axes, every letter is nonzero and the complete product syndrome equals the requested one. To allow forbidden letters first subtract their product syndrome and add them back at the end. The cost for fixed seed is polynomial in the supplied matrix size. A direct full-matrix multiplication verifies the answer independently of the axis procedure.

## Subquadratic length at field order three

There are also fixed ternary seeds with $`m_0\lt r_0^2`$, $`d_0>s_2`$, full Schur cube and six-site blocks spanning the full space. This is a separate existence proof. We give the finite precomputation needed to turn it into a uniform tensor family.

Choose a sufficiently large multiple $`r_0=3a`$ and set $`m_0=\lfloor 9r_0^2/10\rfloor`$. On each of $a$ disjoint triples of axes plant six directions
```math
 (1,\pm1,\pm1),\quad (1,0,0),\quad(1,0,1).
```
The four signs vary independently in the last two entries of the first vector. These six points span, their cubic evaluations have rank six, and all 27 partial syndromes are attainable, as verified by the six-variable table. Across disjoint triples the degree-three evaluations remain independent, by using monomials wholly inside each triple. Add $`M=m_0-2r_0`$ independent random columns $(1,X)$ with $X$ uniform on the ternary cube of dimension $`n=r_0-1`$.

Every nonconstant affine functional of $X$ is nonzero with probability $2/3$. A nonzero constant has full weight. By a binomial tail bound and a union bound over fewer than $`3^{r_0}`$ functionals, with probability $1-o(1)$ all nonzero weights are at least $3M/5$. For large $`r_0`$ this exceeds $`r_0(r_0+1)/2\ge s_2`$.

It remains to prove that the **entire** cube has dimension $`m_0`$. Fix the span of any previous cubic evaluation columns, of dimension at most $`m_0`$, and let $T$ be its preimage among the points $(1,X)$. Intersect $T$ with any product of two-letter subsets at the $n$ coordinates. Read each available letter as a Boolean choice. If $D$ coordinates are shattered, unrestricted Boolean functions of those coordinates of degree at most three span $`\sum_{i=0}^{\min(D,3)}\binom Di`$ independent restrictions. Each such monomial is a product of at most three affine linear forms of $X$; the leading one homogenizes to degree three. Thus this dimension is at most $`m_0`$, so $`D=O(r_0^{2/3})`$. The two-letter intersection has size at most $`\sum_{i\le D}\binom ni`$. Indeed, splitting on the last bit, the union of the two projected slices has shattering dimension at most $D$ and their intersection at most $D-1$, giving the binomial recursion. Draw the two-letter sets uniformly and then a uniform point in their product. The resulting $X$ is uniform on the full ternary cube. It follows that
```math
 \Pr((1,X)\in T)\le 2^{-n+O(r_0^{2/3}\log r_0)} .
```
This bound holds conditional on every previous choice. A union bound over the $M$ new columns proves independence with probability $1-o(1)$. In particular the columns are projectively distinct. Both desired events hold simultaneously.

Fix one such base, for example by increasing $`r_0`$ and enumerating the finite candidate matrices and all projective linear forms until the verified tests pass. The precomputation terminates and is independent of $k$. This argument gives no practical running-time bound in the seed search parameter. The resulting fixed-field tensor family has exponent $`\log_{r_0}m_0<2`$. Its quantum distance criterion eventually holds, the published cubic algorithm always returns Failure, and the planted blocks in first-axis fibers span the whole tensor space. The six-site matrix-only repair algorithm therefore always succeeds, even after all tensor labels are removed. The two smaller numerical seeds above have independent direct checks.

## Verification and consequence

On three relabelings of each numerical seed the checker verified 65 recovered ternary blocks on 47,385 arbitrary local configurations and 54 shifted words across both fields. The axis solver returned 15 complete words, totaling 18,438 coordinates. Independent materialized matrix products checked 876,120 entries across the trials. The largest words run at the first powers meeting the coarse distance test, of lengths 2,744 and 3,136. A ternary answer also supplied all intermediate addition states and all bit names for a 4,258-clause proper SAT encoding of its field checks. Four original lifts at both anchor values passed 374,704 native clause evaluations. A separate test checks the shattering bound on 144 translated Boolean samples and all 729 target syndromes of a planted example with an additional uncovered column. [Clean reproduction](../experiments/check_tensor_syndrome_words_with_full_schur_cube.py)

This removes the failure of the published cubic sampler as evidence of classical hardness on these simple, connected examples. A SAT transfer through a different matrix class would still need its worst-case map, its NO condition and a verified bounded-error decision on all YES images. In the certified-YES/infeasible-NO formulation it also faces the independent $`\mathrm{NP}=\mathrm{coNP}`$ consequence. [Dual certificate for the NO promise](a-dual-word-certificate-for-infeasible-full-support-syndromes.md)
