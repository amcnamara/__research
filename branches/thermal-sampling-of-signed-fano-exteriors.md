# Thermal exterior sampling at a fixed Fano body

On a recognized pair-shared Fano packet chain, fix the entire body, including each physical port, and give every failed native NAE row a rational factor \(0<t<1\). There is a polynomial-time sampler whose distribution \(q\) on the exterior bits satisfies
\[
            (1-\varepsilon)\pi(x)\le q(x)\le(1+\varepsilon)\pi(x)
            \qquad\text{for every exterior word consistent with the pins}.       \tag{1}
\]
Here \(\pi\) is the exact conditional law. The time is polynomial in the printed size and \(\log(1/\varepsilon)\) at each fixed \(t\). The exterior partition function has a fully polynomial randomized approximation scheme (FPRAS), including under arbitrary exterior pins. Both results permit mixed port triples, signed sharing and arbitrary sharing graphs. Each of the two packet signatures separately rules out an exact local planar matchgate in any invertible two-state bases. The sampling algorithm uses a Markov chain on pairs of values assigned to the two ends of an exterior site. [Native loss calculation and exact optimizer](minimum-exterior-loss-at-mixed-fano-ports.md) · [Half-edge winding theorem](https://arxiv.org/abs/1301.2880)

## A rank-three cut at every positive temperature

Write \(d\) for the number of exterior exceptions to the default determined by the majority of the three signed port values. The six literal packet rows have failure counts \(L_C=(0,0,1,3,6)\) for a coherent triple and \(L_M=(2,1,1,2,4)\) for a mixed triple. Consequently \(f_d=t^{\binom d2}\) and \(g_d=t^{2-d}f_d\) are the two thermal weights. A sign at an individual terminal permutes its two indices.

Separate any two of the four legs from the other two and form the \(4\times4\) matrix of the sixteen weights. In local exception coordinates, the two middle rows are identical, as are the two middle columns. The remaining three-by-three submatrix for \(f\) is \(H_{ij}=f_{i+j}\), \(0\le i,j\le2\). Since \(H_{ij}=f_i f_j t^{ij}\), the Vandermonde determinant gives
\[
              \Delta_t=\det H=t^3(t-1)^3(t+1)\ne0.                       \tag{2}
\]
For \(g\), \(H\) is multiplied by \(t^2\) and scaled on both sides by \(\operatorname{diag}(1,t^{-1},t^{-2})\). Its determinant is exactly (2) again. Thus all three two-against-two cuts have rank three. Changing basis on any individual leg multiplies a cut matrix by invertible matrices on the left or right, preserving rank.

For a planar perfect-matching gadget with terminals \(1,2,3,4\) in cyclic order, a nonzero signature \(G\) has one parity. In even parity its terminal weights satisfy
\[
     G_{\varnothing}G_{1234}-G_{12}G_{34}
         +G_{13}G_{24}-G_{14}G_{23}=0.
\]
Across the contiguous cut \(12\mid34\), the matrix has two parity blocks of size two whose determinants are opposite, up to row or column order. They are either both nonsingular, giving rank four, or both singular, giving total rank at most two. In odd parity complementing one terminal gives an even signature with the same cut rank. This also follows by attaching a single unit edge to that external vertex. Equation (2) excludes every cyclic order, every choice of planar internal graph and every choice of separate invertible complex matrices on its four terminals. In particular a common orthogonal basis for the packets, signed edges and pins cannot realize them. Equality and disequality themselves have planar signatures, respectively the even two-terminal edge and the odd two-edge path. A fixed bit has a one-entry unary parity signature. [Cai and Gorenstein, *Matchgates Revisited*, §§3–5](https://theoryofcomputing.org/articles/v010a007/) · [General contiguous-cut rank lemma](cactus-tensor-ports.md)

There is a quantitative statement for real orthogonal or complex unitary changes of basis. Let \(\sigma_1\ge\sigma_2\ge\sigma_3>0=\sigma_4\) be the singular values of a native cut. For any matchgate cut, the two block determinants have equal absolute value. This pairs its singular values into pairs of equal product, or leaves at most two nonzero singular values. In decreasing order they therefore obey \(\tau_1\tau_4=\tau_2\tau_3\). Unitary port changes preserve these values. If the two matrices are within operator norm \(\eta<\sigma_3\), singular-value perturbation gives
\[
       \eta(\sigma_1+\eta)\ge(\sigma_2-\eta)(\sigma_3-\eta),\qquad
       \eta\ge\frac{\sigma_2\sigma_3}{\sigma_1+\sigma_2+\sigma_3}.
\]
The latter bound also holds for \(\eta\ge\sigma_3\). Orthogonally compressing the repeated middle row and column scales \(H\) on both sides by \(\operatorname{diag}(1,\sqrt2,1)\), so \(\sigma_1\sigma_2\sigma_3=2|\Delta_t|\). The native Frobenius norm is at most four. Hence \(\eta\ge|\Delta_t|/(8\sqrt3)\). A single such matchgate whose output entries approximate all native weights to relative error \(\varepsilon\), allowing an overall scale, must have \(\varepsilon\ge|\Delta_t|/(32\sqrt3)\).

## The winding decomposition, including arbitrary signs and pins

Each exterior site occurs in one or two packets. Give it an edge connecting its two packets, with a weight-one unary endpoint for a private site. The edge variable is its physical bit. Each incidence computes the exception bit by complementing that physical bit when its local default is one. Pinning a site substitutes its value in each incident table and removes that edge. For \(P\) packets there are at most \(4P\) free edges. On a coherent assignment the product of the remaining tables is exactly \(t\) raised to the packet loss. Multiplication by \(t\) raised to the fixed body-row loss restores the entire native weight.

For two assignments \(x,y\) to one table, a winding decomposition writes \(F(x)F(y)\) as a sum of nonnegative terms indexed by partitions of their differing coordinates into pairs and, for odd size, one singleton. Each term must be invariant under flipping the corresponding block in both assignments. Here is a certificate using only the five native weights. Undo the literal signs. If \(m\le4\) coordinates differ, and \(s\) agreed or fixed coordinates are one, set
\[
                  h_i=f_{s+i}f_{s+m-i},\qquad 0\le i\le\lfloor m/2\rfloor .
\]
Use \(g\) in the same formula for a mixed packet. The native weights are positive and log-concave, since their loss differences increase. Thus \(h_i\) is nondecreasing toward the middle. Give a partition weight \(v_j\), where \(j\) counts its pairs on which \(x\) has unequal bits.

| Differing coordinates \(m\) | Weights \(v_0,v_1,v_2\) as applicable |
|---|---|
| 0 or 1 | \(h_0\) |
| 2 | \(h_0,h_1\) |
| 3 | \(h_0/3,(h_1-h_0/3)/2\) |
| 4 | \(h_0/3,h_1/3,(h_2-h_0/3)/2\) |

For three differing positions and one minority bit, one partition pairs equal bits and the other two pair unequal bits. For four positions with a two-two split, one partition pairs equal bits twice and the other two pair unequal bits twice. A one-three split always has one mixed pair. These counts give exactly \(h_i\) in every case. Flipping a whole block preserves \(j\). The local XOR with any vector of incidence signs commutes with these simultaneous flips. Fixed coordinates never appear in a differing block. The same certificate handles every pinning and all signed identifications, even when the signs around a sharing cycle multiply to minus one. All the restricted tables are strictly positive, hence satisfy McQuillan's strictly terraced condition as well. This local derivation is the arity-four case of the established winding result for antiferromagnetic line-graph factors. [Dyer, Heinrich, Jerrum and Müller, Theorem 4 and Lemma 6](https://arxiv.org/abs/2005.07944) · [Winding and randomized counting, McQuillan, Theorems 4 and 11](https://arxiv.org/abs/1301.2880)

## A pointwise sampler and relative counting on the original exteriors

Let \(m\) now denote the number of **free exterior sites**. Split each into two physical half-bits and give a half-word the product \(W\) of its packet weights. Pad a private bit with its weight-one opposite endpoint. Let \(\Omega_0,\Omega_2\) contain the half-words with zero or two disagreeing edges, respectively. For a specified pair of disagreeing edges, flip a designated endpoint of each. The map to \(\Omega_0\) is bijective on that pair's configurations. A single half-bit can increase native packet loss by at most three, also when other sites are pinned. With \(H_i=\sum_{\Omega_i}W\),
\[
             H_2/H_0\le {m\choose2}t^{-6},\qquad
             R=1+\lceil {m\choose2}t^{-6}\rceil.                         \tag{3}
\]
Independently sample two half-bit indices uniformly with replacement. Propose flipping both and reject if the result has more than two disagreements. Otherwise use the ordinary Metropolis acceptance \(\min(1,W'/W)\). Two equal indices produce a self-loop. The product of the local winding functions is windable. Restricting this product to even total half-bit parity gives an even-windable function, by adding a parity bit and pinning it to zero. Every state in \(\Omega_0\cup\Omega_2\) has even parity. McQuillan's Theorem 11 applies to exactly this chain, with \(n=2m\), stationary law \(\Pi\) proportional to \(W\), and
\[
       d_{\rm TV}(P^T(z,\cdot),\Pi)
       \le\tfrac12\Pi(z)^{-1/2}\exp[-T/((2m)^4R^2)] .
\]
The zero half-word has \(\Pi(0)\ge t^{6P}2^{-2m}\), since every packet has loss at most six. On \(\Omega_0\), each exterior word has \(\pi(x)\ge t^{6P}2^{-m}\). Fixed body-only rows cancel from these conditional probabilities. [Near-assignment chain and parity reduction, §§3.5 and 6](https://arxiv.org/pdf/1301.2880)

Here are explicit bit and time bounds for (1). Put \(h=6P\lceil\log_2(1/t)\rceil\), \(L=m+h+\lceil\log_2(1/\varepsilon)\rceil\) and \(\chi=2^{-L}\). Run independently restarted chains from zero for
\[
 T=(2m)^4R^2(2m+h+L+\lceil\log_2R\rceil+5)
\]
steps per trial. The displayed mixing estimate is at most \(\chi/(32R)\). For each index and acceptance coin use a fresh dyadic grid with \(b=L+\lceil\log_2(32RT(4m+1))\rceil\) random bits. Each index distribution differs from uniform in total variation by at most \(2m\,2^{-b}\), and an acceptance threshold differs by at most \(2^{-b}\). Summing across the trajectory costs at most \(\chi/(32R)\). The terminal law is within \(\chi/(8R)\) of \(\Pi\), so it belongs to \(\Omega_0\) with probability at least \(1/(2R)\). Conditioned on acceptance its distance from \(\pi\) is at most \(\chi/2\), by dividing the errors of the joint event and its probability by the acceptance probability.

Return the first consistent word within \(2R(L+2)\) independent trials, using the consistent zero word on exhaustion. The exhaustion probability is at most \(\exp[-(L+2)]<\chi/2\). The final variation error is at most \(\chi\), which by the atom bound implies (1) simultaneously on every word. In particular \(\sum_x\pi(x)^2/q(x)\le1/(1-\varepsilon)\) for \(0<\varepsilon<1\). For up to ten free sites the implementation uses enumeration and one dyadic draw of sufficient precision. These bounds are polynomial even when \(t^{-1}\) is at most a fixed polynomial in the input size, with the rational parameter supplied in binary.

For relative counting, use the computable weight \(W(0)\) of the all-zero free exterior word and the identity \(Z=W(0)/\prod_i p_i\). Here \(p_i\) is its next zero probability given the previous zeros and the supplied pins. Changing one consistent site changes at most two packet costs by at most three each, giving \(p_i\ge b_0=t^6/(1+t^6)\), including after conditioning. For requested relative error \(\varepsilon\) and failure probability \(\alpha\), sample each prefix independently to pointwise relative precision \(\rho=\varepsilon/(16m)\). Estimate its zero frequency to additive \(b_0\rho\) with failure probability at most \(\alpha/m\) by Hoeffding's inequality. All \(m\) estimates have relative error at most \(2\rho\) together except with probability \(\alpha\). Their inverse product gives relative error at most \(\varepsilon\) for \(0<\varepsilon\le1\). This is polynomial in input size, \(1/\varepsilon\) and \(\log(1/\alpha)\) at fixed \(t\). It estimates rare pinned partitions directly by rebuilding the pinned tables. The body contribution to the partition function is its explicitly known multiplicative factor. [Sampler and partition estimator](../experiments/thermal_fano_exterior_sampling.py)

A joint algorithm can also release one physical middle-core port per printed block. It integrates all three packets and eight body rows meeting that copy. Concentrated sharing remains tractable under arbitrary exterior pins, and dispersed cubic sharing admits the same pointwise sampler at every fixed temperature after summing the private exteriors. [Released-port theorem and its pinned counterexample](thermal-fano-sampling-with-released-physical-ports.md)

The checker compared 18,432 native six-row words with the two local costs, including every physical port configuration of each signed test packet. It tested 480 signed cuts before and after independent invertible changes of bases, 1,458 even and odd Pfaffian controls, 16,384 local pair identities and 40,960 block flips. On connected inputs with both possible signs around a triangle of shared exterior sites it verified 54 pinned full weights, 960 detailed-balance transitions and 64 bounded-bit draws. Exact propagation of the 12-bit half-edge kernel from zero for 128 steps gives maximum accepted-word relative error below 0.000343 on those two triangles. The 64 end-to-end draws use the small-instance enumeration branch. The general running-time guarantee comes from (3) and the mixing theorem. The complete native body remains supplied throughout, and the thermodynamic parameter here weights **native failed rows**. Generating the body of a general YES instance and sampling additional microscopic compiler variables remain separate problems. [Exact-arithmetic controls](../experiments/check_thermal_fano_exterior_sampling.py)

    python3 -B experiments/check_thermal_fano_exterior_sampling.py
