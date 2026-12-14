# Sparse coherent rotations on the alternating-head cycle

For the native even cycle, a coherent circuit with depth $p$ and $b$ branching anchor rotations pays an amplitude factor at most $2^b$ in the edited-alternation bound. Each of the two alternating orientations can attain the exact one-rotation factor at finite ring size. For any translation-equivariant Clifford circuit on the active wires, **the entire head-difference law** is independent of arbitrary intermediate operations on the shared anchor. Such a circuit needs depth $`\Omega(k/\log k)`$ for polynomial full importance cost, regardless of its anchor rotation budget. [Original circuit assumptions and integrated target](alternating-heads-in-native-phase-circuits.md) · [Fixed-anchor window comparison](windowed-marked-orientations-on-the-native-cycle.md)

## The amplitude budget

Use the same product initialization, single-head translation symmetry, named native cost layers and local measurement as the original lower bound. Write $`a=\lfloor k/(p+1)\rfloor`$, $`0\le\epsilon<1/2`$, and $`I=1-H_2(\epsilon)`$. On every computational-basis anchor history, the probability that the heads lie within $`\epsilon k`$ edits of either alternating word is at most $`\delta=\min(1,2^{1-aI})`$. This uses the disjoint light cones of the translated sets of $a$ heads. The true native law gives these two exact words mass $`2/D_k`$, where $`D_k=(1+\theta)^k+(1-\theta)^k`$ and $`\theta\lt k^{-250}`$.

For each inter-layer anchor operation let $`c_j,s_j`$ be the absolute diagonal and off-diagonal entries of its two-by-two unitary. Write $u,v$ for the absolute initial anchor amplitudes. Sum the history amplitudes separately at the two final anchor labels. The triangle inequality and the uniform bound on the norm of each projected history give event probability at most $`\delta\Gamma`$, where
```math
 \Gamma=\tfrac12\left[(u+v)^2\prod_j(c_j+s_j)^2+
                         (u-v)^2\prod_j(c_j-s_j)^2\right]
 \le\prod_j(1+2c_js_j)\le2^b .
```
Indeed the two products diagonalize the real entrywise-modulus transition matrices in their common symmetric and antisymmetric directions. A diagonal or swapped-basis operation has $`c_js_j=0`$. The product upper bound extends to any mixed initial anchor by convexity. This is the cycle consequence of the original absolute-amplitude bound. [History expansion](the-coherent-retained-spin-in-native-junction-phase-circuits.md#pricing-the-actual-circuit)

For $T$ potentially adaptive candidates with these conditional bounds, the full cost after arbitrary allowed edits and completion is at least $`(2/D_k)^2/(T\delta\Gamma_{\max})`$. In particular a polynomial cost with polynomial $T$ requires $`\sum_j\log_2(1+2c_js_j)\ge aI-O(\log k)`$. This condition applies to the angles as well as their count.

## All even head characters through a Clifford circuit

Assume the active native layers and nonanchor mixers are translation-equivariant Clifford unitaries (including their induced actions after computational-basis pins). Include any final local change of measurement basis in this hypothesis. The common anchor may undergo an arbitrary single-qubit channel at each cut between layers. Set these channels to identities for the moment. At a cut, the backward image of one head $`Z_i`$ through the Clifford suffix is a Pauli string. Its translates have identical Pauli labels on the common anchor, which the translation fixes. For any even set of heads the backward image of their joint $Z$-character is the product of those strings and has identity on the anchor. The overall Pauli sign is retained.

Restore the channels working backwards. Their adjoints preserve every operator with identity on the anchor, so every even character has the same backward image through the true schedule. At the input this image also has identity on the anchor. Thus its expectation equals that with an anchor initially zero and all separate anchor operations omitted. With the native costs diagonal, this yields the frozen-zero native circuit. The proof also allows translation-equivariant Clifford gates between different source and clause sites wherever the fixed-history locality bound applies.

Even characters form a Fourier basis for the functions of a head word modulo simultaneous complementation. The unordered masses $`Q_X(x)+Q_X(\bar x)`$, hence the complete difference law, agree with the frozen circuit. Both the two-orientation event and its $`\epsilon k`$-neighborhood are such functions. This proves the original frozen bound $`Q(\text{alternation after edits})\le T\delta`$ for the coherent Clifford schedule, even when $b$ is much larger than $k/p$. At $T=1$, bounded cost requires $`p=\Omega(k)`$. Product inputs can have arbitrary one-site phases and probabilities. The hypothesis on the whole nonanchor readout matters.

## An actual sharp one-rotation pulse

In the first negative-head clause on every outgoing edge pin the first path bit to zero. The printed row $`(-\mathrm{anchor},v_1,-x_i)`$ then fails exactly when the anchor and head are both one. An addressed $`\pi`$ pulse on these rows implements the controlled string $`W=C_a(\prod_i Z_i)`$. It is available identically on both printers. Start every head and the anchor in $`|+\rangle`$. Apply $`W,e^{i\alpha X_a},W`$; this returns the anchor to $`|+\rangle`$ and gives the data phase $`e^{i\alpha\prod_i Z_i}`$. Finish all heads with $`e^{-i\omega X/2}`$, where $`\omega=-(-1)^{k/2}\pi/(2k)`$.

The two head amplitudes before the final mixer are $`\cos\alpha`$ on $`|+\rangle^{\otimes k}`$ and $`i\sin\alpha`$ on $`|-\rangle^{\otimes k}`$. On a fixed history the measured heads are independent fair bits. In the genuine circuit their law, with $`\sigma=\sin(2\alpha)`$ for $`0\le\alpha\le\pi/4`$, is
```math
               Q_X(x)=2^{-k}\big[1+\sigma(-1)^{|x|+k/2}\big].
```
Both alternating words are enhanced by exactly $`1+\sigma=\Gamma`$. The readout angle is generally non-Clifford. At $`\sigma=1`$ half of the positive target atoms have zero proposal mass. At $`0\le\sigma<1`$, exact target conditional filling gives the finite full moment
```math
 C=\frac{2^k\left[D_k(\theta^2)-2\sigma(1-\theta^4)^{k/2}\right]}
               {(1-\sigma^2)D_k(\theta)^2},
 \qquad D_k(z)=(1+z)^k+(1-z)^k .
```
To see this, weight a word by $`\theta^{2w(x)}`$, with $w$ the number of equal adjacent heads. The unsigned transfer has diagonal $`\theta^2`$ and off-diagonal one. Left multiplication by $`\mathop{\mathrm{diag}}\nolimits(1,-1)`$ inserts its head-weight character and makes its square $`(\theta^4-1)I`$. Taking the cyclic trace gives the signed term in the formula. Also $`Q_X(\mathrm{alternation})\le 2^{2-k}`$ for every angle, so even the best of these pulses has exponential full cost.

The checker propagates the literal selected-row signs on both printers at $k=4,6,8$ and compares all 2,016 head probabilities at three angles. It compares 24 completed moments as exact rationals and 14 explicit history sums. A second native schedule uses active path bits, couplings to the two ends of each edge, and seven coherent anchor pulses with non-Clifford inter-layer anchor rotations. Its 160 complement-orbit comparisons agree with freezing the anchor. [Cost formulas](../experiments/sparse_anchor_rotations_on_the_head_cycle.py) · [Literal gate and full-cost controls](../experiments/check_sparse_anchor_rotations_on_the_head_cycle.py)

    python3 -B experiments/check_sparse_anchor_rotations_on_the_head_cycle.py
