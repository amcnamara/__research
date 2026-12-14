# Exact sign reversal and the cost of matching weak spin couplings

At the uniform positive-NAE leaf convention, any finite connected graph with two distinct terminals has a nonzero transmission. Two such graphs cannot have opposite transmissions of precisely the same magnitude. A modular invariant proves this for **all** unpinned two-terminal topologies. For parallel paths there is nevertheless a way to match any prescribed finite number of weak-coupling coefficients, together with an exact minimum size for doing so. This addresses the polarity error in the [weak source-phase construction](weak-paths-for-uniform-optimum-phases.md).

## A congruence shared by every finite graph

After integrating the leaves, a vertex word has weight $`2^{k(x)}`$, where $k$ is its cut size. Fix the first terminal to $+$. Let $a$ count perfect extensions with the other terminal positive, and $b$ those with it negative. Only the all-positive data word has odd weight in the connected graph, so $a$ is odd and $b$ is even. In fact if $`\lambda`$ is the minimum cardinality of an edge cut separating the terminals, then $`2^\lambda`$ divides $b$, since every contributing word cuts at least that many edges. The transmission is $z=(a-b)/(a+b)$. It has odd denominator and satisfies
```math
                 z\equiv 1\pmod {2^{\lambda+1}} .
```
Congruence for a rational with odd denominator means multiplying the numerator by the inverse denominator modulo the indicated power of two. In particular $z$ is nonzero, and both $z$ and $-z$ cannot arise for connected graphs since every transmission is $`+1\bmod 4`$. Components away from a connected terminal pair multiply both conditional counts by a common positive factor and can be discarded. Terminals in distinct components have transmission zero. This arithmetic obstruction is compatible with exponentially weak real transmissions of either sign. A terminal pin, a signed readout, or a different edge activity changes the setup.

## Optimal parallel paths for a finite Taylor accuracy

Take an odd length $`L\ge3`$ and put $`t=3^{-L}`$. An additional $j$ edges multiply the transmission by $(-1/3)^j$. A bundle of paths with private interiors sums their individual signed log couplings $`\mathop{\mathrm{atanh}}\nolimits(z_j)`$, where $`z_j=(-1)^{j+1}3^{-j}t`$. To construct negative and positive log couplings of equal magnitude through order $2h-1$, define
```math
       P_h(X)=\prod_{r=0}^{h-1}(1-3^{2r+1}X)
              =\sum_{j=0}^{h}(-1)^jN_j X^j .
```
For even $j$ put $`N_j`$ paths of length $L+j$ in the negative network. For odd $j$ put $`N_j`$ such paths in the positive network. Each $`N_j`$ is a positive integer. The common linear magnitude is $`H_h t`$ with $`H_h=P_h(-1/3)/2`$. Writing $`J_-,J_+`$ for the two **absolute** log couplings, the exact difference is
```math
   J_--J_+=\sum_{r=h}^\infty \frac{t^{2r+1}}{2r+1}P_h(3^{-(2r+1)}) .
```
Indeed these are the power series of the positive path magnitudes with alternating multiplicities. Each coefficient evaluation in the last series is strictly between zero and one. The residual lies strictly between zero and $`t^{2h+1}/[(2h+1)(1-t^2)]`$. The first unmatched coefficient is exactly $`\prod_{k=1}^h(1-3^{-2k})/(2h+1)`$. Applying $`\tanh`$, which is one-Lipschitz on the real line, preserves the error bound on the transmissions. At $h=1$ this recovers the single odd and three even paths. At $h=2$ the counts are $1,30,81$ at lengths $L,L+1,L+2$, giving a fifth-order mismatch.

The total number of paths across both networks is **exactly minimal** for this parallel-path convention with unweighted paths. Permit any finite multiset of nonnegative extra lengths $j$ on either of the two terminal pairs, including mixtures of positive and negative paths within each network. Keep these lengths and multiplicities fixed as $L$ grows through odd integers. If the two signed couplings sum to $`O(t^{2h+1})`$, let $`M_j`$ be their total multiplicity at each extra length, and form $`Q(X)=\sum_j(-1)^j M_jX^j`$. By the convergent odd-power expansion all $`Q(3^{-(2r+1)})=0`$ for $`0\le r\lt h`$. The product $`P_h`$ divides $Q$ over the rationals and is primitive since its constant term is one. Gauss' lemma gives an integer polynomial quotient. Evaluating at $-1$ shows that every nonempty design has
```math
         \sum_j M_j \text{ a positive multiple of }
              P_h(-1)=\prod_{r=0}^{h-1}(1+3^{2r+1}) .
```
Our construction attains this lower bound. In particular matching through order $2h-1$ costs $`3^{h^2+O(1)}`$ incident paths. A fixed physical degree restricts the attainable order with these bundles. This optimality proof concerns parallel paths with the stated fixed offsets; more general networks are constrained by the congruence above.

For the source interpretation, on one interaction between **fixed** native endpoint signs with product $`x_i x_j`$ and signed pair coefficient $`e_i e_j`$, the actual logarithmic interaction is
```math
       -\tfrac12(J_-+J_+)e_i e_j x_i x_j
       -\tfrac12(J_--J_+)x_i x_j .
```
The second term adds an unsigned pair energy independent of the printed literal signs. Across $B$ synchronized interactions, the difference of this extra log weight between any two words is at most $`B(J_--J_+)`$. This gives a rigorous design test when sign mismatch limits the desired accuracy. Fluctuations inside the source fibers can produce other errors and need their own bounds. Fixed small $h$ changes a polynomial construction by constants but can have a large degree cost already at $h=2$. [Exact graph and coefficient checks](../experiments/matching_opposite_weak_spin_couplings.py)
