# Conditional uniform witnesses on closed quaternary addition networks

On a recognizable connected simple cubic packet graph of signed four-digit additions, fix any set of decoded registers to specified digits. Feasibility is decidable in deterministic polynomial time. On a feasible input, the conditional uniform named witness has an exact expected-polynomial-time sampler, and its absolute count admits randomized relative approximation. Both bounds hold for arbitrarily many pins, even when observing them in an unconditioned uniform witness takes exponentially many independent draws. Input size includes the declared name width. [Pinned decision](deciding-and-solving-every-closed-signed-quaternary-addition-network.md) · [Connected acceptance theorem](constant-fair-tree-acceptance-on-all-closed-quaternary-additions.md) · [Implementation](../experiments/componentwise_pinned_quaternary_trials.py)

## Delete the fixed registers

Use the received endpoint permutations, with the sign of the output port absorbed into its permutation. A pin supplies a fixed additive shift to the equation at each end. Delete its edge and retain all vertices, including isolated packets. For component \(i\), write \(e_i,v_i\) for its numbers of free edges and vertices. Choose a spanning tree and try uniform independent digits on its \(d_i=e_i-v_i+1\) chords. Each nonroot equation determines its parent digit through the inverse port permutation. A seed passes when the root equation holds.

Each feasible assignment gives exactly one passing seed. Let \(p_i\) be the success probability. The connected acceptance proof applies to this residual network with point charges. Its reductions already process isolated vertices, leaves and degree-two vertices before reaching their minimum-degree-three graph. The shifts from pins are fixed primitive point charges, and the remaining edge matrices are primitive permutations. Thus every feasible component has \(p_i\ge c\) for the same size-independent constant as in the connected theorem. A feasible tree has \(p_i=1\).

Decide feasibility once and retain each component's first successful seed. Across components these seeds are independent uniforms on their respective fibers. Fill the unique original packet helpers and draw the unused names as independent fair bits. If there are \(a\) unused bits, the complete named count is
\[
                M_{\rm pins}=2^a\,4^{\sum_i d_i}\prod_i p_i.
\]
With \(h\) components containing chords, the expected number of randomized component attempts is at most \(h/c\). Only one pass over deterministic tree components is needed. The returned bits include the received register coordinates, private helpers and padding. The input pins refer to digits in the decoded coordinates. An alternative affine alias for a register requires translating its specified value to those coordinates. [Packet decoding and named completion](../experiments/sampling_closed_quaternary_additions.py)

There is also a quantitative one-register consequence. Given any feasible prefix of pins, fixing one more extendible digit affects one connected component. If deletion leaves it connected, the conditional probability of that digit is \(p'/4p\) with \(p,p'\in[c,1]\). If deletion splits the component in two, it is \(p_1p_2/p\). Thus every extendible value has conditional probability at least \(\min(c/4,c^2)\), independent of the prefix. Ratios of independent estimates of the pinned and unpinned named counts also give relative estimates for nonzero evidence probabilities. For a requested error \(\epsilon\in(0,1)\), relative errors \(\epsilon/4\) on both counts suffice.

## Relative counts from independent component trials

For accuracy \(\epsilon\in(0,1)\), wait for \(r=2+\lceil 8h/\epsilon^2\rceil\) successes separately on each cyclic component. If this takes \(T_i\) trials, use the inverse-binomial estimator \(Y_i=(r-1)/(T_i-1)\). The negative-binomial mass at \(T_i=t\) is \(\binom{t-1}{r-1}p_i^r(1-p_i)^{t-r}\). Cancel one or two factors in the binomial coefficient and sum. This gives
\[
\mathbb E Y_i=p_i,\qquad
\mathbb E\frac{(r-1)(r-2)}{(T_i-1)(T_i-2)}=p_i^2,\qquad
\mathbb E Y_i^2\le\frac{r-1}{r-2}\,p_i^2.
\]
The final inequality uses \((T_i-2)/(T_i-1)\le1\). This estimator for one Bernoulli probability is classical. [Mendo, inverse-binomial estimation](https://arxiv.org/abs/1001.3084)

Independence makes the product, times the known power of two, unbiased for \(M_{\rm pins}\). Its relative variance is at most \(\exp(\epsilon^2/8)-1<\epsilon^2/7\). Chebyshev gives failure below \(1/7\) for one batch. The median of \(8t+1\) independent batches fails with probability below \(2^{-t}\) by Hoeffding. The expected number of local attempts is \(O(h^2\epsilon^{-2}t/c)\) for \(h>0\). Empty fibers and forests are decided and counted exactly. The algorithm uses no numerical value of \(c\).

## A connected family with exponentially rare evidence

Make a ring of \(m\ge2\) copies of a diamond, each a \(K_4\) missing the edge between its terminals. Join the right terminal to the next left terminal by a new register. In physical digit coordinates choose positive contributions at both ends of every edge. These are legal signed frames for the addition packets. With connector digits \(l,r\) fixed at one cell, call the terminal-to-interior digits \(a,b\) on the left and \(d,e\) on the right, listing the two interior vertices in the same order. The central edge has digit \(f\). The four equations reduce to
\[
 b=-l-a,\quad e=-r-d,\quad f=-a-d,\quad 2(a+d)=-l-r\pmod4 .
\]
Exactly eight of the sixteen \((a,d)\) pairs pass if \(l,r\) have the same parity, and zero pass otherwise. All connector digits on the ring must therefore have one common parity. Each of the \(2^{m+1}\) admissible connector records has \(8^m\) completions. Its probability under the uniform witness is \(2^{-(m+1)}\).

The full graph has \(6m\) edges and \(4m\) packets. A single unconditioned fair tree trial hits a specified admissible record with probability \(8^m/4^{2m+1}=2^{-m-2}\). After deleting the specified edges, simultaneous success of fresh component seeds still has probability \(2^{-m}\). Retaining independently successful cells instead costs exactly \(2m\) local trials in expectation. Free padding multiplies all the counts by the same factor. [Literal ring and pin checks](../experiments/check_componentwise_pinned_quaternary_trials.py)
