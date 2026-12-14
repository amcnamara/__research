# Feedback and entanglement across a physical selector cut

Let $`\pi`$ be the full original-strength positive ring law on a bounded-occurrence gap input, let $X$ be the source word, and let $T$ be the $N$ selectors. Split the observed record $(X,T)$ between two parties, with each receiving between $N/3$ and $2N/3$ selectors. The placement, local operations and initial pure bipartite state may use all the printed clauses. The parties may use independent private randomness, perform local quantum operations, and exchange binary messages in either direction. The public prefix-free protocol tree records the transcript $U$. Remaining physical variables may have arbitrary conditional completion. Write $S$ for the initial entanglement entropy in bits and $`L=|U|`$ for the actual number of bits sent.

For every polynomial budget $`1\le B\le N^{O(1)}`$, the least possible $`S+\mathbb E_Q L`$ over protocols with full importance moment $`C(\pi,Q)=\sum_\omega\pi(\omega)^2/Q(\omega)\le B`$ is $`\Theta(N/B)`$. In fact the two *classical output records themselves* must have mutual information of this order or greater. This holds on every YES and NO output of the specified compiler. With a product initial state, the optimal expected communication under the prefix-free convention is $`\Theta(\max\{1,N/B\})`$. The upper bounds are information-theoretic and use access to the exact target.

## An event forced by the target

Set $`P=\pi_{X,T}`$. On every balanced cut the published physical estimate gives $`H(P,M)=\sum_z\sqrt{P(z)M(z)}\le 2^{-g/2}`$ for all product laws $M$. Here $`g=(N/960)\log_2(1/(1-\delta))`$ with a fixed $`\delta>0`$ determined by the compiler. The estimate permits any placement of the source bits. Grouping physical completions by their observed records gives $`C(P,Q_{X,T})\le B`$ by Cauchy–Schwarz. [Physical product-affinity bound](entanglement-across-physical-selector-cuts.md#product-affinity-on-every-balanced-cut)

The following argument uses only these two inequalities. Write $`q=Q_{X,T}`$, take $`M=q_Aq_B`$ from its actual marginals, and fix $`0<\epsilon<1`$. On
```math
       E=\{z:M(z)\le 2^{-g}P(z)/\epsilon^2\}
```
we have $`M(E)\le 2^{-g}/\epsilon^2`$. On its complement $`\sqrt{P(z)M(z)}\ge 2^{-g/2}P(z)/\epsilon`$, giving $`P(E)\ge1-\epsilon`$. Cauchy–Schwarz on $E$ yields $`q(E)\ge P(E)^2/B\ge q_0=(1-\epsilon)^2/B`$.

By data processing, $`I_q(A:B)=D(q\Vert M)`$ bounds the binary relative entropy between $q(E)$ and $M(E)$. For event probabilities $a,b$ this divergence is at least $`a\log_2(a/(eb))`$, since $`(1-a)\ln(1-a)\ge-a`$. If the following bracket is positive, substituting the bounds on $a,b$ preserves the inequality. Nonnegativity covers the other case. Consequently
```math
        I_q(A:B)\ \ge\ q_0
         \big[g+2\log_2\epsilon+\log_2 q_0-\log_2 e\big]_+ .
```
In particular $`\epsilon=1/(g+1)`$ gives $`I_q(A:B)\ge [g-\log_2 B-2\log_2(g+1)-O(1)]/B`$ for polynomial $B$ and large $N$. The expectation in this relative entropy is under the actual proposal. The target can require a rare proposal event of probability only $1/B$ and still force order $N/B$ output information.

## What a public transcript can convey

Keep private randomness, measurement records and local environments in purifying registers on their respective sides. Conditional on a public prefix, all local operations generating the next public symbol are local instruments. Each conditional branch can be kept pure by retaining its private environments. Between public symbols the purified local maps are isometries. At a transmitted bit, the receiver's reduced state is the average of its next conditional states. Concavity of von Neumann entropy gives that the expected branch entanglement is at most the entropy at the parent. Iterating to depth $d$ and keeping the nonnegative contributions of the terminated leaves proves $`\sum_u q(u)S_u\le S`$ on taking $`d\to\infty`$. Finite expected length implies termination almost surely. This prices even branches on which successful local filtering increases the conditional entanglement. [Vidal, *Entanglement monotones*](https://arxiv.org/abs/quant-ph/9807077)

At each leaf the final records are local measurements of a pure state with entanglement $`S_u`$. A measurement by Alice gives an ensemble of Bob's states whose average has entropy $`S_u`$. The Holevo bound gives $`I_q(A:B\mid U=u)\le S_u`$ for Bob's measurement. Appending the public transcript to each record can only increase their mutual information. Kraft's inequality for the leaf transcripts gives $`H_q(U)\le\mathbb E_q L`$, including variable-length feedback. Thus
```math
 I_q(A:B)\le I_q(A,U:B,U)=H_q(U)+I_q(A:B\mid U)
       \le H_q(U)+S\le\mathbb E_q L+S .
```
This argument allows private information acquired before the last message to enter either output. The public protocol tree specifies the next speaker and the terminating leaves. [Holevo's measurement bound](https://www.mathnet.ru/eng/ppi/v9/i3/p3)

The resource lower bound also survives a free choice among $R$ initial protocols with different balanced cuts. For component $j$ form $`E_j`$ with $`M_j=q_{j,A_j}q_{j,B_j}`$ and $`\epsilon=1/[R(g+1)]`$. Their intersection $F$ has $`P(F)\ge1-1/(g+1)`$ and $`M_j(F)\le2^{-g}R^2(g+1)^2`$ for each $j$. The mixture has $`q(F)\ge P(F)^2/B`$. Averaging the component binary divergences and applying the log-sum inequality bounds their average below by the divergence between $q(F)$ and $`\sum_j w_jM_j(F)`$. This gives the same lower bound on $`\sum_j w_j(S_j+\mathbb E_j L)`$ with an additional $`2\log_2 R`$ in the subtracted error in the numerator. Polynomially many free initial labels therefore preserve the order $N/B$ even when they change the cut.

## Sharpness and the first public bit

Alice can draw a flag of probability $`\lambda=1/B`$ with private randomness. For flag zero she sends a zero and both parties print a fixed word. For flag one she samples the full exact physical target, sends a one followed by Bob's fixed-width share of the word and keeps her own share. The code is prefix-free. The proposal dominates $`\pi/B`$, giving $`C\le B`$. Bob's share has $m=O(N)$ bits at fixed strengths, so the expected length is $1+m/B$ and the initial entanglement is zero. With a product initial state a zero-message protocol gives a product observed law and $`C\ge H(P,q)^{-2}\ge 2^g`$. At polynomial $B$, a feasible communication-only protocol therefore has a nontrivial prefix tree, and every run uses at least one bit. Together with the preceding information bound this proves the communication-only optimum.

To attain the combined optimum even for $`B\gg N`$, use the zero-message pure state with orthogonal local flags on its fixed-word and exact-target branches, of weights $`1-\lambda`$ and $`\lambda`$. Local measurement yields the same mixture. Its entanglement is $`h_2(\lambda)+\lambda S(\sqrt\pi)=O(N/B)`$ for polynomial $B$, because the full output has $O(N)$ bits and $`h_2(\lambda)\le\lambda\log_2(e/\lambda)`$. [Exact-target state construction](entanglement-across-physical-selector-cuts.md#local-measurements-and-the-entropy-budget)

Run the finite controls from the repository root.

    python3 -B experiments/interactive_selector_communication.py

The checker verifies 144 likelihood events for diagonal targets with biased proposal marginals, including 33 strictly positive numerical information bounds. It evaluates 108 two-way qubit protocols in which Alice's first outcome can produce a Bell pair and Bob sends a conditional outcome back to Alice. Their probabilities are rational, and the entropy comparisons use numerical logarithms. On a miniature physical ring it enumerates 256 prefix-coded word transfers, checking their exact moments and expected lengths across a balanced selector cut. [Reproducer](../experiments/interactive_selector_communication.py)
