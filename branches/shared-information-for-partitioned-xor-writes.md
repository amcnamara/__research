# Shared information in parent-conditioned physical XOR writes

On the connected \(k\)-edge, 24-copy XOR path, give the sampler the exact physical parent vector \(H\). Before each complete output block \(W_j\), let it choose a countable shared label from \(H\), the earlier blocks, and all past labels. Given this history and the new label, it draws independently on the parts of any proper partition of the 24 sites. Each part can use an arbitrary joint law. Count every shared initial choice. On the all-strength layout with a connected tree of conditional covariances, the minimum expected conditional Shannon cost for full relative second moment at most \(M\) is
\[
                  \Theta_{a,J,K}(k/M)
\]
uniformly for polynomial \(1\le M\le k^D\), for every fixed \(D\). The same order holds for a maximum target-to-proposal likelihood ratio of at most \(M\). In both cases it extends to \(M\le \exp(c_{a,J,K}k)\) at a sufficiently small fixed \(c_{a,J,K}>0\). The upper bound uses exact target conditionals. The lower bound already holds for the information the outputs actually reveal about the private label history. [Physical layout and prefix theorem](partitioning-writes-in-a-physical-xor-block.md) · [Earlier terminal-kernel entropy bound](shannon-cost-of-terminal-choices.md)

## Information revealed along the output history

Write \(P=\pi_{H,W}\), \(Q=Q_{H,W}\), and \(C=C(\pi,Q_{\rm full})=\sum\pi^2/Q_{\rm full}\) for any physical completion. Use \(X_j=(H,W_{<j})\) for the public prefix, \(L_0\) for an initial label and \(L_j\) for the fresh label of block \(j\). The Shannon budget in bits, under the proposal's joint labelled law, is
\[
 B=H_Q(L_0\mid H)+\sum_{j=1}^k H_Q(L_j\mid X_j,L_{<j}).
\]
If an initial choice is charged before drawing the parents, its unconditional entropy only increases this budget. Hidden randomness within different parts is independent conditional on the specified labels and public prefix. A shared random choice of partition or kernel is included among the labels.

The quantity that enters the proof is
\[
 I_{\rm out}=\sum_j I_Q(W_j;L_{0:j}\mid X_j)
      = B-H_Q(L_{0:k}\mid H,W_{1:k})\le B.                            \tag{1}
\]
Indeed, appending the label to the hidden history adds its conditional entropy, then revealing \(W_j\) subtracts exactly the indicated mutual information. Sum these differences. This proves (1) for finite \(B\) with countable labels. The lower bound on \(I_{\rm out}\) below also applies directly when \(B\) is infinite. Charging only \(I(W_j;L_j\mid X_j)\) could omit information supplied by an earlier persistent label.

Let \(G_j\) be a set of public prefixes where the physical next-block law \(P_j(\cdot\mid X_j)\) has total variation distance at least \(d>0\) from **every** law factored over a proper partition. Put \(p_k=k^{-1}\sum_jP(G_j)\). For every finite \(C\),
\[
    I_{\rm out}\ \ge\
       \frac{d^2}{2\ln 2}\frac{k}{C}
       \left(p_k-\frac{2\ln C}{k d^2}\right)_+^2.                    \tag{2}
\]
This bound allows the useful prefixes to depend on the actual parents and the earlier output words. It also applies to other block kernels satisfying the same conditional distance inequality.

To prove it, write \(Q_j\) for the next-block marginal conditional on the public prefix, with its entire private label history averaged out. By the chain rule for relative entropy in nats, Jensen's inequality and projection of the second moment,
\[
   \sum_j\mathbb E_P D_{\rm KL}(P_j\|Q_j)
       \le D_{\rm KL}(P\|Q)\le \ln C(P,Q)\le\ln C.
\]
At a prefix with \(\|P_j-Q_j\|_{\rm TV}>d/2\), Pinsker's inequality charges at least \(d^2/2\) nats. Let \(A_j\) consist of the prefixes in \(G_j\) with distance at most \(d/2\) between those two marginals. Thus \(k^{-1}\sum P(A_j)\ge(p_k-2\ln C/(k d^2))_+\). Choose an independent uniform index \(J_*\in\{1,\ldots,k\}\) and observe \(X_{J_*}\). Cauchy–Schwarz on the joint distribution of this index and a full trajectory gives
\[
       \frac1k\sum_j Q(A_j)
          \ge\frac{1}{C}\left(\frac1k\sum_jP(A_j)\right)^2.            \tag{3}
\]
The location of the event has been randomized only in this proof.

On \(A_j\), every conditional kernel \(K_\ell\) at a label history \(\ell=L_{0:j}\) is a proper partition product. Hence \(\|K_\ell-Q_j\|_{\rm TV}\ge d/2\). At the given prefix the mutual information in (1) equals the posterior mean over \(\ell\) of \(D_{\rm KL}(K_\ell\|Q_j)/\ln2\). Pinsker's inequality gives at least \(d^2/(2\ln2)\) bits there. Summing and using (3) proves (2). The cost is under \(Q\), including those draws that visit few typical physical histories.

## Actual physical prefixes and residual dependence

At every original fixed \(a,J,K\), the published layout reserves \(m=\lfloor c_1 k\rfloor\) tested blocks. With probability \(1-e^{-\Omega_{a,J,K}(k)}\) under the complete physical law, at least \(bm/2\) visited prefixes have covariance at least \(\gamma/4\) on all 23 edges of a tree spanning the outputs of that block. Take those prefixes for \(G_j\). Any proper partition cuts some tree edge, whose endpoints are independent under its product law. Each binary covariance changes by at most three times total variation. Thus \(d=\gamma/12\) works and \(p_k\ge (bm/(2k))(1-e^{-\Omega(k)})\), giving \(p_k\ge p_*>0\) for all sufficiently large \(k\). This uses the full physical prefix distribution with both selector phases included. The eligibility and covariance constants depend only on the fixed compiler. [Full-law frequency estimate](partitioning-writes-in-a-physical-xor-block.md#keeping-the-exterior-physical)

For \(M\le\exp(p_*d^2k/4)\), the parentheses in (2) are at least \(p_*/2\) when \(C\le M\). It follows that
\[
                   B\ge I_{\rm out}\ge
                   \frac{d^2p_*^2}{8\ln2}\,\frac{k}{M}.               \tag{4}
\]
A bound \(D(\pi,Q_{\rm full})=\max\pi/Q_{\rm full}\le M\) also implies \(C\le M\).

The same argument prices residual correlations if the labelled blocks are allowed to violate independence. For the chosen partition at a label history let \(K_\ell^\times\) be the product of that kernel's own marginal laws on its parts. Define the mean conditional total correlation in bits as
\[
 R=\sum_j\mathbb E_Q[D_{\rm KL}(K_\ell\|K_\ell^\times)]/\ln2 .
\]
On \(A_j\), \(\|Q_j-K_\ell^\times\|_{\rm TV}\ge d/2\). The sum of the distances from \(K_\ell\) to these two laws is therefore at least \(d/2\). Their two relative entropies out of \(K_\ell\), in nats, sum to at least \(d^2/4\) by Pinsker and \(2(u^2+v^2)\ge(u+v)^2\). This proves (2) with \(I_{\rm out}+R\) on the left and \(d^2/(4\ln2)\) in the prefactor. Thus the same order of information is necessary if a shared-label mechanism and within-block residual dependence are both available and charged.

## A rare exact branch needs at most one shared bit per block

Use an initial Bernoulli label with success probability \(s=1/M\), independent of the exactly drawn parents. On success, before each whole block draw one chosen site's bit from its physical conditional at the public prefix and share it as the new label. Emit that singleton deterministically and sample the other 23 sites jointly conditional on it and the public prefix. Given the label these two parts are independent. The chosen site can minimize its binary entropy at each prefix. On the default branch use deterministic zero outputs. Complete the other physical variables from their exact conditional given the parents and all outputs. Then \(Q_{\rm full}\ge s\pi\) at every full atom. In particular
\[
    C\le D\le M,\qquad
    B\le h_2(s)+s\sum_j\mathbb E_P\min_i H_P(W_{j,i}\mid X_j=x_j)
       \le h_2(1/M)+k/M.                                               \tag{5}
\]
In the middle expression the entropy of each candidate bit is evaluated at the realized public history \(x_j\). The inequality \(h_2(s)\le s\log_2(e/s)\) proves the upper order in (4)'s full range. If only singletons and matched pairs are allowed, label 22 bits and use one joint table for the last two. The bound becomes \(h_2(1/M)+22k/M\), preserving the order. The pointwise likelihood control and Shannon price require access to these conditional probabilities, including at rare prefixes. Once the physical parents are supplied, deterministic relative scores and exact expected-polynomial draws implement the construction for a fixed singleton at all original couplings. [Executable conditional tables](physical-xor-tables-with-the-parents-supplied.md)

There is also a zero-label control at large exponential moment. At each prefix emit a fair singleton and independently draw the remaining 23 from their true marginal there. The ratio of the true block probability to this product is \(2P(W_{j,i}\mid W_{j,-i},X_j)\) evaluated at the emitted bit. Either bit has conditional physical probability at least \(\epsilon=[1+(342/341)^{17a}]^{-1}\), since its flip changes at most \(17a\) literal factors even at a fixed full physical exterior. The floor survives marginalization. Thus this policy and exact completion give \(D\le D_0=[2(1-\epsilon)]^k\). Using it as the default in (5) permits the smaller \(s=[(1/M-1/D_0)/(1-1/D_0)]_+\), giving zero shared entropy whenever \(M\ge D_0\). [Physical output floor](forests-for-thermal-xor-outputs.md#the-physical-exterior-leaves-independently-noisy-outputs)

The checker enumerates adaptive label histories with persistent and redundant choices, compares their induced marginals to the physical-prefix argument and tests independence and residual correlation separately. At unit moment on its three-block example the label budget is \(4.3690524\) bits, of which the outputs reveal \(2.9190524\). The synthetic trace probabilities, moments and occupation inequalities use rational arithmetic, with entropy identities evaluated numerically. A separate integer transfer joins two three-copy XOR packets on one ternary ring with three actual parent bits. It tests shared-singleton draws and adjacent physical covariances before and after revealing the first complete block. [Reproducible controls](../experiments/information_in_partitioned_xor_writes.py)

    python3 -B experiments/information_in_partitioned_xor_writes.py
