# Independent writes after observing the output parity of every edge

Condition the full unsigned 24-copy physical XOR path on odd output parity at each of its \(k\) edges. On every original-strength layout a mixture of \(R\) policies that independently emit two 12-site halves of each block has full conditional importance second moment at least
\[
                  C\ \ge\ \frac{2^k}{R F}>\frac{2^{0.997k}}{R}.
\]
Each policy may sample all parents first, choose the next edge and split from the parents, printed layout and previously emitted blocks, and generate arbitrary dependent values *within* either half. Its two parts must be independent given that history. Completion of the physical variables after emitting the outputs can be arbitrary. New random choices shared between the two halves must be included in the policy label if the conditional kernel would otherwise cease to be a product. The bound permits the proposal to spend mass on wrong syndromes.

If a proper split can have any two nonempty part sizes, the corresponding bound is \((24/23)^k/(RF)\), still exponential for polynomial \(R\). Here \(F\le\exp[144k(2^{-96}+.01/1024)]\). An exact sampler for the same observation already exists. It generates complete parity-conditioned blocks and restores physical interactions. [Full conditional sampler](observing-the-parity-of-the-physical-xor-outputs.md) · [Uniform physical comparison](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

## Exposing the common parity

Let \(U\) be the mixture of the two empty homogeneous charts conditional on the all-odd observation. Let \(P\) be the true joint law of parents and outputs under that observation. The upper bound for the unnormalized weight of any such atom, and the two empty terms in the denominator, give \(P\le F U\) pointwise. In both charts, given parents, different edge blocks are independent, and the 24 outputs inside each block are exchangeable conditional on odd parity. At any sequence of completed blocks, \(U\)'s law for the next block is still a mixture of exchangeable odd laws. This remains valid when the next location is a function of the exposed history.

The parity of one part agrees with the complement of the other part's parity. For an exchangeable odd law and a split \(h\mid24-h\), where \(1\le h\le12\), either value of this shared bit has probability at least \(h/24\). To prove this, fix the number of ones, which is odd. Uniformly pair the 24 positions and choose \(h\) of those pairs uniformly. Choose one position fairly and independently from each selected pair. The selected positions form a uniform \(h\)-set. At least one of the 12 pairs is mixed. The chance of selecting a mixed pair is at least \(h/12\). On this event the selected parity is fair, even conditional on the pairs and their selection. This proves the floor, sharp on a single uniformly placed one. In particular every 12-site half parity is exactly fair.

For the next product draw, project each side onto its parity, complementing the right side. The target has a diagonal law \(p_i\) and the proposal has a product \(a_i b_j\). Their affinity is at most
\[
            \sum_i\sqrt{p_i a_i b_i}
            \le \sqrt{\max_i p_i}\sum_i\sqrt{a_i b_i}
            \le\sqrt{1-h/24}.
\]
Forgetting coordinates increases affinity. Multiplying the one-step upper bounds follows by backward summation of the affinity on the policy's history tree. The initial parent affinity is at most one. Thus a single 12/12 policy has affinity at most \(2^{-k/2}\) to \(U\), and every proper-split policy has affinity at most \((23/24)^{k/2}\). For a mixture of weights \(w_j\) multiply the bounds by \(\sum_j\sqrt{w_j}\le\sqrt R\), and passing to \(P\) costs at most \(\sqrt F\). Hölder gives \(C(P,Q)H(P,Q)^2\ge1\), and projection to the parents and outputs can only reduce the full second moment. This proves both claims.

## Exact support and a control with known parents

There is a temperature-independent bound for proposals supported on the observation. With a fixed parent word, take the counting law that is uniform on the prescribed-parity fiber independently at every edge. This applies to any vector of odd or even syndromes. Every compatible product kernel on a proper split fixes the two part parities individually. Under the counting law the newly imposed half parity has probability exactly \(1/2\), for every nonempty proper split. Iterating shows that the counting measure of one compatible policy's support is at most \(2^{-k}\), including adaptively chosen splits and edge order. Parents with zero component mass contribute nothing. The physical conditional is positive at every compatible output for every parent word. Consequently a proposal that always satisfies the observation and has finite second moment needs at least \(2^k\) components. This statement also covers exact representations.

In either homogeneous chart with parents supplied and all edges odd, the \(k\) half parities of fixed 12/12 splits are independent fair bits. Given them, the two halves have independent conditional laws, sampled by the two-state parity recursion. Share \(b\) of these bits, and at the other edges allow the two sides to draw their parity labels independently and fairly before generating their local conditional words. On every compatible word the resulting probability is \(2^{-(k-b)}\) times its target probability. Consequently \(2^b\) components give exactly \(C=2^{k-b}\) for that reference law. This identifies the exponential scale before the physical interactions are restored.

Run `python3 -B experiments/sharing_parity_across_xor_path_cuts.py`. The rational checks cover 552 slice and parity identities, 35 shared-label moments, and 576 compatible rectangles on four two-edge syndromes. They also compare 640 heterogeneous-odds conditional parity tables. [Reproducer](../experiments/sharing_parity_across_xor_path_cuts.py)
