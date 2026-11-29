# Exchangeable flips at the signed literal-vote trap

Consider the second wrong-vote signing on the connected high-girth tripartite OR source. It has \(n\) sites per part, common degree \(D\ge12288\), \(s=Dn\) printed source rows, strict literal votes \(v\), and a perfect planted word \(w\). A candidate is \(v\oplus X\). Let \(E\) be the event that one of its four kernel translates can attain ordinary loss below \(3s/32\) after at most \(\lfloor n/512\rfloor\) informed site edits. The event scores the reported word directly. The two registered five-row physical targets have ordinary passing probability at least \(\vartheta=1-2^{-18s}\). [Signed construction and physical transfer](signed-literal-votes-at-a-wrong-parity-minimum.md#scoring-independent-changes-of-the-signed-votes)

If \(X\) is invariant under *independent* permutations within each part, then
\[
                  \Pr(E)\le 4e^{-n/23000}.
\]
The three counts of flipped votes may have any joint law. Sampling without replacement and fixed quotas are included. Even among \(R\) adaptive candidates whose masks have this symmetry conditional on each past report, any selection, allowed edits, and completion preserving the reported old word have full reverse second moment \(C\ge\vartheta^2 e^{n/23000}/(4R)\). Dependence between different candidates is also allowed if their individual marginal mask laws have the symmetry.

## A uniform tail on every count orbit

The direct product of the three symmetric groups acts transitively on each triple of counts. Conditional on counts \(k_1,k_2,k_3\), the invariant law therefore consists of three independent uniform subsets of those sizes. Every printed row sees the same product of three Bernoulli laws on its relative mask. A shift complements two of the counts and gives another such law.

In the ideal layer table of the second signing, every one of the eight relative masks is forbidden on at least \(7s/64\) rows. There are \(D_r n\le s/128\) reserved rows and at most \(n\) matching changes. Thus the mean ordinary loss \(V\) on every orbit is at least \(7s/64-D_r n-n\), including at extreme counts. Each informed edit can save at most \(D\) rows. The gap from the unedited loss necessary for a pass is at least \(\delta Dn\) with
\[
             \delta=3/512-1/D\ \ge\ 71/12288.
\]

Let \(t_u\) be the number of rows at site \(u\) forbidding a relative one on that site. In every part the ideal unreserved layers have \(33(D-D_r)/64\) such incidences at each site. The reserved incidences add from zero to \(D_r\), and the matching can change the count by at most one. Thus \(|t_u-t_z|\le D_r+2\) for sites in the same part. A swap replacing zero by one at \(u\) and one by zero at \(z\) can increase loss by at most \(t_u+(D-t_z)\). The reverse change satisfies the corresponding bound. Consequently every swap changes \(V\) by at most \(L=D+D_r+2\le129D/128+2\).

Expose an ordered uniform sample of the minority positions in each part, using the zeros if they are fewer than the ones. This takes \(K=\sum_i\min(k_i,n-k_i)\le3n/2\) reveals. Given the current prefix, completions at any two possible next positions are paired by transposing those two sites. Each paired loss differs by at most \(L\), so each increment of the Doob martingale has conditional range of width at most \(L\). The bounded-range martingale inequality gives
\[
 \Pr(V\le\mathbb EV-\delta Dn)
 \le \exp[-2(\delta Dn)^2/(K L^2)]
 \le \exp\!\left[-\frac{4\delta^2 n}{3(129/128+2/D)^2}\right].
\]
For \(K=0\) the loss equals its mean. The rate is at least \(5041/115059747>1/23000\). Union over four shifts, then average over counts. The edit choice already entered through the unedited threshold. Union over candidates gives the passage bound, and event Cauchy–Schwarz transfers it to the full physical moment. [Fixed-count and native swap checks](../experiments/check_exchangeable_signed_vote_masks.py)

## Information about the placement of flips

Let \(Q\) now be any joint law of \(R\) candidate **relative flip masks**, before selection, shift and edits. Symmetrize the full transcript by applying a single uniform permutation per part to all \(R\) masks, with the three permutations independent. Write \(\bar Q\) for this law. Its candidate marginals satisfy the orbit bound even if the original candidates used adaptive, correlated randomness. Put \(a=\min(1,4R e^{-n/23000})\). Under \(\bar Q\), the probability that any candidate permits a passing report is at most \(a\).

If the actual reporting procedure passes with probability \(p>0\), the union event has \(Q\)-probability at least \(p\). Hölder applied to the likelihood ratio on this event gives, for every fixed order \(\lambda>1\),
\[
 D_\lambda(Q\Vert\bar Q)\ \ge\ \log(1/a)+\frac{\lambda}{\lambda-1}\log p .
\]
The group average includes the identity, so \(Q\) is absolutely continuous with respect to \(\bar Q\). If the full reported law has reverse moment \(C\le B\), then \(p\ge\vartheta^2/B\). In particular
\[
           D_2(Q\Vert\bar Q)\ge n/23000-\log(4R)-2\log B+4\log\vartheta .
\]
Thus even subexponential candidate budgets and full moments require an extensive order-two divergence. Alternatively one can charge the final edited mask relative to \(v\) and use \(R=1\); that measures the information introduced by the reporting operation as well.

For relative entropy, data processing with the event gives \(D_{\rm KL}(Q\Vert\bar Q)\ge p\log(1/a)-h(p)\) when \(p\ge a\), where \(h\) is the binary entropy in nats. Indeed the binary relative entropy is increasing in its first argument above \(a\), and decreases in its second argument up to \(a\). For \(\log(RB)=o(n)\), this yields a lower bound of order \(n/B\), using \(h(p)\le p\log(e/p)\) at \(p=\vartheta^2/B\).

This last order is attained as a comparison of laws. With probability \(1/B\) return a supplied exact full target draw, and otherwise return the all-zero relative mask with any fixed completion. The zero mask corresponds to the failing strict votes. The mixture dominates the target pointwise by \(1/B\), so \(C\le B\). Its actual pass probability is the target pass probability divided by \(B\). The mask law of the zero branch is invariant. Joint convexity of relative entropy bounds the mixture's charge by \(1/B\) times the target mask law's charge. For any single mask, the latter divergence is at most \(3n\log2\), since averaging over its orbit of size at most \(2^{3n}\) retains at least that fraction of its original probability. Thus \(B=n^2\) permits vanishing relative entropy and inverse-polynomial passage. This construction grants a target draw. Efficient general matching recovery remains open.

For a finite mask transcript, a site carries the entire column of its bits across all candidates. The three multisets of columns specify its permutation orbit. At each transcript in an orbit of size \(M\), \(\bar Q\) assigns that orbit's total mass divided by \(M\). This gives an exact evaluator of \(\exp D_2=\sum_O M_O\sum_{x\in O}Q(x)^2/Q(O)\), summing over positive-mass orbits. The checker compares it with explicit simultaneous permutation averages and tests the full moment of the rare exact-target branch including a named helper. The signed-source checker separately exhausts 125 count orbits and 18,432 swap ranges on the 49,152-row second signing, and reconstructs the source from both native printers. [Transcript evaluator and rare-branch controls](../experiments/signed_vote_mask_information.py)
