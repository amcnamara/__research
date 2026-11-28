# Exact XOR padding from one unpadded old-word sampler

Fix a connected gap instance and the buffered common-square pair of physical rings. Suppose a callable gives independent exact draws from the old-word marginal of the unpadded ring in expected polynomial bit time. There is an exact expected-polynomial sampler for the **entire padded physical ring** on either promise, using the callable solely on that same unmodified input. It needs no old witness, no partition value, and no queries at other SAT formulas. The ring pair uses common original fixed strengths for the two gaps, and the buffer and degree conditions of the old-word comparison. The guarantee covers YES inputs with any number of satisfying words. [Buffered construction and phase comparison](comparing-the-old-word-before-and-after-xor-padding.md) · [Exact physical completion given an old word](completing-the-padded-physical-ring-from-its-old-sat-word.md)

## Exact rejection within one selector phase

Write \(W_{U,b}(x), W_{P,b}(x)\) for the unnormalized clamped masses at the old word \(x\) in canonical phase \(b\), with ties passive. Write \(U_b,P_b\) for the corresponding conditional old-word distributions and \(w,\alpha\) for the two active probabilities. The buffered comparison supplies \(L_0=2(342/341)^{4a}\) at fixed body repetition \(a\) and positive gains \(r_b(x)=W_{P,b}(x)/W_{U,b}(x)\) satisfying
\[
   \max_x r_b(x)\le L_0\min_x r_b(x),\qquad
   m_1\ge m_0,\quad m_b=\mathbb E_{U_b} r_b .
\]
The latter inequality is the increase of global phase odds. At a representative word \(y=0\) the clamped gas lower scores \(S_{i,b}(y)\) lie in \([W_{i,b}(y)/2,W_{i,b}(y)]\) in the appropriate known physical units. Compute
\[
 H_b=8 L_0\,S_{P,b}(y)/S_{U,b}(y),\quad H=\max(H_0,H_1).
\]
Then \(r_b(x)\le H_b/4\) at every word and \(H_b\le16L_0^2m_b\). In particular \(H\le16L_0^2m_1\). All scales cancel correctly when these same clamped units are used for rejection.

For \(K=H_b\) or \(H\), construct a coin for \(r_b(x)/K\). Run the two-chart race at \(x,b\) between the padded capped gas and the unpadded capped gas with its prefactor multiplied by \(K\). Include both rings' known scale factors in their prefactors. Draw the winning gas, test canonical phase majority and restart the race on failure. The resulting probability that padded wins is \(p=r_b(x)/(K+r_b(x))\le1/5\). Each call costs expected polynomial time by the vacancy-coin construction and the constant lower bound for the majority filter in each chart. These claims remain uniform if the two positive prefactors are extremely different. Independently take an integer \(j\ge1\) with probability \(2^{-j}\). Accept if \(j\) independent doubled coins with parameter \(2p\) all succeed. Their product averaged over \(j\) is \(\sum_{j\ge1}p^j=p/(1-p)=r_b(x)/K\). The existing bounded linear Bernoulli factory at scale two has constant expected input flips here since \(2p\le2/5\). Its stopped walk has bounded round cost for the constant multiplier, and its later stages have geometric continuation bounds. The loop can stop at the first failed doubled coin. [Chart race and linear factory](physical-xor-tables-with-the-parents-supplied.md#choosing-the-chart-exactly-at-inverse-polynomial-precision)

Draw an old word from the supplied callable and use the unpadded clamped chart race with its majority filter to tag it with its true unpadded phase. Accept the pair with the preceding coin at \(K=H\). Repeating to acceptance gives the exact padded joint old-word and phase law. Its mean number of proposals on YES is at most \(32L_0^2\) since \(w\ge1/2\). A second procedure discards every active tag and accepts passive candidates with \(K=H_0\). Its output old-word law is exactly \(P_0\) on either promise. Its mean proposal count is bounded by \(16L_0^2/(1-w)\). All trials use fresh draws. Multiplying these trial counts by a uniform bound on expected per-trial work remains valid when the cost within a trial depends on its output.

## Eight verifications and one rare scalar correction

Let \(N\) be the common selector count. An old word passes when its old clause loss lies strictly below half the advertised old NO budget. Write \(u=U(\mathrm{pass})\), \(q=(1-u)^8\), and \(\delta=2^{-3N}\). On NO, \(q=1\), since no word can pass. On YES, \(1-u\le0.55^N\) so \(q\le2^{-6N}\). The padded active probability is at most \(2^{-3.9N}\) on NO. Both rings have passive probability at least \(2^{-3N}\) on either promise for all sufficiently large inputs: the all-passive, all-zero completion gives the lower bridge scale, while summing both homogeneous upper bounds with all allowed minority defects and bridge factors gives at most \(2(4.1)^N\) times that scale. [Literal passing test](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image) · [Active and passive phase bounds](comparing-the-old-word-before-and-after-xor-padding.md#importance-cost-on-the-two-promises)

With probability \(1-\delta\), check up to eight independent old words. At the first passing word, use independent fresh proposals in the exact unrestricted rejection procedure above. If none passes, call the passive-only procedure. Its combined output law on this branch is
\[
                       D=(1-q)P+qP_0 .
\]
On NO the unrestricted rejection call never occurs and obtaining an unpadded passive tag has constant mean cost. On YES the unrestricted call has bounded mean proposal count, and the contribution from the passive call is bounded by \(16L_0^2q/(1-w)\le16L_0^2\). The verified word itself is discarded. Only its existence affects the choice of sampler.

On the remaining branch enumerate the unpadded and padded physical Boolean assignments using integer cyclic ternary transfer at each assignment. Compute \(q\) and \(\alpha\) as exact rationals and set
\[
                      t=\alpha\left[1+\frac{(1-\delta)q}{\delta}\right].
\]
On NO, \(t=\alpha/\delta\le1\). On YES, \(1-\alpha\ge\delta\) and \(q\le\delta^2\), which imply \((1-\delta)q\alpha\le\delta(1-\alpha)\). Thus \(0\le t\le1\) on both promises. Emit an old word from \(P_1\) with probability \(t\) and from \(P_0\) otherwise. Keep one weighted reservoir in each padded phase while enumerating, so this selection uses no further oracle. The combined active coefficient is exactly
\[
                (1-\delta)(1-q)\alpha+\delta t=\alpha.
\]
The conditional old-word distribution in either component is the same throughout. This proves equality with the padded old-word law atom by atom. After forgetting all temporary tags, complete with an independent padded physical draw conditional on the selected word. It includes the new parents, outputs, private gates, selectors and microscopic spins.

There are at most \(N\) raw variables and private clause gates **combined**, by construction of the selector pool, plus \(N\) selectors and \(N\) rewards. Each enumeration therefore costs at most \(2^{3N}\operatorname{poly}(L)\) bit operations for printed length \(L\). Every integer score has polynomial bit length. The single \(\delta\)-coin pays the enumerations in expectation. These runs can be exponential on their occurrence. The thresholds and measured buffer hold eventually along the specified layout family; its finitely many smaller members can be sampled by direct enumeration. The extension to arbitrary relative orderings or unbuffered pairs would need control of their phase-conditioned old-word gains.

The executable takes a `PairedRings` instance, the original signed clauses in their printed gauge, the old gap, the spacer length and the supplied old-word draw function. Run `python3 -B experiments/check_exact_padded_old_transfer.py`. The rational controls check 480 residual identities on both promises and odds-series tails against eight literal physical mass cells. The small one-selector model exercises the phase-coin code and the finite-size full sampler at weak parameters. The uniform cost at the original strengths follows from the bounds above. [Implementation](../experiments/exact_padded_old_transfer.py) · [Checker](../experiments/check_exact_padded_old_transfer.py)
