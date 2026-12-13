# A single pinned port array can select the hard residual

Consider the complete doubled incidence reduction. Holding one half of its raw variables fixed leaves an exactly samplable conditional on the single-gate packet layout. Releasing the **central variables in that held half**, while keeping its one occurrence-port array pinned to an explicit word, leaves a conditional from which a SAT decision can be read. There is no need to know any old satisfying assignment to choose the pins. The hardness statements below apply at every originally permitted fixed compiler strength and every legal physical ordering. [Complete reduction](two-conditional-updates-on-the-full-spin-reduction.md) · [Two executable half conditionals at the original strengths](half-conditionals-at-original-packet-strengths.md)

There are two useful ways to pin the array.

* **Pin every port in the first copy to one.** On every YES an exact physical draw from this subcube returns a below-gap word in the **second** copy with probability \(1-e^{-\Omega(m)}\). A uniform efficient quantum sampler accurate to any fixed total variation error less than one on YES therefore puts SAT in BQP. A deterministic relative approximation to the single unnormalized pinned mass on both promises decides SAT in P.
* **Balance the passive pin cost against the active minimum.** One deterministic scan through the ports finds a word for which the two exponents differ by at most two. On every YES the physical named spin has its original active-phase behavior and on every NO it has its original passive-phase behavior, conditional on that one port array. This gives an ordinary positive one-spin promise gap on the same pinned subcube. The choice requires only the printed clauses and incidences.

## The two costs of an anchor

Let the original bounded-occurrence formula have \(m\) nonempty clauses with \(L\) literal occurrences. Use the established deterministic literal gauge in which the all-zero word fails at least \(m/8\) clauses. The incidence copy puts one central bit at each old variable and one port at each occurrence. It tests each clause on its own ports and both implications enforcing equality between each port and its center. There are \(s=m+2L\) source clauses per copy. Use the doubled construction with its published gap \(g=\min(\gamma,1/32)/7\); every NO word in either copy fails at least \(gs\) clauses. An incidence word's loss always bounds the original loss at its central bits from above. Write \(N\) for the total number of selectors. The original bounds give \(N\le32s\), and the physical parameters obey \(\lambda^{g/16}\le1/64,\ \rho^{D_0}\le1.01,\ \zeta\le1/(100\Delta^2)\). The selector degree bound is \(\Delta=8\). [Half reduction and native loss inequality](two-conditional-updates-on-the-full-spin-reduction.md#the-two-sets-of-raw-variables) · [Compiler inequalities](interior-selector-marginal.md)

Freeze only the first copy's ports to \(p\). Write \(w=|p|\). The minimum number of raw failures in that copy, over all possible center bits, is exactly the computable integer
```math
 v(p)=\#\{\text{old tests false on }p\}
       +\sum_i\min\{\#\text{zero ports at }i,\#\text{one ports at }i\}.
```
The first summand is fixed and a majority choice at each center minimizes its disagreements. This formula uses Boolean port **values**, with literal signs applied only in the old tests. The homogeneous passive minimum is \(w\): set every unpinned raw bit and every gate and reward to zero. The homogeneous active minimum on YES is \(v(p)\): choose the minimizing first centers, copy an old witness in the second copy, and set each private gate correctly. Each failed raw test then costs exactly one body violation and all \(N\) rewards are free. The physical ring with its interactions between both copies is retained throughout.

## Exact likelihood comparisons

Let \(B=b_-^M\), dropping the known common private-edge and bridge scales as in the physical compiler. The pinned partition on YES is at least
\[
                    B\,2^N\lambda^{v(p)} .
\]
In either promise the passive-majority part is at most
\[
 B[\rho^{D_0}(1+\zeta)(1+\lambda)^2]^N\lambda^w .
\]
Indeed each nonzero raw bit, private gate or reward charges its own passive violation, with at most \(2N\) such free bits. The minority-selector comparison holds at every choice of the other bits, hence remains valid after pinning. In every input the active-majority mass of words with second-copy loss at least \(u\) is at most
\[
 B[4\rho^{D_0}(1+\zeta)]^N\lambda^{v(p)+u}.
\]
There are at most \(4^N\) raw, gate and reward choices. With homogeneous active selectors each failed raw clause contributes at least one private violation. The two copies' lower bounds therefore add before the common physical bridge comparison. No independence between their physical laws is assumed.

For \(p={\bf1}\), \(v(p)\le m\le L=w\). The passive probability on YES is at most \(0.51^N\). The active probability of returning second-copy loss at least \(gs/2\) is at most
\[
 [2\rho^{D_0}(1+\zeta)]^N\lambda^{gs/2}\le
 [2\cdot1.01(1+\zeta)2^{-3/2}]^N<0.72^N ,
\]
using \(s\ge N/32\). Verify the candidate by directly counting its second-copy raw failures. Every NO fails this test for every output of the sampler. Amplification gives bounded error from one-sided inverse-polynomial success. A uniform classical sampler yields \({\rm NP}={\rm RP}\) and a uniform quantum sampler yields \({\rm NP}\subseteq{\rm BQP}\). Under the external premise \({\rm P}={\rm BQP}\) the latter would imply \({\rm P}={\rm NP}\). The proofs of conditional samplers on the two balanced halves leave this larger subcube's sampler unresolved.

On NO every word in the second copy costs at least \(gs\). Divide the two upper bounds by the **computable** quantity \(B2^N\lambda^{v(p)}\). The passive ratio is at most \(0.51^N\) and the active ratio is at most \([2\cdot1.01(1+\zeta)/8]^N\). On YES the ratio is at least one. This proves the deterministic count consequence, with constant relative error sufficing on all large inputs. Fixed small sizes can be decided directly. The same comparisons use the known common normalization on both sides of the threshold.

## Preserving the named physical observable

For \(e(p)=w-v(p)\) the all-zero array has \(e\le-m/8\) and the all-one array has \(e\ge0\). Change the ports from zero to one in their printed order. One step changes at most one old test and one central minority count, each by at most one. Thus \(e\) can increase by at most three. The first nonnegative value lies in \(\{0,1,2\}\). Maintain the incident counts and tests to compute this anchor in linear time.

On YES the same passive bound applies since \(e\ge0\). On NO the all-zero passive completion of the free bits supplies mass at least \(B\lambda^w\). Therefore
\[
 \Pr(\text{active majority}\mid p,\mathrm{NO})
 \le [4\cdot1.01(1+\zeta)]^N\lambda^{gs-e}.
\]
For \(gs\ge8\), \(gs-e\ge3gs/4\), so the right-hand side is at most \([4\cdot1.01(1+\zeta)2^{-9/4}]^N\), exponentially small. The lower size cutoff depends only on the fixed gap. The compiler's per-site minority estimate still applies conditional on these pins: flipping the connected minority component touches no pinned raw variable. Its bound is \(\zeta/(1-\Delta^2\zeta)<1/32\). The named physical probe therefore retains the original additive separation \(1/(8\cdot1024)\) about the original threshold for all large instances. A polynomial deterministic estimator on these one-array pinned queries would give \({\rm P}={\rm NP}\). [Named probe and its transfer estimate](interior-selector-marginal.md)

The anchor pattern can itself fail old tests. Only the unpinned copy is used for witness search. The theorem isolates the extra computational demand of releasing a set of held central variables on a complete image. Exact conditioning after **all** raw variables have been supplied is already available on the packet ordering. [Fixed-word completion](completing-packet-ordered-raw-words-at-original-strengths.md) · [Independent finite anchor controls](../experiments/anchoring_one_copy_port_array.py)
