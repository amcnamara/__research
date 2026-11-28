# Sampling dense triangle laps with every helper signing

The full native law on a typical stratified three-lap order can be sampled exactly in expected polynomial bit time for **every** assignment of the two endpoint signs in the free helper clauses. All \(51n\) original clauses, the cold weight \(t=2^{-256}\), the all-\((0,1)\) endpoint preferences in the other twelve rows of each packet, and the three printed joins are included. The same order works simultaneously for every signing, also conditional on a simple expanding host. Some pairs of signings on that very order have exponentially costly sample transfer even after a quarter of the named geometry records can be changed. The general native SAT sampling objective remains open. [Four-phase construction](four-phase-sampling-on-dense-frustrated-triangle-laps.md) · [Signed helper printer and orbit moves](signed-helper-incidences-on-dense-phase-orbits.md)

Setting all fresh helpers to one still attains the \(9n/2\) native minimum on the planted zero phase and its alternating private word. Every choice of these signs preserves the gap-NO promise on the construction.

## A stronger internal-wall estimate

Use the four even three-bit named records \(Z_v\) and the three open laps of the original construction. Let \(w\) count their internal switches. For every phase \(\alpha\) write \(d=|\{v:Z_v\ne\alpha\}|\). With probability tending to one the shuffles satisfy
\[
 d\le7w\quad(d\le n/2),\qquad
 n\le16w\quad(\text{all four frequencies at most }1/2).
\]
The second inequality and simplicity conditioning were proved in the original construction. For the first use the same union bound at \(u=d/n\) and \(w\le d/7\). Its entropy exponent per name is at most \(4H(u/21)-(2/3)H(u)\), apart from a polynomial prefactor. For \(u\le1/2\) this is at most \(-u/42\). Indeed \(4H(u/21)\le(4u/21)\log_2(21e/u)\), \(H(u)\ge u(\log_2(1/u)+1)\), and \(\log_2(21e)<47/8\). For \(d\ge C\log n\) this gives the required uniform estimate. For smaller \(d\) the six-binomial small-set bound in that proof applies with \(\delta=1/7\), and its sum tends to zero. Neither geometry property depends on the helper signs. [Type bound, small sets and simplicity](four-phase-sampling-on-dense-frustrated-triangle-laps.md#two-internal-wall-inequalities)

## The chart weights on the actual signs

Write \(c_i\in\{0,1\}^2\) for the pair of private values at which the final free helper clause in outgoing packet \(i\) requires its helper to be one. Put \(q=(1+t)/2\). Dividing all summed helper factors by two gives \(q\) at \(c_i\) and one elsewhere. Open the three laps by deleting the three incoming first-slot edges and the helper factors alone on the outgoing first-slot edges. The first private error flag of each lap is now free. Fix these three flags to zero in the canonical open word. In units of \(W_*=2^{6n+1}t^{9n/2}\) its mass is
\[
 W_o(b,h)=t^{w/2+k}q^{m(h)},
\]
where \(k\) counts paid flags at nonswitches and \(m(h)\) counts the retained signed helper corners hit. For the baseline of phase \(\alpha\) write \(m_\alpha=m(h^\alpha)\), \(E_\alpha=q^{m_\alpha}\), and \(E_*=\max_\alpha E_\alpha\). These prefactors belong to the supplied printed order and signing.

Consider one nonempty connected support of \(s\le n/2\) named labels against the \(\alpha\) baseline. Changing \(d\) even records changes exactly \(2d\) geometric bits. At most \(w+k\) private flags are set. Therefore at most \(2d+w+k\) private values differ from the alternating baseline. Each participates in at most two retained helper factors. The increase of the whole helper product is bounded by
\[
 q^{m(h)-m_\alpha}\le 2^{4d+2w+2k}.
\]
The support still satisfies \(s\le d+w+k\le8w+k\). The relative weight of each decoration is consequently at most
\[
 2^{-126w-254k+4d}\le2^{-98w-254k}\le2^{-12s}.
\]
The summed component activity is at most \(r^s\), \(r=31/4096\); the closed-neighborhood sum is at most \(7r<1/8\). It factors across separated supports since all surviving factors are unary or join adjacent triangle names. The exact weighted-host sampler and vacancy normalization thus apply to each original signed gas. For small components a second useful envelope is \(2^{-256+6s}\). Every nonempty decoration has at least one unit of geometric/private energy, and at most \(3s\) private values can change. The implementation uses both envelopes for a short deterministic vacancy interval. [Executable signed weights, support sampler and conditional lift](../experiments/four_phase_native_triangle_laps.py)

## The rare branch relative to the largest phase

Let \(R\) be the total canonical open weight outside the four strict majorities. A retained helper edge of an alternating baseline has the two possible ordered values \(01,10\), each on two phases. Each edge therefore hits its forbidden corner on at most half the four baselines. There are \(3(n-2)\) retained helpers. It follows that \(\min_\alpha m_\alpha\le3(n-2)/2\) and \(1/E_*\le2^{3n/2}\).

For a word with a unique geometric majority \(\alpha\), the preceding helper comparison applies even if the support is disconnected. Dividing by \(E_*\) only decreases the bound obtained by dividing by \(E_\alpha\). If the joint word belongs to the remainder then \(n/2\le8w+k\), so \(w\ge n/17\) or \(k\ge n/34\). Counting switch locations and flags gives at most \(8\binom{3n}{w}2^w\binom{3n}{k}\) words at \((w,k)\). After accounting for helpers, the two binomial activities in this sum are at most \(2^{-97}\) per wall and \(2^{-254}\) per paid error. On the indicated wall tail \(\binom{3n}{w}\le2^{8w}\); on the error tail \(\binom{3n}{k}\le2^{9k}\). Each word has at most one strict geometric majority.

For diffuse geometry \(w\ge n/16\). Bound each raw signed helper factor by one, divide by \(E_*\), and use \(2^{-127}\) per wall before the binomial charge. The resulting bound for all three terms is
\[
\frac R{E_*}\le 8\,2^{n/256}\left[
 \frac{2^{-89\lceil n/17\rceil}}{1-2^{-89}}+
 \frac{2^{-245\lceil n/34\rceil}}{1-2^{-245}}+
 2^{3n/2}\frac{2^{-119\lceil n/16\rceil}}{1-2^{-119}}\right]\le32^{-n}.
\]
The common \(2^{n/256}\) bounds the unrestricted companion binomial sum in each term. For \(n\ge28\) the right side before the last inequality is at most \(48\cdot2^{n/256-89n/17}<32^{-n}\). For \(n=4,8,12,16,20,24\) the displayed ceilings suffice directly.

Select exactly among four gas weights \(E_\alpha Z_\alpha\) and the known residual envelope \(E_*32^{-n}\). The fifth outcome occurs with probability at most \(32^{-n}\) and pays for a full streaming rank draw. Its integer rank range includes the numerator of \(E_*\), which can be nontrivial even on four triangles. Majority rejection and the three fair start flags work as in the original sampler. Rejoining reads the actual signed corners, including all three changed successors. Each missing factor is at most one. On a gas majority whose at most nine affected boundary names are at baseline, zero start flags give at most two wall penalties and six helper hits. The resulting correction is at least \(tq^6\). The probability a selected gas fails its majority test or touches a boundary name is at most \(11r/(1-36r)\). Including the choice of gas and the three start flags gives raw printed acceptance above \(t/1024\). Thus the expected time is polynomial uniformly over all endpoint signs at the fixed penalty. The acceptance and the deterministic gas estimates also give a randomized relative approximation to the absolute partition.

At the microscopic stage, choose the ordinary helper with probabilities proportional to \((t,1)\) when its actual endpoint pair equals \(c_i\); elsewhere it is fair. The core orientation, pads and private-state lift follow the previous native construction. All four sector masses and the remainder can also be scored with arbitrary geometry and private pins in \(4^n\operatorname{poly}(n)\) bit time by using the signed corner in the incoming transfer. This count and its associated exact conditional draw apply on every stratified order regardless of its wall inequalities. [Pinned threshold expansion](counting-majorities-on-the-three-frustrated-laps.md) · [Signed transfer implementation](../experiments/four_phase_threshold_counts.py)

## Transferring a draw between different helper signings

For any chosen even phase \(\alpha\), set each retained corner equal to the alternating private pair of the lapwise complement of \(\alpha\). The six deleted helper factors may use any signs. The preferred phase then has \(E_\alpha=1\). Every other even phase agrees with that complement on two lanes and has \(E_\beta=q^{2(n-2)}\). On the printed ring the preferred baseline with zero start flags has mass at least \(W_*tq^6\), regardless of the six boundary signs.

For any chart its unnormalized gas mass is at most \(\exp[nr/(1-36r)]\le2^{n/32}\), by summing all rooted component envelopes and dropping incompatibility. Thus the combined printed contribution of the wrong charts and remainder, in units of \(W_*\), is at most \(8[3q^{2(n-2)}2^{n/32}+32^{-n}]\). The eight accounts for the free starts. Since \(q^2<1/3\), the probability of missing the preferred strict sector is at most \(2^{-n}\) for all sufficiently large \(n\). Assigning probability \(1/4\) to each of the four true strict-sector conditionals incurs total variation distance at least \(3/4-2^{-n}\).

There is a geometry-only test that allows extensive edits. In the preferred gas the unnormalized mass of support size at least \(n/4\) is at most
\[
 2^{-n/4}\exp\!\left[n\,\frac{2r}{1-72r}\right]\le2^{-n/5}.
\]
Indeed tilting every component by \(2^{|C|}\) gives the first inequality using the canonical degree-six return walks. The ratio \(2r/(1-72r)=31/932<1/30\) and \(\log 2>2/3\) give the second. The printed law therefore has more than \(3n/4\) named geometries equal to \(\alpha\) except with probability at most \(2^{-n/6}\) for all sufficiently large \(n\), after dividing by the fixed baseline floor and including the other sectors.

Now use a different preferred phase \(\beta\) to generate \(T\) candidate geometry words on the very same order. Each candidate need only have the correct \(\beta\)-signing marginal. Permit arbitrary choice among them, changes to at most \(n/4\) named geometry records of the selected word, and arbitrary completion of every other native variable using the new signs. Except with probability at most \(T2^{-n/6}\), each candidate started with more than \(3n/4\) geometry records equal to \(\beta\). The edited word then has fewer than \(n/2\) equal to \(\alpha\). The \(\alpha\)-target assigns probability at least \(1-2^{-n/6}\) to having more than \(n/2\) such records. Cauchy–Schwarz on this event gives full importance moment at least
\[
 \frac{2^{n/6}(1-2^{-n/6})^2}{T}.
\]
The exact sign-aware sampler has moment one on both targets.

## Checks on printed clauses

Three signings on 204 clauses gave exact open prefactor exponents \((3,3,3,3)\), \((6,2,2,2)\), and \((3,0,2,3)\). Across the three cases 3,145,728 geometry/private pairs were evaluated in each boundary convention. All five masses agreed with the independent threshold transfers, including comparisons under pins on 196,608 pairs. Literal row sums supplied a second absolute partition check in the closed and printed models. There were 137,216 near-phase comparisons of the signed helper gain, 288 independent full microscopic atom identities, and nine complete signed draws through 1,224 printed clauses. The last order had open prefactor exponents \((0,44,44,44)\). Twelve further orders/signings checked all four prescribed favored phases and changed the six omitted corner labels. Exact arithmetic verifies the stated phase probability bound at \(n=512\) and the extensive-edit tail bound at \(n=10{,}000\) under the two wall hypotheses. [Signed fixture and full draws](../experiments/check_signed_four_phase_native_laps.py)
