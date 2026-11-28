# Editing single-round draws on the positive joint path

On the balanced expander encoding, a sampler can draw from either individual likelihood round, choose between many candidates, and edit **one tenth of all path parities** in the selected draw. Its full physical reverse relative second moment for the joint positive target is still at least
\[
      \frac{(1-2^{-t/13})^2\,2^{30t}}{\mathbb E T}.
\]
Here \(t\) counts guarded clauses, the path has \(k=342t\) edges, and \(T\) counts fresh candidate draws. The bound holds on every guarded input of either promise at the cold positive mismatch weights in the joint theorem. Both unedited positive individual-round laws have full support and exact physical samplers. The proof uses how many *actual nonpadding edge parities are odd*. [Joint target, penalty range and individual samplers](two-positive-rounds-on-the-first-physical-path-parity.md)

An attempt may choose its source after seeing the input and the entire preceding history. It may use any **single collection of pairwise disjoint tables** selected from either or both original rounds. Each preferred entry has weight one. Each other entry may independently receive any weight in \([0,1]\), including hard exclusion. Uncovered parities are free. The draw, conditional on this choice and the history, must have the selected single-round parity law. It may use any admissible strengths and private order on the same unsigned 24-output path. For the returned candidate all microscopic completion is arbitrary, subject only to the edit budget on its emitted parity word. All costs below apply to an algorithm that outputs a word drawn from within that distance of at least one of its attempts. Integrating the physical weights is part of the source law for each attempt.

## A count seen under the joint target

Write \(e=\sum_i e_i\) for the total number of internal cloud edges. Let \(J(z)\) count odd path parities outside the four-edge padding blocks, and set
\[
          H=\left\lceil e+\tfrac{35}{2}t\right\rceil,\qquad
          \mathcal E=\{J(z)\ge H\}.
\]
Every coherent word has \(J=e+18t+24V(x)\), where \(V(x)\) is its guarded clause loss. Fix any majority assignment and any complete padding word under the joint law. Let \(D\) count minority half-spins, nonzero grouped variable-triple flags, violated local odd checks and cell matching mismatches. Its parity edit distance from the coherent word of this sector and padding is at most \(24D\). Consequently \(\mathcal E^c\) requires \(D>t/48\).

In the joint proof each possible minority-half edit has activity at most \(2^{-20}\) after the microscopic comparison. Each individual nonzero clause-flag alternative has the same upper bound. There are at most \(303t\) halves, \(7t\) grouped triple locations with three alternatives, \(4t\) local odd checks and \(21t\) local pairs. The unique coordinates and the coherent lower bound on the sector denominator therefore give
\[
   \mathbb E[2^{6D}\mid\text{majorities, padding}]
         \le \exp(349t\,2^{-14}).
\]
Applying Markov's inequality and \(\ln2>1/2\) gives \(\Pr(\mathcal E^c)\le2^{-t/13}\), since \(6/48-698/16384>1/13\). The same bound holds after averaging over all sectors and padding words. [Full-support coordinates and the weight comparison](two-positive-rounds-on-the-first-physical-path-parity.md#physical-costs-for-the-majority-and-for-the-first-half-spin)

## An input-dependent edit radius computable from the tables

Let \(j_A\) be the smallest \(J\) of a word satisfying every preferred **affine-round** body table. The tables are disjoint, so summing their individual minimum Hamming weights gives \(j_A\) exactly. Every partial disjoint selection from the two rounds has preferred minimum at most \(j_A\). Removing affine tables removes nonnegative minima, and any matching equality added on unused coordinates has minimum zero. No table crosses from body to padding. Define the edit radius
\[
                             d_*= e+17t-j_A.                              \tag{1}
\]
We first show \(d_*\ge25t\), then use the actual signs of the printed expansion to show \(d_*\ge k/10\).

All variable-side triples have minimum zero, and each of the four disjoint odd checks in a clause has minimum one. All remaining unused coordinates can be zero. At a cloud vertex \(v\) let \(a_v\) be the smaller Hamming weight of its offset vector and its complement. Since the table has arity two or three, \(a_v\le1\). Write \(a_i=\sum_{v\in i}a_v\). Then \(j_A=4t+\sum_i a_i\). At a cloud with \(d_i\) occurrences and square side \(q_i=\lceil\sqrt{d_i}\rceil\), the printed edge and vertex counts obey \(e_i-n_i=4q_i^2\). Hence \(e_i-a_i\ge4d_i\). Summing over \(3t\) occurrences proves \(j_A\le e-8t\).

For the sharper bound use \(m=32r,\ t=65r\). Each of the \(m\) private guard helpers has two occurrences, positive then negative. Its cloud has four bags, with cycle lengths \(9,9,8,8\) in that order. Of its 50 internal edges, the first 25 cycle edges have offset zero and the rest, including the 16 matching edges between stubs, have offset one. Both of the first two cycles are all zero. Their original stubs each contribute one to \(a_i\), and their two terminals contribute one and zero respectively. The third cycle has seven zero edges and one unit-offset edge, giving cost one at all eight stubs. The final cycle contributes zero. Thus \(a_i=9+8+8=25\), and \(e_i-a_i=25\) exceeds \(4d_i\) by 17.

The switch has \(d_y=m+3r=35r\) occurrences. In its cloud the \(p=e_y/2\) zero-offset edges form complete bag cycles followed by at most one initial segment of a cycle. They touch at most \(p+1\) vertices. They include every edge of the first \(\lceil d_y/2\rceil\) bags, since these use at most \(9\lceil d_y/2\rceil+1\le(13/2)d_y\le p\) edges. All those bags have terminals. An untouched vertex has minimum zero unless it carries a terminal with the opposite offset. At most \(d_y/2\) terminals remain outside the touched set. Therefore \(a_y\le p+1+d_y/2\) and \(e_y-a_y\ge6q_y^2-1\ge6d_y-1\). Combining this with the helper improvements gives
\[
   d_*=13t+\sum_i(e_i-a_i)\ge25t+17m+2d_y-1
       =2239r-1\ge2223r=k/10 .
\]
This last numerical improvement uses the published ordering of the signed cloud edges. The exact radius (1) uses only the printed table entries. [Ordering and incidence printer](../experiments/soft_matching_expander_first_edge.py)

## Single-round tail probabilities at every physical order

Fix a choice of disjoint incoming tables and a padding word of positive source mass. In a homogeneous chart with odd odds \(q\le2^{-89}\), the nonpadding block patterns are independent. A block \(I\) has at most three coordinates. For a minimum-weight preferred pattern of weight \(j_I\), its unnormalized contribution \(q^{j_I}\) lower bounds its block partition. For \(X_I=(|z_I|-j_I)_+\) and \(u=2^{64}\) this gives
\[
 \mathbb E[u^{X_I}]
    \le 1+\sum_{z:\,|z|>j_I}(uq)^{|z|-j_I}
    \le 1+8\,2^{-25}.
\]
The first inequality retains the full block partition for the constant one and bounds each additional term using the minimum preferred pattern. It holds also when some nonpreferred entries have zero likelihood. An unobserved site is a free unary block of minimum zero. There are at most \(342t\) blocks, so the chart moment of \(u^{\sum_I X_I}\) is at most \(2^{t/1000}\), using \(2\cdot342\cdot8/2^{25}<1/1000\).

If a candidate can reach \(\mathcal E\) in at most \(d_*\) parity changes, then its original \(J\ge H-d_*\ge j_A+t/2\). This requires \(\sum_I X_I\ge t/2\). Thus its reference probability is at most \(2^{-32t+t/1000}\) in either chart. The full unnormalized physical envelope costs \(F<2^{342t/200}\) in the numerator. It applies after multiplying each parity word by its single-round likelihood and restricting both masses to the same padding. Chart mixing and averaging over padding preserve the upper estimate. At every attempt the conditional probability of being close enough is consequently **below \(2^{-30t}\)**. [Physical envelope for unsigned parity words](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

The same proof covers any new disjoint collection of at-most-ternary body tables whose summed preferred minima are at most \(j_A\), with preferred weights one, other weights at most one, and padding factors separated from the body. Those minima can be computed directly from the proposed tables.

## Adaptive attempts and full microscopic cost

For a stopping time \(T\), sum the preceding conditional probability times \(\Pr(T\ge i)\) over attempts \(i\). Seeing a candidate within edit distance of \(\mathcal E\) has probability at most \(p=2^{-30t}\mathbb E T\). This remains true if the sampler retains every draw and chooses the returned candidate after inspecting the whole list. Writing \(P\) for the full joint target and \(Q\) for the algorithm's returned full law, \(Q(\mathcal E)\le p\). Cauchy–Schwarz on the microscopic event \(\mathcal E\) gives
\[
          C(P,Q)=\sum_x P(x)^2/Q(x)
              \ge (1-2^{-t/13})^2/p .
\]
The moment is infinite if required support is missing. Any coupling's full-atom agreement probability is at most \(2^{-t/13}+p\), by splitting on this same event. Two applications of Cauchy–Schwarz give Hellinger affinity \(\sum_x\sqrt{P(x)Q(x)}\le2^{-t/26}+\sqrt p\). An algorithm that returns \(\mathcal E\) with probability \(\gamma\) needs at least \(\gamma\,2^{30t}\) expected attempts in this class.

The direction of an approximate incoming guarantee matters. If its actual conditional candidate law \(S\) has \(\sum_z S(z)^2/P_{\rm in}(z)\le K\) against a chosen single-round law, the per-attempt bound becomes \(\sqrt K\,2^{-15t}\) by Cauchy–Schwarz. To check the opposite direction at the law level, take \(S=(1-\delta)P_{\rm in}+\delta P\) on the same physical path, for \(0<\delta<1\). Then \(C(P_{\rm in},S)\le1/(1-\delta)\) and \(C(P,S)\le1/\delta\) simultaneously. Implementing the joint component of this mixture is precisely an extra source assumption.

There is a precise limit to this count test. A hard affine-round draw always has \(J\ge j_A\). Flip just enough of its zero nonpadding parities to one to reach \(H\). This takes at most \(H-j_A=d_*+\lceil t/2\rceil\) edits on **every** such draw. A tablewise minimizing word attains the maximum exactly. The resulting law passes this one count test with certainty. Independently, encoding any supplied old assignment gives a literal coherent word above the threshold. These controls price the event used in the proof. Generating the joint positive microscopic law from a general update that can combine candidates or make larger changes remains open.

Run `python3 -B experiments/edited_draws_from_one_positive_round.py`. On the 32-clause connected YES and NO fixtures, the computed safe radii are 2,572 and 2,568 out of 22,230 edge parities. From their affine minima the event requires 2,605 and 2,601 changes. The checker also tests 64- and 96-clause instances, disjoint hybrid tables, 32 switch sizes under worst terminal polarities, 1,092 rational block moments, and 1,530 moment and coupling inequalities on independently summed microscopic parity masses. [Printer, source controls and literal mass checks](../experiments/edited_draws_from_one_positive_round.py)
