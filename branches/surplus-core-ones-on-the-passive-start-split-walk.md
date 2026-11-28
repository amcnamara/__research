# Surplus core ones on the passive-start split walk

Let \(R\) count sites with at least one live occurrence of either planted core, and let \(S\) count all live core occurrences across the two shores. The original equal-rate failed-clause walk from the genuine passive initializer obeys
\[
                   4S_j-5R_j\ge-o(k)
\]
simultaneously through every polynomial number of registered steps, with high probability. At fixed linear slack the exception is exponentially small. This prices entrance to the two dense inlet families whose native passage probabilities have opposite behavior. In fact the passive trajectory stays at least \(s/4-o(k)\) occurrence edits from **every** word with one live core bit at each of \(s=\Theta(k)\) active sites, with arbitrary choices of shores, slots, guards, dummies and pads. [Inlet-position passage theorem](inlet-position-and-passage-in-the-native-split-walk.md) · [Physical passive initializer](active-core-sets-in-the-resplit-paired-expander.md#the-actual-passive-start)

## A restoring drift on the actual marked rows

Use rate \(1/3\) for each native literal choice. For a site \(v\), put \(m_v\) equal to its live core count. Write \(N_1=\#\{v:m_v=1\}\), and \(W=4S-5R\). Let \(I_1,I_2\) count occupied **positive core inlets** on sites with one and with at least two live core bits respectively. Then at every microscopic word
\[
   3\mathcal L W+4W\ \ge\
       10\sum_v(m_v-2)_+ + I_1+6I_2.                              \tag{1}
\]

At a failed core implication the two operative choices increase and decrease \(S\) once each. A cycle move can reduce \(R\) exactly at the delete mark on a singleton site's unique descent, and it cannot activate an empty site. The cycle contribution to \(3\mathcal L W\) is therefore exactly \(5N_1\). All padding holds have zero contribution.

Charge each failed arc row to its live tail clone. Its three choices sum to
\[
    4+5{\bf1}_{\{\text{singleton tail site}\}}
       -10{\bf1}_{\{\text{empty receiver site}\}}
\]
in units of \(W\). Each of the two head choices increases \(S\), and it adds a site to \(R\) precisely at an empty receiver. The tail choice reduces \(S\) and removes a site precisely at a singleton tail. Charge each failed core pin to its live core clone. Its three-choice sum is \(-4+5{\bf1}_{\{\text{singleton site}\}}\). Guard-only rows do not change \(W\).

Every clone occurs in exactly one work row. Thus each singleton live clone costs at worst \(-1\) and each live clone at a multiply occupied site at worst \(-6\). Occupied positive inlets have no tail or pin charge, recovering \(I_1+6I_2\) from those worst values. Including the neutral contribution gives \(3\mathcal L W\ge 10N_1-6S+I_1+6I_2\). Now \(S-2R+N_1=\sum_v(m_v-2)_+\), proving (1) with arbitrary simultaneous work and consistency failures.

## Every polynomial registered budget

For \(0<\epsilon\le1\) and any registered budget \(T\), the actual passive law gives
\[
 \Pr\{\min_{0\le j\le T} W_j\le-\epsilon k\}
 \ \le\ 2^{1-9k}+(T+1)\exp\!\left(\epsilon/512-\epsilon^2 k/4096\right) .     \tag{2}
\]
At physical zero \(S=10k,\ R=2k,\ W=30k\). With probability at least \(1-2^{1-9k}\) the passive initial word differs at no more than \(k/100\) coordinates for all sufficiently large \(k\). A core flip changes \(W\) by at most four. Other edits do not change it. Thus the chain starts above the band in (2) except on the stated initialization exception. [Passive Hamming bound](receiver-protection-in-the-unit-rate-split-walk.md#the-earliest-possible-pass-and-its-probability)

In the band \(-\epsilon k\le W\le-\epsilon k/2\), equation (1) gives \(\mathcal L W\ge2\epsilon k/3\). Put \(\theta=\epsilon/2048\). Every jump has magnitude at most four and all mark rates sum to at most \(64k\). Taylor's inequality thus gives
\[
 e^{\theta W}\mathcal L e^{-\theta W}\le
 -\theta(2\epsilon k/3)+512k\theta^2 e^{4\theta}\le0.
\]
Dividing by the registration rate \(f\) preserves this supermartingale inequality for the actual embedded chain, including failed-row pad holds. At an entrance from above the initial band value is at least \(-\epsilon k/2-4\). Stopping at the first exit prices the chance of reaching the lower edge during that excursion by \(\exp[-\theta(\epsilon k/2-4)]\). Truncation at the step budget suffices. There are at most \(T+1\) entrances. This proves (2), including adaptive choices of the visited time. For \(T=k^{O(1)}\), taking \(\epsilon=C\sqrt{\log k/k}\) gives an \(O(\sqrt{k\log k})\) error with any prescribed polynomial confidence by choosing the constant.

A one-carrier word with \(s\) active sites has \(W=-s\). Equation (2) and the four-Lipschitz bound give the edit distance in the introduction. The distance from such a word to the static halfspace \(W\ge0\) is exactly \(\lceil s/4\rceil\). Adding this many second core bits to occupied sites attains it. In particular a polynomial number of passive runs and subsequent selection cannot enter either of the \(s/500\) inlet neighborhoods within a polynomial budget except with probability \(e^{-\Omega_\beta(k)}\), for \(s=\lfloor2\beta k\rfloor\). This settles passive access to those particular sufficient and obstructed regions. Other passing words have many surplus bits. For example, fill just the first six-bit core at \(h=\lfloor\beta k/3\rfloor\) sites on \(Q\), with all other cores and auxiliaries zero. The actual loss is \(2h<\beta k\) and \(W=19h\).

## Sharpness of the pointwise drift boundary

For \(0\le r\le1\) consider \(F_r=(S-R)-rR\). Occupy one outlet clone on each of \(u-v\) sites in \(Q\), and two different outlet clones on each of another \(v\) sites, with every receiver and all other bits empty. Then \(R=u,\ S-R=v\). Summing the actual marks gives
\[
                       3\mathcal L F_r = u-(3+4r)v .
\]
The singly occupied sites contribute \(1+r\) from neutral moves and \(-r\) from their outgoing row. Each doubly occupied site contributes \(-1-2r\) at both failed outgoing rows. For \(r=1/4,\ u=4v\), the displayed drift and \(W\) both vanish, giving equality in (1). For fixed \(r>1/4\) choose \(v/u\) approaching \(r\). The normalized drift on this boundary tends to \(1-3r-4r^2<0\). Thus increasing the quarter-surplus coefficient cannot preserve a uniform one-step restoring-drift proof for this affine statistic. The distribution of site multiplicities and their positions at late times under the original passive law could give stronger bounds.

The finite checker reconstructs each arc, core pin and cycle mark from the positive-density printed split graphs. It evaluates the full conditional drift with independently scored clone flips, includes arbitrary guard words and actual pad holds, and exercises the attaining sparse-outlet patterns and passing full fibers. [Literal drift and access checks](../experiments/check_passive_split_core_surplus.py)
