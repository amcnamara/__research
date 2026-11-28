# An unpinned occurrence bit on a connected SAT extension

Two extra source clauses suffice to make one specified **unconditioned raw occurrence bit** nearly one on every YES and nearly zero on every NO. The bit is the first occurrence of a new source variable. The result holds for every legal physical layout and every originally permitted fixed compiler strength for the extended gap. With \(N\) selectors and body penalty \(\lambda\le2^{-96}\), the error probabilities satisfy
\[
 \Pr(Y=0\mid\mathrm{YES})\le 2^{18}\lambda+0.51^N,\qquad
 \Pr(Y=1\mid\mathrm{NO})\le 3\lambda+0.064^N .
\]
These probabilities are in the full physical law, with all other variables summed. [Positive IS compiler](interior-selector-marginal.md) · [Complete incidence reduction](two-conditional-updates-on-the-full-spin-reduction.md)

## The two attached clauses

Start with the nonempty bounded-occurrence gap source on \(m\ge1\) clauses and at least one variable. Handle degenerate inputs directly. After its usual deterministic relabeling, select an existing variable \(x\), introduce a fresh variable \(u\), and append \((u\lor x)\) and \((u\lor\neg x)\), in that order. Both pass at \(u=1\), while at \(u=0\) exactly one fails for either \(x\). Thus minimizing over \(u\) preserves the original loss at **every** old assignment. An old NO fraction \(\gamma\) gives an extended NO fraction at least \(\gamma m/(m+2)\ge\gamma/3\). The extension joins the component of \(x\), so a connected input stays connected. The deterministic relabeling precedes the attachment, fixing the positive orientation of \(u\).

Apply the incidence compiler to this extended formula. Each old occurrence gets a distinct port, its old clause is tested on the ports, and both implications enforce equality with its center. Short rows are padded at this stage by repeating a literal. Thus each copy gains five raw bits and ten incidence clauses, independent of the input length. The occurrence count of \(x\) in the old source rises by two. Doubling with reversed designated halves is allowed and adds the same attachment in each copy. Measure the first \(u\) port in the first copy. The usual square selector allocation still gives linear total physical size. The constant addition counts the old and incidence clauses. The full ring and selector expander serve the entire instance.

The incidence loss dominates the old loss at its center word: each failed old clause either fails on its ports or has a disagreeing port with its own failed implication. Copying the centers attains equality. Since the incidence formula has at most seven times as many clauses, one may publish \(g=\min(\gamma/3,1/32)/7\) for the extended reduction. Choose the original compiler parameters for this gap. Its selector comparison gives wrong-majority probability at most
\[
 \left[\frac{1.01(1+\zeta)(1+\lambda)^2}{2}\right]^N < 0.51^N
    \ \text{on YES},\qquad
 \left[\frac{1.01(1+\zeta)}{16}\right]^N<0.064^N
    \ \text{on NO},
\]
where \(\zeta\le 1/6400\). The first estimate uses one satisfying active word and its \(2^N\) rewards. The second uses the all-zero passive completion and \(4\lambda^{g/16}\le1/16\). [Physical sector estimates](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

## A local repair at every exterior word

Hold fixed all raw variables outside the five new bits of the measured copy, including the old center \(x\). Write \(z\) for the fresh center, \(Y,V\) for its two ports and \(P,Q\) for the new ports of \(x\). The two old tests on these bits are \(Y\lor P\) and \(V\lor\neg Q\). There are eight consistency implications on the pairs \(Y,z\), \(V,z\), \(P,x\), \(Q,x\). The repaired word
\[
                     (z,Y,V,P,Q)=(1,1,1,x,x)
\]
passes all ten tests without affecting any outside raw test. For every word with \(Y=0\) at least one of the ten fails. Otherwise the implications force \(z=V=0,\ P=Q=x\), so the two old tests require both \(x\) and \(\neg x\).

Consider the active-selector-majority sector. For one of the sixteen old local words with \(Y=0\), select one failed local test in printed order. Require the selector of that test and all five local raw-pin selectors to be active. At every fixed raw word these six requirements retain at least \((31/32)^6\) of the active mass. For each next selector, erase its connected minority component. This preserves the raw word, the phase and all previously required majority selectors. The compiler's same injective comparison bounds its conditional minority probability by \(\zeta/(1-8^2\zeta)<1/32\). Positivity permits summing over all remaining gate, reward and spin variables. [Minority estimate under earlier pins](one-deterministic-sibling-port-on-the-complete-image.md#how-the-sibling-distinguishes-the-phases)

Compare this retained old cell with the repaired cell at identical selectors. All five raw pins pass. At any selector value a satisfied raw test has isolated private-gate sum at least one, after removing its common scale. Every old gate sum is at most \(1+\lambda\le2\). The selected failing test has sum exactly \(2\lambda\) at its active selector. Indeed its correct gate fails the trailing clause, while its incorrect gate fails one gate row. These statements hold under short-row padding. The ratio of isolated local factors is therefore at most \(2^{10}\lambda\).

For arbitrary ring order detach the bridges incident to all private pairs of the five raw pins and the ten five-clause gates. There are at most \(55a\) pairs and \(110a\) incident bridges for body repetition \(a\). Once detached, all gate choices there sum independently and the remaining integrated factor is identical. Restoring the bridges inflates the ratio by at most \(\rho^{110a}\), where \(\rho=b_+/b_-\). The original condition \(\rho^{2D_1}\le2\), \(D_1=a(5+16J)+1\ge21a\), gives \(\rho^{110a}\le8\). This includes interleaved private pairs and the shifted bridge. Restore the old-cell selector probability, and sum over at most sixteen preimages of the repair. At each exterior raw word the active odds of \(Y=0\) versus \(Y=1\) are at most
\[
                 16\cdot 8\cdot 2^{10}(32/31)^6\,\lambda<2^{18}\lambda .
\]
The comparison cell is part of the \(Y=1\) mass at that same exterior, so one can sum the inequality before normalization.

In the passive-majority sector hold every raw bit except \(Y\) fixed. Compare \(Y=1\) to \(Y=0\), requiring the pin selector at \(Y\) and its three gate selectors to be passive. The old-cell probability of these requirements is at least \((31/32)^4\). Its pin costs \(\lambda\) and each of the three inactive gates has isolated sum between one and \(1+\lambda\) at both words. At most \(32a\) bridges are detached and \(\rho^{32a}\le2\). The passive odds of \(Y=1\) versus \(Y=0\) are at most \(2(1+\lambda)^3(32/31)^4\lambda<3\lambda\), uniformly over the held bits. Releasing them, then charging the wrong-majority probability, gives the two asserted unconditioned bounds. [One-port physical comparison](a-short-window-of-native-port-queries.md#one-port-likelihood-at-original-strengths-on-every-layout)

## Decision from the designated raw bit

For the standard \(N\ge16\), a single estimate of \(\Pr(Y=1)\) with additive error \(1/4\) decides the promises at threshold \(1/2\). A uniform efficient quantum sampler of this bit to total variation \(1/4\) on both promises would put SAT in BQP. Under the external premise P = BQP this would imply P = NP. Constructing that sampler remains open. This reduction changes the old source by the two stated clauses. The existing unmodified-image result uses a conditional occurrence port. [Conditional-port theorem](one-deterministic-sibling-port-on-the-complete-image.md)

The finite checker verifies all 64 local and exterior-bit choices, 384 independent gate-ratio maxima across six short-row padding orders, 3,072 explicit mixed selector patterns and 32 exact physical comparisons with interleaved gate rows. The physical controls use two spacer lengths and a shifted bridge. Run `python3 -B experiments/unpinned_attached_occurrence_bit.py`. [Checker](../experiments/unpinned_attached_occurrence_bit.py)
