# Correcting Bell outcomes on the planar cubic SAT reduction

Take a positive exact-one source with \(m\) variables, \(m\) ternary clauses and three occurrences of every variable. Prepare independent normalized variable states \((|000\rangle+|111\rangle)/\sqrt2\) and clause states \((|100\rangle+|010\rangle+|001\rangle)/\sqrt3\). Measure each of the \(3m\) occurrence links in the Bell basis. Accept every bit-flip syndrome correctable by a common bit flip at each variable, allowing all phase outcomes. The exact probability is \(S/3^m\), where \(S\) counts the original solutions. On a connected prism with three solutions this is \(3^{1-m}\). Retaining a variable-bit record yields a verified original solution at this same success probability. The untagged complete measurement has a signed Fourier law, which admits an exact classical simulator at binary incidence nullity \(k\) in \(2^k\operatorname{poly}(m)\) time.

For occurrence-dependent diagonal changes of basis with condition numbers at most \(\kappa\), the largest correctable probability on this prism is \((u^m+2)/(u+2)^m\), where \(u=\kappa^4\). On fair clause draws the least worst-case edit budget for recovery is \(2m/3\) clause choices, or \(4m/3\) individual occurrence bits. These thresholds price the measured candidates. All three prism solutions can also be read directly from the periodic input. [Original planar reduction](planar-hardness-of-pinned-even-factors-on-cubic-permissions.md) · [One specified Bell outcome](optimal-bell-link-normalization-on-the-planar-sat-reduction.md)

## The complete Bell law

Let \(R x\) repeat each variable bit onto all its occurrences. Let \(\mathcal W\) be the set of occurrence words with one 1 at each clause. Write \(s,z\in\mathbb F_2^{3m}\) for the bit and phase outcomes. The Bell bra at one link is \(2^{-1/2}\sum_{b=0,1}(-1)^{zb}\langle b,b\oplus s|\). Put

\[
    F_s=\{x:Rx\oplus s\in\mathcal W\}, \qquad t=R^Tz.
\]

Taking the product of the bras in the computational basis gives

\[
 \Pr(s,z)=\frac{\big|\sum_{x\in F_s}(-1)^{t\cdot x}\big|^2}{2^{3m}6^m},
 \qquad \Pr(s)=\frac{|F_s|}{6^m}.
\]

For the second equality sum over the \(2^{2m}\) phase vectors over each \(t\) and apply character orthogonality. Equivalently, for the bit marginal alone draw \(X\) uniformly on \(m\) bits, choose one of three places independently at each clause to get \(Y\), and output \(s=RX\oplus Y\).

A termwise bit correction at a variable preserves the two equality words exactly when it flips all or none of its ports. No nonzero translation can permute the three singleton words at a clause, since translation by a nonzero vector has only two-element orbits. Thus the correctable syndromes on fixed named wires are exactly \(s=Ra\). Then \(F_s=a\oplus\mathcal S\) for the original solution set \(\mathcal S\), and summing over all \(2^m\) choices of \(a\) gives \(S/3^m\). In fact \(S\le3^{m/3}\) by the threefold entropy cover of the variable word by its clause triples. Hence this whole event has probability at most \(3^{-2m/3}\). [Entropy proof for this source](optimal-bell-link-normalization-on-the-planar-sat-reduction.md#balance-every-occurrence)

Conditional on such an \(s\) of positive mass, the \(m\) phase parities have distribution \(\big|\sum_{\beta\in\mathcal S}(-1)^{t\cdot\beta}\big|^2/(2^m S)\). Put \(D=\operatorname{span}\{\beta\oplus\gamma:\beta,\gamma\in\mathcal S\}\). Exactly the \(t\in D^\perp\) align every summand with the same sign. Their total conditional probability is \(S/2^{\dim D}\). On the three-solution prism this is \(3/4\). A generic \(s\) gives a switched exact-one instance. Even on an original NO input, any clause singleton word \(y\) makes \(0\) a switched witness for \(s=y\).

## Recovering a witness and simulating the phase outcome

One implementation measures just the bit equality on each link and then reads one variable bit on each equality star. Given \(s=Ra\) and that record \(X\), return \(X\oplus a\). Its repeated word equals \(Y\in\mathcal W\), so it passes all original clauses. Equivalently one can copy those variable bits to a register before doing the Bell measurements. This preserves the entire bit-syndrome marginal and can change the phase marginal. A complete untagged Bell measurement is rank one at every specified outcome. Its classical bit and phase labels alone do not contain a retained variable record. On the three-solution prism the tag dephases the conditional character distribution to uniform, changing the probability of \(D^\perp\) from \(3/4\) to \(1/4\).

A classical coupling can keep the true untagged phase law and a switched witness when the binary incidence nullity is small. Let \(H\) be the clause-variable incidence matrix over \(\mathbb F_2\) and \(k=\dim\ker H\). Draw the bit marginal with the explicit \(X,Y\) above. Every \(x\in F_s\) differs from \(X\) by \(d\in\ker H\) because both occurrence words have odd parity in every clause. On a systematic kernel basis form the \(2^k\)-entry indicator \(f(d)=\mathbf1[RX\oplus Rd\oplus s\in\mathcal W]\). Compute its Walsh transform and draw a character \(\ell\) proportionally to \(|\widehat f(\ell)|^2\). Draw \(t\) uniformly among ambient characters inducing \(\ell\) on the kernel and \(z\) uniformly among phases with \(R^Tz=t\). Linear elimination constructs both lifts. The common sign \((-1)^{t\cdot X}\) cancels on taking the square, so this is the exact conditional phase distribution given \(s\) for every compatible starting \(X\). This sampling uses no probability approximation. The direct original decision at small \(k\) can likewise test the affine solutions of \(Hx=\mathbf1\). On the six-periodic prism the binary recurrence on consecutive variables has period three and nullity two. [Sampler and systematic lifting code](../experiments/correctable_bell_outcomes_on_cubic_sat_links.py)

## Diagonal gauges and informed edits

Allow an independent invertible complex diagonal matrix on each variable-side port and its inverse transpose on the paired clause port. The variable distribution may also include the native amplitude \(256\) on its active branch, and the clause tensor may have the native prefactor 2. The bit marginal is still a difference of independent computational draws. Variable stars stay constant, and each clause chooses a singleton with probabilities \(q_{ji}\) proportional to the inverse squared modulus of the local diagonal ratio. Thus the correctable probability equals

\[
                    \sum_{\beta\in\mathcal S}\prod_{j=1}^m q_{j,i_j(\beta)} .
\]

The variable distribution cancels entirely. A condition-number bound \(\kappa\) allows every positive three-entry probability vector with maximum-to-minimum ratio at most \(u=\kappa^4\). Indeed the three unnormalized weights can be independently scaled into \([\kappa^{-2},\kappa^2]\).

For \(m\) a positive multiple of six the prism source has three periodic solutions partitioning the variables. Each clause has one position belonging to each solution. Label its positions accordingly. An exact word has all \(m\) labels equal. Hölder bounds its probability by \(\prod_j(\sum_i q_{ji}^m)^{1/m}\). Equality is achievable by using the same labeled distribution everywhere. At an extreme point of the allowed triangle slice the three weights are proportional to \(h\) copies of \(u\) and \(3-h\) copies of 1, for \(h=1,2\). For \(u>1\), an intermediate weight leaves fewer than two independent tight ratio constraints, and the uniform point is interior. Convexity permits maximizing the power sum at a vertex. Around \(1/3\) the two cases have deviations \((2,-1,-1)d_1\) and \((-2,1,1)d_2\) up to permutation, with \(d_1=(u-1)/(3(u+2))\ge d_2=(u-1)/(3(2u+1))\). In the power expansion all even moments favor the first vector and every odd moment of order at least three has opposite signs. The case \(h=1\) wins, giving the claimed \((u^m+2)/(u+2)^m\), including \(u=1\) by continuity. Inverse-polynomial success holds exactly when \(m/\kappa^4=O(\log m)\). Constant success holds exactly when \(m/\kappa^4=O(1)\).

Count a clause edit as changing its singleton to another singleton. With full knowledge of the three solutions and the observed trits, the minimum number is \(m-\max_i N_i\), where \(N_i\) counts the measured labels of class \(i\). Each corrected singleton changes exactly two occurrence bits, so the exact bit distance to the repeated word of a verified assignment is twice this number. Under the fair law the success probability for a hard clause budget \(h\) is

\[
 3^{-m}\sum_{a+b+c=m,\ \max(a,b,c)\ge m-h}\binom{m}{a,b,c}.
\]

When \(2h<m\) the three candidate balls are disjoint. When \(h\ge2m/3\) every sample succeeds, and a balanced label count attains the threshold. For bounded diagonal filters and arbitrary alignment the best probability of succeeding with \(h\) edits lies between \(L\) and \(\min(1,3L)\), where \(L=\Pr[\mathrm{Bin}(m,2/(u+2))\le h]\). A chosen target label has probability at most \(u/(u+2)\) in each independent draw. A coupling to Bernoulli trials gives the upper bound after summing over three targets. Aligning each clause to one predetermined solution gives the lower bound. This also prices any number of postmeasurement choices of the target within the specified hard edit budget.

## Reproduction and scope

The checker expands all 262,144 complete Bell amplitudes on a nine-link algebraic control with three repeated clauses. It compares the reduced-spectrum solver with 330,880 direct variable assignments, checks 19,950 independent gauge occupancy vectors and verifies 729 actual minimum repairs. On the plane six-variable source, both a fair coupled draw and a bounded diagonal draw yielded a verified old assignment. Their two 456-vertex lifts attained zero loss across 5,369,589,792 original numbered rows. The nine-link control has nonplanar incidence. The large physical words use the planar prism. [Independent Bell circuit, conditional laws and original rows](../experiments/check_correctable_bell_outcomes_on_cubic_sat_links.py)

The source language is NP-complete. A uniform bounded-error quantum decider for every input would give \(P=NP\) under the external premise \(P=BQP\). The success estimates here price a specified local measurement, a tagged witness readout, and hard edits to its measured candidates.
