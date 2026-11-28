# Adaptive addresses in guarded syndrome generation

On the connected guarded expander evidence, an emitter may decide both its next syndrome position and its value online. It may pause, abandon a draw and postselect using the entire transcript. At every original fixed strength and legal private order, a polynomial reverse second moment and polynomial expected work per accepted draw require a linear combined number of memory bits or qubits and binary feedback answers. This holds on both SAT promises, including after either switch pin. The result concerns production of the syndrome word and every further microscopic completion. [Construction and physical finite-energy comparison](common-bits-across-every-guarded-syndrome-order.md)

## A cut identified independently on each side

There are \(n\) backbone vertices and \(k\le1820n\) labeled syndrome positions. Designate one singleton position for each backbone vertex. Write \(P\) for the physical word law conditioned on the printed evidence, or for either homogeneous product reference conditioned on that evidence. For **each fixed** address set \(A\) containing half the designated singletons, the expander matching gives \(h=\lceil n/80\rceil\) distinct backbone bits recoverable both from \(A\) and from its complement. Choose the matching and its first \(h\) ordered witnesses deterministically from \(A\). Each decoding uses only signed singletons and two-term parities and is defined on every word. On target words both answers agree. For any answer \(x\), its target probability is bounded by
\[
             b=(1-\epsilon)^h .
\]
Indeed, conditional on the other decoded variables, either value of a single backbone bit has probability at least \(\epsilon\). Flipping it toggles at most \(4D\) syndrome positions with \(D\le256\). For the physical law one can take \(\epsilon=[1+(342/341)^{68aD}]^{-1}\), where \(a\) is the fixed compiler repetition. For a homogeneous parity reference of odds \(r<1\) one can take \(\epsilon=(1+r^{-4D})^{-1}\). Sequential conditioning of the \(h\) bits proves the atom bound. The same flips preserve the switch. [Cut witnesses and translations of individual physical outputs](common-bits-across-every-guarded-syndrome-order.md#a-finite-energy-bound-inside-the-affine-evidence)

One attempt has at most \(S\) persistent classical states or an \(S\)-dimensional quantum register, including any retained classical controls. The operations may use the instance, a public step counter, fresh independent randomness and arbitrary preprocessing independent of the sampled draw. In one step the emitter writes at most one labeled bit. Initially its emitted transcript is write-only. The verifier can use the full transcript at the end, accepting with any probability subject to each accepted trace having emitted every address exactly once. Let \(\alpha>0\) be the probability of acceptance and \(Q\) the accepted word law. Rejected traces may have repeated or missing addresses. Write \(C(P,Q)=\sum_z P(z)^2/Q(z)\), with infinite cost for a missing target atom.

Stop the prefix the first time half the designated addresses have appeared. Keep only collision-free prefixes up to this stopping step. For step \(t\), let \(\rho_{t,A,x}\) be the unnormalized state of such prefixes whose occupied set is \(A\) and whose left decode is \(x\). Their traces sum to \(p_t\), with \(\sum_t p_t\le1\). A collision-free suffix independently identifies its candidate prefix set by complementing its own occupied set. If this set contains half the singleton addresses, report its name \(A'\) and its right decode \(y\). The effects for its disjoint reports at the fixed step obey
\[
                   \sum_{A',y}M_{t,A',y}\preceq I_S .
\]
Unfinished or rejected paths can be included in the lost probability. To define these suffix effects run the emitter forward without the external postselection, which may depend on the prefix. On an accepted target-supported word the two reports agree. The **unnormalized** mass with reports \((A,x),(A,x)\), after any postselection, is at most \(\operatorname{Tr}(\rho_{t,A,x}M_{t,A,x})\).

For each \((t,A)\), restrict the unnormalized accepted word law to these stopping records and to target support. Its affinity with \(P\) is at most \(\sum_x\sqrt{b\operatorname{Tr}(\rho_{t,A,x}M_{t,A,x})}\) by Cauchy–Schwarz on words of each decoded value. The bound uses the unconditioned target probability of the fixed cylinder \(x\) for this \(A\). The posterior under a data-dependent choice of \(A\) may be arbitrarily concentrated. Subadditivity of the square root sums the affinities before normalizing. At a fixed step the entire sum over mask names and values is bounded by
\[
 \sqrt b\sum_{A,x}\sqrt{\operatorname{Tr}\rho_{t,A,x}\,\operatorname{Tr}M_{t,A,x}}
 \ \le\ \sqrt{bS p_t}.
\]
With at most \(T\) steps, the normalized affinity \(H(P,Q)=\sum_z\sqrt{P(z)Q(z)}\) is at most \(\sqrt{bST/\alpha}\). Jensen applied to \((Q/P)^{-1}\) as a function of \(\sqrt{Q/P}\) gives \(C\ge H^{-2}\). Projection of a full microscopic proposal to the syndrome can only decrease its moment. Thus
\[
                      C_{\rm full}\ \ge\ \frac{\alpha}{bST}.            \tag{1}
\]
If an attempt first selects chart \(j\) with probability \(w_j\), replace \(ST\) by \((\sum_j\sqrt{w_j S_jT_j})^2\), with \(\alpha\) the success probability of the whole attempt. For time-homogeneous operations with no public clock or externally timed cutoff, the same suffix effects apply after every stop. Summing the prefix states for each report before applying the trace bound removes \(T\) entirely. The verifier may still check a time limit externally.

## Reading the output and paying for retries

Allow up to \(q\) classical yes/no answers about earlier emissions, including occupied-address queries. Guess each answer with a fresh fair bit and enforce correctness in the external validator. When only \(s\le q\) answers were requested, keep a correct accepted transcript with an extra probability \(2^{-(q-s)}\). Thus every original accepted mass is scaled by precisely \(2^{-q}\). This operation can be performed by weighting the verifier alone. The guesser simply imitates the original state transitions. On impossible answer histories its transitions may be extended arbitrarily. One can enforce the query cap externally on the retained traces. No counter of earlier guesses is needed by the emitter. Applying (1) prices \(q\) answers by replacing \(S\) with \(2^q S\).

Let \(L\) be the step count of one honest attempt and \(W=\mathbb E L/\alpha\) the mean work per accepted output with independent retries. Suppose \(C_{\rm full}\le B\), and set \(T=\lceil4BW\rceil\). After normalization the mass of accepted draws longer than \(T\) is at most \(W/T\). Their affinity is at most \(1/(2\sqrt B)\), while the full affinity is at least \(1/\sqrt B\). In the early part of the guessing process keep only prefixes with correct prior guesses. This is a prefix-measurable restriction. Their total masses \(\widehat p_t\) are bounded by the original stopping probabilities because a correct prefix with \(s\) answers has been scaled by \(2^{-s}\). Consequently \(\sum_t t\widehat p_t\le\mathbb E L\), even when wrong guesses could induce a much longer run. The early suffix effects may simply stop at the public horizon. The trace bound and weighted Cauchy–Schwarz give
\[
 \frac{1}{2\sqrt B}
 \le\sqrt{\frac{2^q bS}{\alpha}}\sum_{t=1}^T\sqrt{\widehat p_t}
 \le\sqrt{2^q bS W(1+\ln T)} .
\]
In particular
\[
                 2^q S W(1+\ln\lceil4BW\rceil)
                      \ \ge\ \frac1{4bB}.                              \tag{2}
\]
At polynomial moment and expected work, (2) gives \(q+\log_2 S=\Omega(k)\). The exponential scale comes from the physical evidence even if the choice of the next address is fully adaptive. Computing just the switch probability remains a separate task.

The finite control instruments a genuine qubit with time-dependent noncommuting measurements. Its three addressed outputs encode \((u,v,u\oplus v)\), with hidden idle outcomes, collisions and a verifier using both halves. Direct path enumeration reproduced all 61 nonzero diagonal reports across four experiments and 896 legal paths. The validator rejected 220 of the legal paths outright. A second exact enumeration reproduced the uniform \(2^{-q}\) thinning on 12 variable-query records. [Executable trace and POVM checks](../experiments/adaptive_guarded_cut.py)

    python3 -B experiments/adaptive_guarded_cut.py
