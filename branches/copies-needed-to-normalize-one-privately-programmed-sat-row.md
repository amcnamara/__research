# Copies needed to normalize one privately programmed SAT row

One unknown qubit can make a specified cold row expensive to read even when its measurement and the entire ordinary Gibbs table are public. On every degree-128 retained sixty-site matrix having a word with at most \(m/32\) misses, a program selecting two fibers of \(k\) independent included parities can require \(\exp(\Omega(k))\) copies. This holds for \(k\le 3m/1024\). At \(k=\lceil\log^2 m\rceil\) the visible hot entropy deficit is \(o(m)\). The integrated decision with a private random translation remains certified by the dimension bound. [Private-message thermometry and exact collision sampling](normalized-sat-thermometry-after-a-private-quantum-message.md)

### Exact copy cost for two outcomes

For a prescribed first basis row one can force the sign orientation needed by the native word constructor. Its actual \(2^{-32}\) and reversed-sign \(2^{-16}\) reads give a gap above 0.9279 at the latter call after the allowed 0.036 errors. On a connected native path even the first low call costs superpolynomially many copies for two fixed hot priors over uniform frames. [The first calibrated basis row](the-first-calibrated-basis-row-of-a-private-sat-program.md)

Fix a frame. Let \(a_0,a_1>0\) be the probabilities of two distinct register values under the ordinary uniform-prior Gibbs law. Write \(t=a_1/a_0\ge1\). A fixed measurement of an unknown program produces one of the two values. The receiver lifts it uniformly to its named affine fiber. If the probability of the second outcome before heating is \(x\), its probability after heating is
\[
                   f_t(x)=\frac{tx}{1+(t-1)x}.
\]
Every included register row on which the two values differ reveals this binary choice after a known bit flip.

Supply independent copies of the program at a fixed setting. Grant the reader the exact masses, unlimited processing of its copies, ancillas and arbitrary independent reference Gibbs samples. The minimax expected number of copies to draw the normalized choice exactly is \(t\). To attain it, measure a fresh program, keep the second value immediately and keep the first with probability \(1/t\). Repeat on rejection. Each attempt succeeds with probability \(x+(1-x)/t\), and its accepted bit has the required law. Known relative masses suffice. A further ordinary draw conditioned on the selected sector gives the full named thermal word if that conditional sampler is available.

For the lower bound consider the diagonal qubit \(\rho_x=(1-x)|0\rangle\langle0|+x|1\rangle\langle1|\) and the standard basis measurement. In a classical preparation of \(\rho_x\), independently mark each sent copy with probability \(x\) and prepare its corresponding basis vector. Couple the algorithm to its experiment on \(\rho_0\) until the first marked copy. Every operation and outcome up to that time has identical conditional law, including adaptive joint quantum measurements on previous copies. If the baseline algorithm stops after \(S\) copies, the probability of any difference in its final bit is at most
\[
          1-\mathbb E_0(1-x)^S \ \le\ x\,\mathbb E_0 S .
\]
The baseline stopping rule is independent of the hypothetical preparation marks. Exact drawing forces \(\mathbb E_0 S\ge f_t(x)/x\), which tends to \(t\) as \(x\downarrow0\). For absolute error \(\epsilon<1/4\) in the output probability at both \(0\) and \(1/(1+t)\), the same coupling gives
\[
                   \mathbb E_0 S\ge (1/2-2\epsilon)(1+t).        \tag{1}
\]
A bounded probability estimate with expected absolute error \(\epsilon\) also gives such a bit by one independent coin. Moreover, a deterministic cap \(s\) on the copies makes the probability of any output event a polynomial of degree at most \(s\) in \(x\), by averaging over the \(s\) basis preparations, including unused copies. For \(t>1\) it cannot equal \(f_t\) on the full interval. Equal masses give the one-measurement control.

### An exponential mass ratio on the received matrix

At \(w=1/256\), let \(s_*\) be the minimum retained loss and \(r=\operatorname{rank}A\). One minimizing row image occurs with uniform probability \(2^{-r}\). Positivity of the relative entropy of the ordinary Gibbs word \(\pi\) with respect to the hot cube gives
\[
              \mathbb E_\pi L\le-\frac{\log Z}{\log256}
                  \le s_*+r/8\le 5m/32.
\]
Here \(Z\) uses the normalized uniform hot measure and the last step assumes \(s_*\le m/32\). Thus at least \(3m/8\) included rows have failure probability at most \(1/4\). Their binary rank is at least their count divided by 128. Indeed, a basis of \(b\) of these rows covers at most \(60b\) positions, contains the support of every such row in its union, and each position occurs at most 128 times. This argument also permits repeated rows.

Choose any \(k\) independent rows from that set and use them as the register \(T\). Write \(P\) for the ordinary Gibbs law of \(TX\), and \(h\) for binary entropy in nats. Subadditivity gives \(H(P)\le k h(1/4)\) for every such choice, including signed rows after translating the output labels. A maximum-mass value \(v_1\) has \(P(v_1)\ge\exp[-k h(1/4)]\). At least \(2^{k-1}\) values are at Hamming distance at least \(k/2\) from it, so some such \(v_0\) has \(P(v_0)\le2^{1-k}\). Every value has positive probability. Therefore the ratio and the number of separating named addresses obey
\[
        t=\frac{P(v_1)}{P(v_0)}
           \ge \tfrac12(27/16)^{k/4},\qquad
        d_H(v_0,v_1)\ge k/2.                                    \tag{2}
\]
This chooses the fixed measurement's two register labels using the given matrix. The labels may be supplied to the reader. Their efficient discovery is unnecessary for the lower bound. Sending the diagonal qubit and privately lifting the measured label gives hot entropy deficit at most \(k\log2\), even before projecting onto the visible rows. Equations (1) and (2) apply to each separating address at the specified frame. In the other direction the occurrence-based collision algorithm uses at most \((1+256^{128})^k\) copies and ordinary Gibbs words in expectation on every instance. For the class with at most \(k\) register bits, the worst-case polynomial copy guarantee thus extends precisely to \(k=O(\log m)\) along growing near-fit instances, given the ordinary reference sampler.

A uniform random frame \(g\) can also be included in the lower bound by transmitting \(Tg\) as \(k\) classical bits alongside the single qubit. Use the fixed receiver operation which adds those bits to the two output labels. Under the translated Gibbs law the two masses are exactly the original \(a_0,a_1\) in every frame. The transmitted bits are fixed by the frame and give no information about \(x\), so the same copy lower bound applies even if \(g\) is given to the reader. At \(k=o(m)\) this sender meets the common-block dimension and entropy criterion. The single-qubit construction without these classical bits proves its bound at the specified frame. These conclusions concern acquiring a designated cold mark. The SAT decision uses a random included address and an average over temperatures.

### Reversible preparation and its inverse

The two-sector read has worst-case query order \(\Theta(\sqrt t)\) with a coherent preparation and its inverse. Count calls to an unknown unitary preparing a purification of the hot program, with coherent access to the fixed measurement and its garbage. Treat the known rational-mass filter as a supplied gate for this query statement. Coherently implement one attempt of the exact two-sector filter. Its success probability is \(p=x+(1-x)/t\ge1/t\). In the success subspace the conditional measured bit already has law \(f_t(x)\). Reflecting about the initial preparation and the success subspace changes only the two amplitudes of their success and failure directions, so this conditional law persists at every successful read.

With probability one half test the initial attempt. Otherwise choose \(j\) uniformly from \(0,\ldots,M-1\), where \(M=\lceil2\sqrt t\rceil\), and use \(j\) amplification steps. For \(p\ge1/4\) the initial-attempt branch contributes at least \(1/8\). For \(p<1/4\), write \(\sin^2\theta=p\). Summing \(\sin^2((2j+1)\theta)\) over that uniform choice gives \(1/2-\sin(4M\theta)/(4M\sin2\theta)\). Since \(\sin2\theta\ge\sqrt{3/t}\), the total success probability is at least \(1/8\) in this regime as well. Restart on failure. The expected query cost is \(O(\sqrt t)\) with an exact conditional result after acceptance. The same construction costs \(O(1/\sqrt{p_*})\) for the affine collision read when its **whole** independent program and reference-word attempt and inverse are coherently available. The rotation and randomized iteration bound are established amplification results. [Boyer, Brassard, Høyer and Tapp, 1996 preprint, published 1998](https://arxiv.org/abs/quant-ph/9605034) · [Ozols, Roetteler and Roland, v4, 2011, published 2012](https://arxiv.org/abs/1103.2774)

For a lower bound let \(U_x\) rotate \(|00\rangle\) to \(\sqrt{1-x}|00\rangle+\sqrt{x}|11\rangle\), act as the corresponding real plane rotation there and fix the orthogonal complement. The measured qubit has the required diagonal state even if the reader retains the purification. The norm \(\|U_x-I\|=2\sin(\theta_x/2)\le\sqrt{2x}\), where \(\sin^2\theta_x=x\) and \(0\le\theta_x\le\pi/2\). The same norm bound holds for controlled and inverse calls. Replacing oracles one at a time bounds the difference of any output probability by \(q\sqrt{2x}\) for \(q\) calls, using purification and trace distance. At \(x=1/(1+t)\) the required difference from \(x=0\) is at least \(1/2-2\epsilon\). This forces \(q=\Omega(\sqrt t)\) at any fixed \(\epsilon<1/4\). A uniform expected-query bound implies the same order by truncation, with a constant overhead chosen from the remaining probability gap. This proves the acquisition cost only for the supplied preparation oracle. The ordinary cold reference on a general genuine SAT input remains a separate computational requirement.

### Finite controls

The two physical path inputs have 228,000 and 300,000 independently relabeled printed clauses. The test recovers 180 named sites and retains exactly \(\lceil26\cdot180/25\rceil=188\) sixty-site rows of one sign along five edges. Maximum retained site degree is 76. Every five-bit edge pattern has two bundle-spin preimages. At \(w=1/256\) the two extreme sectors have ratio \(256^{188}=2^{1504}\). Every one of the 32 register translations gave exactly one half posterior probability from the rare hot choice \(x=1/(1+2^{1504})\). The check uses exact counts on 12,288 translated bundle words across three weights. It also compares 3,150 orthogonal copy strings, 35 polynomial differences and 4,620 rational reflection steps, with an independently normalized success bit at each nonzero amplitude. [Exact copy and query controls](../experiments/check_copy_costs_of_private_thermal_sat_programs.py) · [Executable sector filter](../experiments/normalized_sat_rows_from_private_quantum_messages.py)
