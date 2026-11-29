# Entangled row processors writing the numbered physical gap

To write opposite sides of a constant Hamming gap for input parity, a quantum preparation making \(g\) raw-bit queries and separate row processors making at most \(k\) queries apiece need \(g+k=\Omega(n)\). They may share arbitrary entanglement and use every input address in superposition. The lower bound concerns the *joint* measured list. It applies even when each individual row has exactly the same distribution on both promises, as it does on two explicit mixtures of genuine microscopic prints.

Allow the processors to exchange arbitrary quantum systems over a fixed network of incoming fan-in \(b\ge2\). With \(r\) communication rounds and at most \(k\) additional queries per processor per stage, the bound becomes
\[
          b^r\sqrt{(g+k)/n}=\Omega_b(1).
\]
For \(g=0\) and fixed positive \(k\), the logarithmic number of rounds is sharp for the entire all-NP physical compiler. It also remains necessary after a bounded adaptive batch of fixed-degree residues at any fixed modulus when the input weight test has coprime modulus. [Classical transcript and complete physical encoder](global-modular-queries-for-writing-an-entire-physical-gap.md)

## The word, circuit and communication model

At length \(n\) the output consists of \(M\) aligned classical rows. Outputs in the two valid classes are at normalized row Hamming distance at least \(\gamma>0\). The perfect versus \(3/32\)-far old clauses have this property, as do the two registered legal numbered Gibbs classes at a common row count and threshold, with \(\gamma=3\cdot2^{-27}\). Both original microscopic printers are included. The encoder succeeds with probability \(1-\epsilon\) or greater on every input for fixed \(\epsilon<1/2\). Write \(\Delta=(1-2\epsilon)\gamma\). [Mean-to-minimum and physical margins](the-unconditioned-energy-of-an-unordered-robust-reprint.md)

Grant an input-independent shared tape and any input-independent joint entangled state. A common quantum processor may make \(g\) queries and distribute its output arbitrarily. With no communication after this preparation, each row processor uses its received quantum registers and at most \(k\) raw input queries, then measures its row. For the communicating version, allow local stages \(0,\ldots,r\) and \(r\) intervening rounds. Each node receives wires from at most \(b\) preceding nodes, including retained local state. Its own share of the original entanglement is free. Separate wires of a common predecessor may feed many successors. The wiring specifies every possible input dependency, including any address selected adaptively by a message. Arbitrary computations, quantum instruments, ancillas and message dimensions within these dependencies are allowed. We can purify the initial state and implement each instrument isometrically with a private environment, deferring measurement as necessary. A raw query is a bit oracle with an address register and a response bit. A controlled query may skip the input on some branches.

Let \(W(P,Q)\) be the least expected normalized row Hamming distance of any coupling of two measured output laws. Every coupling for a pair of opposite inputs places at least \(1-2\epsilon\) mass on simultaneous success, so \(W(P,Q)\ge\Delta\). Couplings of successive pairs can be joined by conditioning on each intermediate word, giving the triangle inequality. If two laws have the same marginal outside a set of \(d\) rows, couple that entire exterior exactly and then couple the inside maximally. The probability the words differ is their joint TV distance, by summing the conditional distances against the common exterior marginal. Consequently
\[
                          W(P,Q)\le (d/M)\operatorname{TV}(P,Q).       \tag{1}
\]
Agreement of the individual row marginals alone cannot supply (1) with \(d=0\).

## Changing a single quantum operation

Fix a tape and opposite inputs \(x,y=x\oplus e_i\). Order the local nodes topologically after the common preparation. Compare hybrid circuits whose initial segments read \(x\) and whose remaining nodes read \(y\). In the step changing node \(v\), the ancestors of \(v\) all read \(x\). The **whole exterior marginal** on non-descendant output rows is identical. Correlations involving descendants may change. To see this, trace out unused outputs and run the circuit backwards from the exterior measurement. A trace-preserving operation outside its backward cone acts as the identity on that observable. This also accounts for entanglement across the boundary. Denote the number of descendant rows by \(d_v\).

Let \(A_{v,x}\Omega\) be the pure state formed using the initial purification, the common preparation and just the proper ancestors of \(v\), retaining unused registers. On the input registers of \(v\) its reduced state is exactly the one in the hybrid. Let \(V_{v,x}\) be the isometry of this node. Replacing its oracle changes the final joint measured law by TV at most
\[
 \begin{split}
 \|(V_{v,x}-V_{v,y})A_{v,x}\Omega\|
 &\le \|V_{v,x}A_{v,x}\Omega-V_{v,y}A_{v,y}\Omega\|\\
 &\qquad+\|A_{v,x}\Omega-A_{v,y}\Omega\|.                         \tag{2}
 \end{split}
\]
Indeed, the squared norm on the left is the expectation of a local positive operator in the input reduced state of \(v\). Thus any purification gives the same squared norm. Trace distance between the new pure states is at most their Euclidean difference and later channels contract trace distance. For the common preparation itself, take \(d_v=M\) and a constant initial state.

For a fixed program using \(D\) queries, each component of its normalized final vector \(\psi_x\) has a multilinear polynomial of degree at most \(D\) in \(x\). A bit-oracle matrix entry is affine in one addressed bit, and input-independent isometries preserve the degree bound. Thus the vector has a Walsh expansion \(\sum_{|S|\le D}v_S(-1)^{S\cdot x}\) with \(\sum_S\|v_S\|^2=1\). For uniform \(x\) and an independent uniform site \(i\),
\[
 \mathbb E\|\psi_x-\psi_{x\oplus e_i}\|^2
          =\frac4n\sum_S |S|\|v_S\|^2 \le 4D/n.                   \tag{3}
\]
The norms and the bound are independent of the workspace dimensions. [Beals, Buhrman, Cleve, Mosca and de Wolf, polynomial method for quantum queries](https://arxiv.org/abs/quant-ph/9802049)

Write \(K_v^-\) and \(K_v\) for the maximum query counts in the fixed proper and inclusive ancestor circuits, including the common preparation. Counts on overlapping ancestral subgraphs can be taken once within each circuit. Equations (1)–(3), Cauchy–Schwarz and the triangle inequality give the general bound
\[
 \Delta\le 2\sqrt{g/n}
      +\frac{2}{M\sqrt n}\sum_{v}d_v\bigl(\sqrt{K_v}+\sqrt{K_v^-}\bigr).       \tag{4}
\]
Nodes that make zero queries can be omitted from the sum. No postprocessing time or number of processors enters separately. The left-hand side holds for every neighboring pair after averaging the shared tape. On the right, the same upper bound on costs holds separately for each fixed tape before this average.

With one noncommunicating row stage, (4) becomes
\[
                \Delta\le 4\sqrt{g/n}+2\sqrt{(g+k)/n}.              \tag{5}
\]
This gives \(g+k=\Omega(n)\). In the layered case a stage-\(\ell\) node has \(K_v\le g+k(1+b+\cdots+b^\ell)\). Each output has at most \(b^{r-\ell}\) ancestors at stage \(\ell\), so \(\sum_{v\text{ in }\ell}d_v/M\le b^{r-\ell}\). Substitution in (4) and summation of the geometric series in \(b^{-\ell/2}\) give \(\Delta\le C_b b^r\sqrt{(g+k)/n}\). The proof permits raw queries at every stage, including after receiving quantum messages.

## A shared modular transcript

Grant a preliminary classical transcript consisting of at most \(t\) adaptive degree-\(d\) polynomial queries modulo \(m\). It is available everywhere and may select the entire quantum program and its wiring. Take weight 0 versus 1 modulo a fixed \(q\) coprime to \(m\). For a uniform hidden block \(I\) of \(h\) coordinates the parent coupling preserves both promised input marginals for every \(I\). After averaging the tape, each promised marginal retains success at least \(1-\epsilon\) under this coupling. With probability at least \(1-\delta_h\), the tape, transcript and exterior \(z=x_{\bar I}\) agree, with
\[
             \delta_h\le C_q m^t\exp[-c_q h/(m2^{m-1})^d].
\]
On disagreement charge unit cost. On agreement, both inputs use the same quantum program and differ only inside \(I\). [Coprime transcript coupling](global-modular-queries-for-writing-an-entire-physical-gap.md#a-coupling-for-adaptive-queries-and-private-row-reads)

There are two applicable estimates. First, inside each changed node, telescope its at most \(k\) oracle calls with the prefix evaluated on the first input. Each replacement has vector norm cost at most twice the square root of the query probability in \(I\), since the oracles agree elsewhere. These query states along the first path depend only on \(x\), its transcript and the tape. The hidden set is independent of this entire first marginal. Averaging and summing the reachable row fractions gives
\[
       \Delta\le \delta_h+
            2\bigl[g+k(1+b+\cdots+b^r)\bigr]\sqrt{h/n}.           \tag{6}
\]
Here each query state's restricted address probability has expectation at most \(h/n\) conditional on \(x\). A controlled skip only reduces it. At bounded \(g,k,r,d,m\), choosing \(h=\lceil C(t+1)\rceil\) shows that \(t+1=\Omega(n)\), including the case where this choice would exceed \(n\). [Quantum query hybrid argument, Bennett, Bernstein, Brassard and Vazirani](https://arxiv.org/abs/quant-ph/9701001)

Second, a bounded transcript preserves the linear bound (5) in order. For a fixed branch program of degree \(D\), let \(\bar\psi_{I,z}\) be its vector mean over fair completions of the exterior. Orthogonality of the same vector Walsh coefficients gives
\[
 \mathbb E_{I,x\ {\rm fair}}\|\psi_x-\bar\psi_{I,x_{\bar I}}\|^2
        =\sum_S\Pr(I\cap S\ne\varnothing)\|v_S\|^2 \le Dh/n.       \tag{7}
\]
The law of a promised word is dominated by \(C_q\) times the fair law and is independent of \(I\). In (2), when observations agree, insert this same exterior mean between the two evaluations of each inclusive and proper ancestor program. For transcript \(s\), the contribution of one endpoint's deviation from the mean, with its branch indicator, is at most \(\sqrt{\Pr(s)C_q D h/n}\) by (7) and Cauchy–Schwarz. This uses the fixed branch program on all inputs in (7), including inputs that would select a different branch. Summing with the descendant weights as in (4) and \(\sum_s\sqrt{\Pr(s)}\le m^{t/2}\) proves
\[
            \Delta\le\delta_h+C_{b,q}m^{t/2}b^r\sqrt{(g+k)h/n}.     \tag{8}
\]
The probabilities on each endpoint use its own promised input law. At fixed \(t,d,m,q,\epsilon,\gamma\) one can choose \(h\) constant with \(\delta_h\le\Delta/2\). Thus bounded \(r\) still requires \(g+k=\Omega(n)\), and bounded \(g+k>0\) still requires logarithmically many bounded-fan-in rounds.

## Actual encoders and a joint measurement

One bit-oracle phase query on an equal superposition of two addresses determines the XOR of those bits by measuring in the symmetric and antisymmetric basis. A singleton can be paired with the known skip address. One processor can consequently determine all of parity in \(\lceil n/2\rceil\) queries. It can publish this classical bit as part of the common preparation, or each row can compute it independently. Selecting the appropriate public valid physical template realizes both endpoints of (5) in order. There is no efficiency assumption in the lower. These upper algorithms take polynomial time on every input.

With \(k\ge1\) local queries, put up to \(2k\) raw parity inputs at each of \(\lceil n/(2k)\rceil\) leaf processors. Their exact answers combine in a tree of fan-in \(b\) in \(\lceil\log_b\lceil n/(2k)\rceil\rceil\) rounds. A separate tree per output row uses only polynomial total work for the numbered physical family. More generally use the linear-size batch of weighted modular forms for **every NP verifier**. Each leaf reads \(k\) raw bits and returns its partial sums for the forms used by a particular output row, including its markers. Each internal node adds the residues, and the final node performs the prescribed row lookup. Duplicating the tree for each row takes polynomial work, depth \(\lceil\log_b\lceil n/k\rceil\rceil\) communication rounds and zero common preparation queries. Uniform construction of the forms, field operations and final writer follows the parent theorem. For \(1\le k\le n\) and \(g=0\), the minimum \(1+r\) on the all-NP task has order \(1+\log(n/k)\) at fixed \(b\), for both printers. [Linear all-NP encoder](global-modular-queries-for-writing-an-entire-physical-gap.md#linear-many-nonadaptive-modular-measurements-suffice-for-all-np)

An unrestricted joint measurement after local queries changes the cost. Begin with the cat state \((|0^n\rangle+|1^n\rangle)/\sqrt2\). Site \(i\) uses one controlled phase query to \(x_i\). The sign becomes \((-1)^{|x|}\), which one joint cat-basis measurement reads with certainty. All proper reduced states before this measurement are independent of parity. Measuring locally in Hadamard bases produces the uniform law on the required parity class. Its opposite-class Hamming transport is exactly \(1/n\), by flipping a fixed output bit. The joint measurement followed by a full template selection produces the constant gap and has unbounded incoming fan-in.

## Identical individual laws on two genuine printed promises

Use the connected three-row header and two repeated four-clause parity packets in the parent proof. Denote the printed words \(T_{ab}\) for packet parities \(a,b\). The old minimum is zero when \(a=b\) and \(B\) of \(8B+3\) when \(a\ne b\), with \(B\ge2\). For either printer compare the uniform pairs \(\{T_{00},T_{11}\}\) and \(\{T_{01},T_{10}\}\). Equal signed multiplicities fix the numerical intervals, wire squares, compact ranks and private names under all four choices. Each emitted row depends on a single packet or on neither. Every individual row therefore has exactly the same marginal on both sides, even though every pair of opposite complete words has the registered mean separation. These are explicit random *inputs* to the energy decision. Each one's energy refers to its own full native Gibbs law.

Let \(D_a,D_b\) be the numbers of rows changed by toggling each respective packet. Their position sets are disjoint. Each opposite pair differs on exactly one whole set. Coupling by toggling the cheaper packet is optimal, giving exact joint cost \(\min(D_a,D_b)/M\). For \(B=2\), the independent enumeration compares every one of 91,484 groups in each printer, including the double toggle. Each changed signed ordinary literal changes exactly three microscopic rows in its private junction. The counts are \(D_a=D_b=12,288\), with \(M=27,811,136\) bare and \(M=36,593,600\) decorated. Thus the exact distances are \(192/434549\) and \(192/571775\). Individual marginal distances are all zero.

The lower bounds apply to encoding a robust instance from raw data. The logarithmic-depth upper works on every NP verifier and leaves open the computation of the Gibbs decision after the instance is received. The external premise \(P=\mathrm{BQP}\) alone supplies neither that decision procedure nor a lower bound on unrestricted polynomial time.

## Reproduction

The checker uses integer quantum amplitudes and exact rational probabilities. On the branching quantum network it checks 1,120 single-node replacements over 224 input cube edges, with both entanglement and interleaved raw queries. It verifies the full exterior marginal, the purified local change, the Walsh energy identities on edges and hidden pairs, and the optimal joint Hamming cost using all 495 integral Lipschitz potentials on the measured three-cube. It compares 544 matched pairs across 480 exterior and transcript choices, checks 6,132 exact local query trees and 37,884 proper cat-state marginal atoms, and inspects 90,112 literal signed rows on the two correlated native controls. Every underlying group is checked, including unchanged ones.

    python3.13 -B experiments/check_quantum_queries_for_writing_the_physical_gap.py
    python3.13 -B experiments/check_modular_queries_writing_robust_clause_lists.py
