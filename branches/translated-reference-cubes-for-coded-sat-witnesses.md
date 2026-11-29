# Extracting a SAT witness from translated physical reference cubes

On a connected encoded SAT input with \(W\ge1\) witnesses, the best stationary switch-crossing flow attainable with \(L\ge1\) translated reference flags is

\[
 \Theta\!\left(\frac{(1+\log_2 W)\min(1,L/W)}{N+1}\right).
\]

Here \(N\) counts encoded names. A flag consists of a center and a coordinate order and contains all its nested coordinate cubes. The flags, their weights and the transition may depend on every signed clause and even on every witness. On the connected code with all \(2^t\) messages satisfying, polynomially many flags give exponential full physical second moment from polynomially many polynomial-length runs started in the stationary balanced reference basin. Each switch crossing can edit \(\lfloor P/8\rfloor\) encoded coordinates, where \(P\) includes \(N\), the comparator switch and all its ternary verification helpers. Every other physical coordinate can change freely.

The signs also determine a computational test. One deterministic errors-and-erasures decoding per offered flag extracts a SAT witness whenever the flow exceeds an explicit exponential threshold. A polynomial-time quantum constructor of polynomial libraries with inverse-polynomial flow on uniquely satisfiable inputs exists with bounded success **if and only if SAT belongs to BQP**. On the unit-signing family with common unsigned scopes, exactly \(2^t\) sign-independent deterministic flags are needed for inverse-polynomial flow on every signing for all sufficiently large \(t\). The correct single center gives constant two-step passage at the balanced index with zero raw edits and an expected-polynomial-cost full-state step. [Physical reference-index model](tempering-the-reference-index-of-the-physical-witness-counter.md) · [Uniform-witness physical completion](completing-uniform-witnesses-on-the-balanced-physical-template.md)

## The distance after paying for the verification circuit

Let \(F\) be a 3-CNF on \(t\ge1\) bits and \(W\) its number of witnesses. Repeated literals and clauses may be removed, and a tautology may be dropped. An empty clause is a positive unit on a wire pinned to zero. The case \(t=0\) can be decided directly. Choose the least \(b\ge1\) such that \(q=2^b\ge16d\), where \(d=\lceil t/b\rceil\). Encode a word \(w\) as the coefficients of a polynomial \(f_w\) of degree below \(d\) over \(\mathbb F_q\), using zero high bits in the last coefficient. For \(z,u\in\mathbb F_q\) print the binary linear form \(u\cdot f_w(z)\), with the dot product in binary field coordinates. The field has size \(O(t+1)\) and is constructed by enumerating monic binary polynomials and testing irreducibility.

Start at the pinned zero wire and compute those \(q^2\) forms by prefix sums of their input bits. Share identical prefixes. Each XOR gate is defined by four ternary clauses and has exactly one extension for each input. Include \(F\), all original names, the zero wire and all gates. Let \(B\le1+t+tq^2\) count these names, and let \(h\) count their ternary clauses, including ternaries from \(F\). Append \(R\) complete panels of \(q^2\) individually named outputs using two binary equality clauses per output. Choose

\[
R=\max\left(1,\left\lceil\frac{15(B+h+1)}{q^2}\right\rceil,
                \left\lceil\frac{4096(t+1)}{q^2}\right\rceil\right),
\quad N=B+Rq^2,\qquad P=N+h+1.
\]

The encoded word \(E(w)\) includes all \(N\) names. The systematic encoding extends each original word uniquely when its checks are imposed. The original clauses keep precisely the satisfying extensions. The check graph is connected because each nonconstant prefix attaches to a chain starting at zero. Every original bit participates in some form by injectivity, and every repeated output attaches even when its form is zero. The comparator described below uses exactly \(P\) raw names. The \(Rq^2\) output names constitute at least \(15P/16\), and \(P\ge4096(t+1)\).

Two different polynomials differ at \(q-d+1\) or more evaluation points. At such a point their repeated Hadamard symbols differ at exactly \(D_i=Rq/2\) coordinates. The code has distance at least

\[
 D=(q-d+1)D_i\ \ge\ \frac{225}{512}P.                         \tag{1}
\]

The input, verifier and physical template at fixed retained order have polynomial explicit length. Gate and equality checks may have large occurrence counts. This construction uses the balanced template's general input interface.

## Decoding a cube and a whole flag

Write \(C(c,S)\) for the uniform distribution obtained by fixing \(x_i=c_i\) outside \(S\) and choosing the \(j=|S|\) remaining bits independently and fairly. The mean Hamming distance to a word \(v\) is

\[
 \mu(v;C)=a+j/2,\qquad a=|\{i\notin S:c_i\ne v_i\}|.
\]

The full distance law is \(a+\operatorname{Bin}(j,1/2)\). Put \(r=\lfloor P/8\rfloor\), \(s=9P/64\). If every satisfying codeword has \(\mu>s\), the probability that a sample from \(C\) lies within \(r\) of any witness is at most

\[
 W\exp[-2(P/64)^2/P]\ \le\ e^{-P/4096}.                         \tag{2}
\]

For \(j=0\) the event is empty. For \(W=1\) the sharper bound is \(e^{-P/2048}\). Conversely any witness with \(\mu\le s\) is recovered from the cube by the decoder below.

Fix a flag and write \(\mu_j\) for the mean at level \(j\) for a particular word. Releasing a coordinate changes the mean by exactly \(1/2\) in absolute value. If \(\mu_j\le s\) then \(j\le2s\). The single level \(j_\bullet=\lfloor s\rfloor\) therefore satisfies

\[
                 2\mu_{j_\bullet}\le 3s+1<D .                    \tag{3}
\]

This level lies in \([0,N]\) by the panel-size bound. Two different codewords cannot both have mean below \(D/2\) at the same cube, by the triangle inequality and (1). Thus **one flag can be promising for only one message over all its levels**. More generally, for two arbitrary binary words at levels \(i,j\) of one flag their mutual distance is at most \(\mu_i(v)+\mu_j(v')+|i-j|/2\le3\max(\mu_i(v),\mu_j(v'))\). The factor three is attained on \(0^{3a},1^{3a}\) with a center having \(a\) ones. Release the \(2a\) zeros first and use levels zero and \(2a\).

Here is the deterministic decoder used for (3). Regard every free binary coordinate as an erasure with cost \(1/2\). At outer symbol \(z\), choose a repeated Hadamard symbol of smallest expected distance \(e'_z\) and assign it confidence \(c_z=\max(0,1-2e'_z/D_i)\). If the true symbol costs \(e_z\), erasing positions with \(c_z\le U\) for a common uniform \(U\in[0,1]\) has expected penalty at most \(2e_z/D_i\) per symbol, counting a retained error twice and an erasure once. A correct candidate has penalty \(1-c_z\). For an incorrect candidate the penalty is \(1+c_z\), and the bound follows from \(e_z+e'_z\ge D_i\) and \(e'_z\le e_z\). These inequalities hold with erased bits because they hold after averaging the ordinary Hamming triangle inequality.

If \(2\mu<D\), the expected total penalty is below \(q-d+1\). Test every distinct confidence threshold including zero. Some retained set with \(m'\) symbols thus has at most \(e=\lfloor(m'-d)/2\rfloor\) errors. On its received symbols \(v_z\), solve the homogeneous linear equations \(Q(z)=v_z L(z)\) with \(\deg Q<d+e,\ \deg L\le e\). At a successful threshold the true error locator supplies a nonzero solution. Every nonzero solution has \(L\ne0\) and agrees with \(Lf_w\) in its numerator on at least \(m'-e\ge d+e\) distinct points. Polynomial division recovers \(f_w\). At other thresholds skip failed systems, inexact quotients and candidates with nonzero padding, invalid SAT assignments or full cube mean at least \(D/2\). Every accepted word is a verified witness. The threshold procedure is generalized minimum-distance decoding with an explicit literal verifier. [Forney, *Concatenated Codes*](https://dspace.mit.edu/entities/publication/8cc6c4b2-5a2f-4205-a461-43f8628dc20f) · [Related panel readout from averaged signs](isolating-source-words-by-completion-counts.md#recovering-a-full-old-word-from-average-case-predictions-on-one-panel)

## The normalized physical flow

Guard the encoded clauses with a new switch \(b_0\). For each ternary \((l_1,l_2,l_3)\) define one extra OR helper \(g=l_1\lor l_2\) in both arms and impose \(\neg b_0\lor g\lor l_3\). The shorter encoded clauses are directly guarded. For each fixed reference coordinate impose \(b_0\lor[x_i=c_i]\). The \(b_0=0\) reports now have exactly \(2^j\) choices, and the \(b_0=1\) reports are the \(W\) satisfying encoded words. Each choice determines all \(h\) OR helpers, even in the reference arm. The incidence graph remains connected. The seven-window physical printer balances the maximal multiplicities of these reports and sums both selector majorities under its two prescribed matching observations. The raw names used in \(P\) precede this last compilation. [Literal guarded counter](near-uniform-sat-witnesses-on-a-common-physical-template.md) · [Native mass of the remaining states](which-native-witness-the-common-physical-template-returns.md#the-remaining-mass-at-the-registered-strengths)

Give each \((j,\mathrm{flag})\) its own normalized physical law. First choose \(j\) uniformly from zero through \(N\), then choose a flag with any input- and level-dependent distribution. This includes singular distributions and finite libraries with unreported weights. Each maximal-report subset of size \(a\) has physical maximal mass between \(\Lambda^{-1}a/(W+2^j)\) and \(\Lambda a/(W+2^j)\). Here \(\Lambda=e^{\epsilon_m}(1+\delta)\) and \(\delta=e^{-16m}\) bounds the nonmaximal mass for \(m\) program rows. The common template has the same program size for all these flags and levels. At registered strengths \(\Lambda=1+o(1)\), and \(\Lambda\le2\) also suffices with calibrated tolerance at most \(1/4\).

Consider any transition preserving this joint law, including additional stationary auxiliaries. On a switch change require that the two decoded words on the \(N\) encoded names have distance at most \(r\). All other named fields can change freely. Writing \(\mathcal F_{01}\) for one-direction stationary flux and \(\mathcal W=E(\mathrm{SAT}(F))\), we have

\[
 \mathcal F_{01}
 \le 2\delta+
 \frac{\Lambda}{N+1}\sum_{j=0}^N
 \mathbb E_{\mathrm{flag}\mid j,F}
 \left[\frac{2^j}{W+2^j}\Pr_{X\sim C_j}
             \big[d(X,\mathcal W)\le r\big]\right].                \tag{4}
\]

Each nonmaximal endpoint costs at most \(\delta\) by stationarity. With both endpoints maximal a crossing must start from one of the counted reference words. This proof permits changes of both level and flag at a transition. On SAT inputs each sector has stationary mass at least \(1/(2\Lambda(N+1))\), using \(j=0\) on the witness side and \(j=N\) on the reference side. Thus inverse-polynomial switch conductance implies inverse-polynomial absolute flux. Starting from the stationary law conditional on an event \(A\) in one arm, the probability of crossing by \(T\) steps is at most \(T\mathcal F_{01}/\pi(A)\). Equality of the two stationary fluxes gives the same result from the other arm. At \(j=\lfloor\log_2 W\rfloor\) either arm together with that level has inverse-polynomial mass.

If the flux exceeds \(2\delta+\Lambda e^{-P/4096}\), the binomial tail and (4) give some cube with a satisfying message at mean distance at most \(s\). Decode exactly one middle cube per offered flag, or decode each offered cube when the library consists of unrelated individual cubes. This deterministic search needs no physical samples, transition simulation or library weights. If a randomized procedure instead samples from the specified joint law of \((j,\mathrm{flag})\), draw a raw reference word \(X\) cheaply and decode its point cube. Its success probability is at least \((\mathcal F_{01}-2\delta)/\Lambda\), since \(2r<D\). The same last argument holds for any efficiently sampled reference-word law with the corresponding pointwise maximal-arm domination.

For the complexity claim it suffices to promise a good explicit library on inputs with exactly one witness. For a satisfiable input having \(W\) witnesses, try every hash length \(l=1,\ldots,t+1\). Add uniformly random affine binary equations with \(l\) output bits equal to zero, using uniquely determined XOR gates to compile them as 3-CNF before the encoding. At \(l=\lceil\log_2 W\rceil+1\), put \(p=2^{-l}\). The expected number of isolated surviving witnesses is at least \(Wp(1-(W-1)p)\ge3/16\) by pairwise independence. This number is an indicator. Run the constructor on these inputs and verify all extracted words on the original clauses. Polynomially many trials suffice at inverse-polynomial construction success, and no nonsolution is accepted. A randomized classical constructor would put SAT in RP; a polynomial-time quantum constructor would put SAT in BQP. Conversely, a BQP decision algorithm finds a unique witness by amplified prefix queries, verifies it and prints its centered flag. The last section proves that this flag achieves the promised flow. Thus the quantum constructor is equivalent to SAT in BQP. With the external premise P = BQP the constructor would imply P = NP; the equivalence does not provide the constructor. [Valiant and Vazirani, *NP is as easy as detecting unique solutions*](https://ics.uci.edu/~vazirani/ValVaz.pdf)

## The optimum with many witnesses

Fix an arbitrary library of \(L\) flags on the signed input and write \(K=\min(L,W)\), \(k=\lfloor\log_2 W\rfloor\). At most \(K\) satisfying messages have \(\mu\le s\) at any level of any flag. At a maximal witness endpoint belonging to this set, its total available mass over all indices is at most

\[
 \frac{\Lambda K}{N+1}\sum_{j=0}^{N}\frac1{W+2^j}
 \ \le\ \frac{\Lambda K(k+3)}{W(N+1)}.
\]

For a crossing to any other witness, the reference endpoint must hit one of the remaining balls. Their combined cube probability is at most \(e^{-P/4096}\) by (2). Combining the two endpoint charges gives

\[
       \mathcal F_{01}\le
       2\delta+\Lambda e^{-P/4096}
       +\frac{\Lambda K(k+3)}{W(N+1)}.                            \tag{5}
\]

For a matching lower bound, choose any \(K\) different witnesses and give their centered flags equal weight at each level. Use reference levels \(k+1,\ldots,2k+1\). Every good reference with center \(E(w)\) there is within \(2k+1\le r\) of that word. Its centered flag supplies at least \((k+1)/(2\Lambda K(N+1))\) such reference mass. At levels \(0,\ldots,k\), summed across all flags, the good witness mass carrying \(E(w)\) is at least \((k+1)/(2\Lambda W(N+1))\). Couple the smaller amount in each direction between these two groups for each selected witness, using their normalized full-state laws, and hold the rest. The groups are disjoint, and the coupling is reversible and respects the edit cap. Hence the supremum over libraries, priors and kernels is at least \(K(k+1)/(2\Lambda W(N+1))\). Since \(N\) is polynomial in \(t\) after clause normalization, both exponential remainders in (5) are negligible even at \(K=1,W=2^t\). This proves the stated order. The matching coupling is an existence result for the normalized physical laws.

For a direct full-moment counterexample take the empty original conjunction, followed by all connected code checks, so \(W=2^t\). Start each of \(M\) trajectories from \(\pi\) conditional on \(j=k,b_0=0\). This event has mass at least \(1/(3\Lambda(N+1))\) for every \(W\ge1\). After at most \(T\) steps retain any visited switch and complete it arbitrarily. At target index \(k\) the witness arm has probability at least \(1/(2\Lambda)\). Write \(C=\sum_y \pi_k(y)^2/Q(y)\) for the full relative second moment. The path union bound gives

\[
 C\ \ge\ \frac{1}{12\Lambda^3(N+1)MT\,\mathcal F_{01}}.
\]

For the all-messages code this is \(\Omega(2^t/[L(t+1)MT])\) for polynomial \(L,M,T\). This holds even when the constructor receives the complete solution set. A fresh randomized center drawn from a distribution of large support belongs to a different library model.

## The sharp public library size

Use \(F_w=\bigwedge_i[x_i=w_i]\). These \(2^t\) signings have identical unsigned code scopes and every signing has one encoded witness. A deterministic public flag satisfying (2)'s mean threshold for some signing determines that message uniquely by (3), even when its best level is selected after reading the signs. With \(M<2^t\) public flags, at least \(2^t-M\) signings therefore have

\[
                    \mathcal F_{01}\le 2\delta+\Lambda e^{-P/2048}. \tag{5}
\]

For one of those signings initialize at \(A=\{j=0,b_0=0\}\) from its conditional native law, including the flag and all auxiliaries. Keep the reported switch from any of \(K\) trajectories observed through time \(T\), allowing informed choice of the run and time and any subsequent private completion. The target at index zero gives switch one mass at least \(1/(2\Lambda)\); also \(\pi(A)\ge1/(2\Lambda(N+1))\). The full relative second moment \(C=\sum_y \pi_0(y)^2/Q(y)\) satisfies

\[
              C\ \ge\
       \frac{1}{8\Lambda^3(N+1)KT(2\delta+\Lambda e^{-P/2048})}.    \tag{6}
\]

This follows from the run union bound and Cauchy–Schwarz on the single retained bit. A correlated initialization across runs is allowed if each trajectory has the stated conditional law. The assertions about first passage and (6) apply to that initialization.

For the upper bound publish all \(2^t\) flags centered at the extensions \(E(w)\), in any common order. Read the printed unit signs and select the corresponding flag. At level zero both arms have a maximal report with the identical encoded word \(E(w)\), each of native mass at least \(1/(2\Lambda)\). Resample the entire physical state independently at its current level and reject forbidden switch changes. This reversible step contributes stationary flow at least \(1/(4\Lambda^2(N+1))\) even at radius zero. From any state of a given arm at level zero, a maximal redraw in that arm followed by a maximal redraw in the opposite arm gives passage within two steps with probability at least \(1/(4\Lambda^2)\). Conditional on a known unique witness, uniform comparator reports are explicit at every level by ranking its one witness and \(2^j\) references and filling their OR helpers. The balanced-template exact sampler then supplies the full physical redraw, including nonmaximal states. Implementation cost is polynomial in expectation in the printed size at fixed retained order. On these unit sources one signed-input constructor can compute its single correct flag directly. [Full-state adapter and decoder](../experiments/translated_reference_cubes_for_coded_witnesses.py)

## Reproduction

The checker compiles 34 messages, verifies 177 pair distances, and checks every one of the five valid reports on a translated comparator with 49,277 clauses and 16,424 raw names. It tests 636 outer errors-and-erasures cases and 24 mixed binary corruption patterns. A separate 4,624-bit corruption defeats the single hard interpolation and is recovered by confidence thresholds within the 4,764-edit cap. All 16 messages in the flag control decode at level 2,891 even though their centers lie outside the cap and their favorable level is 5,140. Exact enumerations test 880 cube histograms, 24 attaining three-radius examples, and 72 exact normalized maximum flows on 10,800 weighted atoms with multiple witnesses and two split maximal atoms per report. A separate transport check tests 36 witness-count/library-size combinations against 12,894 literal reference words. The isolation control enumerates 271,724 affine hashes on 14 witness sets. Full native calibration and full-size complexity rely on the cited physical comparison and completion proofs. [Executable checks](../experiments/check_translated_reference_cubes_for_coded_witnesses.py)
