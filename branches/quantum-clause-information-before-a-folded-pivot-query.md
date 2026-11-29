# Quantum clause information before a folded pivot query

A quantum message can give a finite advantage in Håstad's signed pivot test. On a two-round source with five occurrences per variable, one qubit increases the achievable right-product correlation by at least \(101/5000\) over the optimal classical bit at a designated left question, for **every** noise level in the schedule. The measurement may use the whole fresh truth table. On the growing repeated gap games, a constant correlation above the noise bound requires \(\Omega(u)\) qubits, even with arbitrary prior entanglement. The same lower bound holds for distinguishing the complete signed exterior word on the proper copied print, with one jointly encoded memory for the entire star. There is a matching \(O(u)\)-qubit disclosure.

The sender knows the outer questions and noise levels. It must send its state before the fresh pivot truth table, the right truth tables, the test flips and the copy indices are sampled. The right proof is a fixed classical word. The memory may be measured jointly with the full public pivot query and levels after they are drawn. All bounds below allow unlimited computation, a nonuniform encoding, and a separate measurement at every public query. The register is finite-dimensional, with no stipulated bound on the receiver's share of prior entanglement.

## One row and its operator-valued left test

Use the disjoint-copy repeated game of value \(v\), variable question \(U\), clause question \(R\), and uniform noise schedule \(F3S^\delta(u)\) with \(0<\delta\le1/8\). Let \(Y\) be additional public randomness sampled from a distribution depending only on \(U,e\). It may include information simulated from these data. Give the receiver a state \(\rho_{R,U,e,Y}\) and put
\[
 b(R,U,e,f)=\mathbb E[B_R(g_1)B_R(g_2)\mid R,U,e,f],\qquad
 \chi_Q=\mathbb E_{U,e,Y,f}
       \left\|\mathbb E_{R\mid U,e,Y}\big[b(R,U,e,f)\rho_{R,U,e,Y}\big]\right\|_1 .
\]
This trace norm is the optimum signed correlation of the product with a binary measurement on the given memory. It is twice the trace distance between the two right bits with this memory and two independent uniform bits with its actual marginal, retaining all the public data. Simultaneous negation of the two right truth tables preserves the memory, fixes the addresses and reverses both answers, which gives the four operator blocks in this identity. [Classical game and literal-address audit](which-questions-a-folded-pivot-tester-may-see.md) · [Håstad, JACM 48 (2001), §§3 and 6](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=37)

Choose a Hermitian contraction \(A(f)\) attaining the trace norm at each \(U,e,Y,f\). Its normalized Fourier coefficients on the uniform truth tables satisfy
\[
  \sum_\alpha \widehat A_\alpha^2=\mathbb E_f A(f)^2\preceq I .
\]
To see this, expand the two factors of each square in their original order and sum the characters. Orthogonality leaves only equal truth tables. Thus the squared coefficients are effects of one measurement with an additional leftover outcome.

In the fixed right proof, draw an odd \(\beta\) from \(\widehat B_R(\beta)^2=w_\beta\). Every \(y\in\beta\) satisfies the clause question. With \(s_x=|\{y\in\beta:y|_U=x\}|\), define \(K_\beta(f)\) as the product over \(x\) of \((-1)^{s_x}\) at \(f(x)=+1\) and \((1-2e)^{s_x}\) at the other entries. Then \(b=\sum_\beta w_\beta K_\beta(f)\). Write \(k_{\beta,\alpha}=\widehat K_\beta(\alpha)\); its support lies on subsets of \(\pi_U\beta\). The scalar square-norm and noise-schedule estimates give, for \(c=1/35\),
\[
 \mathbb E_e\mathbb E_{U\mid R}|k_{\beta,\varnothing}|\le M_\delta\le2\delta/3,
 \qquad
 \mathbb E_{U\mid R}\|K_\beta\|_2\le 2(e|\beta|)^{-c}\quad(e|\beta|\ge1).
\]
These two estimates are applied to fixed \(R,\beta\) and are uniform over the states and observables. The auxiliary \(Y\) can always be averaged out of their upper bounds. [Proof from Håstad's projection estimate](which-questions-a-folded-pivot-tester-may-see.md#the-channel-at-a-fixed-right-fourier-set) · [Primary Lemma 6.9](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=40)

Fix \(e\) and \(S\ge1/e\). For each \(\beta\) let \(J_\beta\) be the nonempty subsets of \(\pi_U\beta\). On the small right sets define
\[
 D=\sum_{|\beta|<S}w_\beta\sum_{\alpha\in J_\beta} k_{\beta,\alpha}\widehat A_\alpha,
 \qquad F=\sum_{|\beta|<S}w_\beta\sum_{\alpha\in J_\beta}\widehat A_\alpha^2 .
\]
Then \(D^2\preceq F\preceq I\). For a vector \(z\), Cauchy–Schwarz bounds the squared norm of \(\sum_\alpha k_{\beta,\alpha}\widehat A_\alpha z\) by \(\|K_\beta\|_2^2\sum_{\alpha\in J_\beta}\|\widehat A_\alpha z\|^2\), with \(\|K_\beta\|_2\le1\). Apply convexity of the squared norm over \(\beta\), giving any missing mass the zero vector. This proof applies to noncommuting measurements. The same calculation bounds the operator norm of each nonempty contribution at \(|\beta|\ge S\) by \(\|K_\beta\|_2\). Together, the empty coefficient and the large sets cost at most \(M_\delta+\mathbb E_e\,2(eS)^{-c}\).

For any reference state \(\sigma_{U,e,Y}\) independent of \(R\) given the indicated data, a legal classical two-prover strategy gives
\[
                        \mathbb E[\operatorname{Tr}\sigma F\mid e]\le Sv.       \tag{1}
\]
At the preagreed level, the variable prover receives only \(U\), samples \(Y\) locally and draws nonempty \(\alpha\) with probabilities \(\operatorname{Tr}(\sigma\widehat A_\alpha^2)\). On that outcome it sends a uniform \(x\in\alpha\); remaining mass returns a fixed assignment. The clause prover receives only \(R\) and sends a uniform \(y\) in its spectral draw \(\beta\). Each pair counted in \(F\) contributes consistency probability at least \(1/|\beta|\). All the measurement probabilities in this game strategy are fixed scalar functions of the legitimate local inputs. Thus (1) uses the original *classical* game value.

## Dimension and conditional information

Suppose \(\rho_{R,U,e,Y}\preceq B\,\sigma_{U,e,Y}\) pointwise. The low contribution is at most \(\sqrt{BSv}\) by \(D^2\preceq F\), (1), and Cauchy–Schwarz. Optimizing \(S\) level by level gives
\[
               \chi_Q\le G_B=M_\delta+3\mathbb E_e (Bv/e)^{1/37}.               \tag{2}
\]
Indeed \(S=e^{-1}(e/(Bv))^{1/(1+2c)}\) suffices when \(Bv\le e\), and the entire nonempty contribution at the other levels is at most one. At \(Bv\le e_{\min}(\delta^2/64)^{36}\) the fixed cutoff in the classical audit gives \(\chi_Q<\delta\).

For \(q\) unassisted qubits take \(B=2^q\) using the maximally mixed reference. A classical shared random seed independent of the questions can be included in \(Y\). For \(q\) qubits with prior entanglement take \(B=4^q\). In detail write \(m=2^q\) and let \(E\) be the receiver's old system. At fixed local data, its marginal \(\sigma_E\) before the message is independent of \(R\) by no-signalling. Pinching a positive \(\rho_{ME}\) in a basis of the \(m\)-dimensional message gives \(\rho_{ME}\preceq m\sum_j P_j\rho_{ME}P_j\), by Cauchy–Schwarz on its positive square root. Each diagonal block is dominated by \(\sigma_E\). Thus \(\rho_{ME}\preceq m^2(I_M/m)\otimes\sigma_E\). An input-dependent operation performed locally by the receiver can be absorbed into the measurement. A Bell basis saturates this domination factor at one qubit.

For an arbitrary finite quantum memory put \(I_Q=I(R;M\mid U,e,Y)\) in nats. This is the mean relative entropy between each delivered state and the reference \(\bar\rho_{U,e,Y}=\mathbb E_{R\mid U,e,Y}\rho_{R,U,e,Y}\). For a common cutoff \(S\ge1/e_{\min}\) and \(0<h<1\) with \(Sv<h^2\),
\[
   \chi_Q\le G_I=M_\delta+2(e_{\min}S)^{-c}+h+
          \frac{I_Q+\log 2}{\log(h^2/(Sv))}.                                  \tag{3}
\]
Consider the spectral projection \(P_h=\mathbf1_{\{|D|>h\}}\), which may depend on the full classical question tuple for this information comparison. We have \(h^2P_h\preceq F\) and \(D\preceq hI+P_h\). The reference success probability \(p_0\) averaged over the tuples is at most \(Sv/h^2\) by (1). Let \(p\) be its actual success probability. Applying this binary measurement to the two classical-quantum states, both with the same classical question records, gives \(I_Q\ge d(p\Vert p_0)\ge p\log(1/p_0)-\log2\). The zero reference case follows by support containment. The actual low contribution is at most \(h+p\), which proves (3). This use of the query-dependent projector is in the relative-entropy comparison only. [Lindblad, monotonicity of quantum relative entropy, CMP 40 (1975)](https://link.springer.com/article/10.1007/BF01609396) · [Nayak, FOCS 1999, entropy bounds for random access codes](https://arxiv.org/abs/quant-ph/9904093)

Taking \(\omega=\sqrt{\log(1/v)}\), \(S=\exp(\omega)/e_{\min}\) and \(h=\exp(-\omega)\), the denominator in (3) is \(\log(e_{\min}/v)-3\omega\) and the two new error terms vanish. A fixed excess \(\chi_Q\ge M_\delta+\eta\) requires \((\eta-o(1))\log(1/v)\) nats. Since \(v\le2c_0^u\) on the repeated NO family at a fixed original gap, this is linear in \(u\).

## One message about a complete star

Let \(d=a+b\) be fixed, with both sign counts positive. First consider the untrimmed independent-row experiment. Choose the old scope \(V\) and a canonical representative of the unordered pair \(\{f,-f\}\) at that scope. Together they form the old pivot \(z\). Draw all \(d\) outer records \(T_i=(U_i,R_i)\) independently conditional on \(V\), where \(U_i\) can include the order of the names. Draw the levels \(\mathbf e\) independently. The encoder can use \(V,\mathbf T,\mathbf e\). Its single joint state is independent of the choice of \(f\) and the inner test coins. Evaluate the positive rows at the canonical \(f\) and the negative rows at its negative. The public record includes \(z,\mathbf e\).

Write \(\Delta\) for the trace distance from the actual state of the word, public record and memory to a uniform \(2d\)-bit word tensored with the actual public record and memory marginal. For the untrimmed experiment,
\[
                                \Delta\le d\,G,                                  \tag{4}
\]
where one may take (2) for the entire message, or (3) with \(I_Q=I(\mathbf T;M\mid V,\mathbf e)\).

To prove (4), replace the rows one at a time with two uniform bits. For the comparison at row \(i\), reveal all the other outer records. Given \(U_i,e_i\), this extra data and the other levels can be sampled locally from \(V,e_i\), independently of \(R_i\). This is an allowed \(Y\) in (1). Given these records and the pivot, every other output can be simulated by its own independent inner coins or by uniform coins for an already replaced row. Discarding the extra records contracts trace distance. The one-row cost with uniform signed \(f_i\) was \(\chi_Q/2\). Restricting it to the chosen canonical half costs a factor at most two since the half has probability \(1/2\) at every \(V\). The retained sign and public canonical pivot determine each other. For (3), the chain rule and nonnegativity give \(I(R_i;M\mid U_i,\mathbf T_{-i},\mathbf e)\le I(\mathbf T;M\mid V,\mathbf e)\). This argument never draws a second copy of the quantum memory.

For the actual printer use its same proper-row deletion, sign balancing, copy injection and integer multiplicity. Let \(r\) be the removed probability in the original single-row experiment, \(K\) the copy-bank size and \(1+\tau\) the integer weight distortion bound. Then
\[
     \Delta_{\rm print}\le
      (1+\tau)\big[dG+2(d+1)r\big]+\binom{2d}{2}/K.                             \tag{5}
\]
For an arbitrary fixed word on the copy banks, use a separate coherent right proof per row, constructed by choosing one uniform index independently at each old name. This random choice precedes the test; the proof of (4) is uniform over such proofs even when the \(d\) words differ. After collision deletion both names on a row are distinct, and averaging the coherent proof then gives precisely independent copy indices at both slots. The register still encodes only the outer questions and levels. Rows with duplicate printed names across different outer tests may be tracked with their underlying records and multiplicities. Use the printer's paired trimming or choose the corresponding number of raw complement partners within each aggregated row pair.

For an old pivot of initial mass \(\mu_z\), both signs have the same retention probability \(p_z\) because their original masses agree and their trimmed multiplicities agree. Thus \(\sum\mu_z p_z=1-r\). Before final reweighting the pivot mass is \(\mu'_z=\mu_zp_z/(1-r)\) and its \(d\) rows have their separate retained laws. Changing only the pivot costs at most \(r\) in TV. At the new pivot weights, conditioning all row draws on retention costs at most \(d\sum_z\mu'_z(1-p_z)\le dr\), using \(\sum\mu_z p_z^2\ge(1-r)^2\). Vanished pivots have zero new weight. Attaching the encoded state and evaluating the words are channels on these records, so the joint distance grows by at most \((d+1)r\), including the case that trimming depends on the signed query. Passing to distance from uniform times the **new** marginal costs at most twice this much. Integer reweighting then multiplies the distance by at most \(1+\tau\), since \(z\) is a classical block of the joint state. Finally conditioning the indices to be distinct preserves the outer records and memory marginal and costs at most their collision probability. This proves (5) for the sampled empirical distribution with the old pivot visible.

In particular, for any fixed \(d\) and desired positive accuracy one can first choose \(\delta\) small enough, then \(u,K\) large and \(\tau\) small. On the repeated NO sources even \(q=\gamma u\) entanglement-assisted qubits obey the prescribed accuracy for sufficiently small fixed positive \(\gamma\). Equivalently a fixed separation above the stated noise and print errors requires \(\Omega(u)\) qubits, or \(\Omega(u)\) conditional Holevo information in the underlying experiment. This concerns the information supplied before \(f\). It permits any measurement chosen later and does not price computation on the entire received reduction.

To attain constant separation, assign \(+1\) to every raw right address and every copy. The answer is a dictator on the largest satisfying label. Send the projected label of the **first** row, using \(u\) bits in the canonical order of \(V\). The product on that row has conditional mean either \(-1\) or \(1-2e_1\), even given the canonical pivot. Its contribution to distance from a fair pair is at least \((1-2\delta)/2\) at every initial pivot. The printed distance is at least \(\big[(1-2\delta)/2-2(d+1)r\big]/(1+\tau)\), since the final pivot density is at least \(1/(1+\tau)\) and coherent copies make index conditioning immaterial. With shared Bell pairs this disclosure uses \(\lceil u/2\rceil\) qubits. This gives the matching order on actual NO instances. [Bennett and Wiesner, *Physical Review Letters* 69 (1992)](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.69.2881)

## A strict one-qubit advantage on genuine folded addresses

Take two copies of the all-positive 25-clause source \((a_i,b_j,c_{i+j})\) with \(i,j\in\mathbb Z_5\). All 15 variables in each copy occur five times. Condition the two clauses on different copies, and inspect the variable question picking \(a_0\) in each. The 25 possible pairs of clauses have distinct full scopes. Assign respectively 8, 8 and 9 of these scopes a local dictator projecting to \(00,01,10\), using the copy order to name the two positions. Each requested projection has a satisfying extension, for instance by setting its other four bits to one. Giving every full raw mask the value of its dictator at this extension makes a globally consistent folded proof. Choose legal dictators on the remaining scopes arbitrarily. Both orders of the distinguished question occur with combined probability \(1/225\).

Write \(p=(8,8,9)/25\). At the three used points let \(s_i=-f(x_i)\), independent uniform signs. The conditional product on point \(i\) has mean \(-e+(1-e)s_i\). A classical one-bit encoder partitions the three labels into two bins. Randomized encodings and prior shared randomness cannot improve the maximum, since the best measured correlation is convex in the channel. Even if the encoder sees the full clause question, averaging within each of the three labels gives such a stochastic channel. For a partition its optimum is the average over all \(s\) of the sum over bins of the absolute within-bin weighted product mean. The eight ordered partitions give optimum \(17/25\) at \(e=0\) and \(127/200\) at \(e=1/8\). Convexity in \(e\) bounds the optimum on the intervening interval by their chord, \(17/25-9e/25\).

Send the three pure real qubit states with Bloch vectors
\[
       r_1=(-3/5,4/5),\qquad r_2=(-3/5,-4/5),\qquad r_3=(1,0)
\]
in the \(X,Z\) plane. For constant \(s\) output its sign. Otherwise let \(i\) be the unique minority sign and measure \(s_i(r_{i,x}X+r_{i,z}Z)\). The observables change sign on the complement table, so the additive \(-e\) term cancels. At \(e=0\) the achieved correlation is
\[
 \tfrac14+\tfrac14\sum_i(2p_i-r_i\cdot\bar r)=468/625,
 \qquad\bar r=\sum_jp_jr_j .
\]
At every scheduled level it is \((1-e)468/625\), exceeding the classical chord by at least \(101/5000\). All 16 truth tables, including the unused fourth entry, are averaged. At other left questions the qubit can use orthogonal encodings to achieve the classical optimum there. The advantage therefore persists on the entire finite test with the fixed proof, by at least \(101/1125000\) in correlation. This example is on a satisfiable regular-clause source. The asymptotic information bound uses the repeated gap value on NO.

The checker evaluates 432 exact matrix inequalities, 3,200 folded-mask reads, and all four dense-coding states. A different five-clause source exercises actual collision removal, balanced multiplicities and all 24 injections at a four-copy bank. Its 146,880 signed row-pair types use unequal copy banks and a noncommuting joint memory depending on both clause records. Three of the six original pivot names disappear entirely. Summing its signed words bounds the printed trace distance by \(0.000029484\), with a deleted fraction above \(1/2\) in this small control. All matrix comparisons and square-root enclosures use rational arithmetic. [Reproducible controls](../experiments/check_quantum_memory_in_the_folded_pivot_test.py)
