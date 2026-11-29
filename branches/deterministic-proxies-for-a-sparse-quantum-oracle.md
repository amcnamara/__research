# Deterministic proxies for a sparse quantum oracle

Consider a specified \(q\)-query quantum circuit on a specified initial state, with coherent access to an unknown Boolean table on \(N\) addresses. At most \(s\) addresses return one. A deterministic classical algorithm can produce a small reference oracle \(D\), consisting only of verified ones, with the following worst-case guarantees. The reference circuit can then run without further access to the unknown table.

| Accuracy required from the reference circuit | Sufficient number of actual Boolean reads |
| --- | --- |
| Final state within trace distance \(\epsilon\) | \(O(\min\{N,sq^2/\epsilon^2\})\) |
| All probabilities of one specified output measurement within Euclidean distance \(\epsilon\) | \(O(\min\{N,sq^2/\epsilon\})\) |

Both powers of \(\epsilon\) are necessary in the worst case. The second lower bound already holds for one output bit. There is also a fixed classical-output experiment for which approximating the entire output law in total variation costs \(\Omega(sq^2/\epsilon^2)\) deterministic reads. The estimates concern the given initial state and circuit. They extend to a known background oracle, including coherent queries to it. The only unknown entries charged are the sparse differences. Our worst-case bounds count the **total** possible nonzero entries. A different sparse-oracle simulation theorem allows many rows each containing a random marked position and gives an average-case guarantee. [Aaronson, Ingram and Kretschmer, sparse oracle theorem](https://arxiv.org/abs/2111.10409)

## A restart rule that charges each detected one once

For a fixed reference \(D\), assign a nonnegative weight \(w_x\) to each address that has not yet been read. Order those addresses by decreasing weight, with deterministic tie-breaking. Scan in this order. Restart as soon as a prefix of length \(k\) has revealed \(h>0\) new ones with \(k\le Lh\). Add all of those ones to \(D\). Previously read zeros may be omitted on every later pass.

If no restart occurs by \(L(s-|D|)\) reads, or the unread list ends, return the reference from the beginning of this pass. In the original sorted list of that pass every prefix of length \(k\) contains at most \(k/L\) ones. This follows from the stopping test for the inspected prefixes and the remaining sparsity bound for larger ones. If \(B\) is the true support outside the returned reference, summation by parts gives
\[
             \sum_{x\in B} w_x
             =\sum_{k\ge1}(w_k-w_{k+1})\,|B\cap[k]|
             \le \frac1L\sum_k w_k .
\]
The formula includes ones seen during a final pass which fell below the restart rule. Each restarted prefix costs at most \(L\) reads per new one, and different restarts find disjoint sets of new ones. The final scan costs at most \(Ls\). There are at most \(2Ls\) reads in total, with each address read at most once.

## The state and a fixed measurement

Purify the initial state and defer measurements. Write \(v\) for the final reference state, \(u\) for the true final state, and \(f_j\) for the reference state before the \(j\)-th query. Let \(P_x\) project onto the query address \(x\), including the tag for the unknown oracle if present. With \(P_B=\sum_{x\in B}P_x\), define
\[
       A=\sum_j\|P_Bf_j\|^2 .
\]
The usual hybrid with reference prefixes and true suffixes gives \(\|u-v\|\le2\sqrt{qA}\). It also bounds the difference of the two prequery states at every intermediate time by \(2\sqrt{qA}\). The sum of all forward weights \(w_x=\sum_j\|P_x f_j\|^2\) is at most \(q\). Taking \(L=\lceil4q^2/\epsilon^2\rceil\) in the restart rule bounds the Euclidean state error, and hence trace distance, by \(\epsilon\). [Bennett, Bernstein, Brassard and Vazirani, hybrid method](https://arxiv.org/abs/quant-ph/9701001)

For the stronger measurement bound let \(E_t\) be the effects of the specified measurement, with \(\sum_tE_t=I\). They may be the output-string projectors of an ordinary circuit. Let \(V_j\) be the reference suffix starting just **after** query \(j\), set \(g_{jt}=V_j^\dagger E_t v\), and put
\[
 B_t=\sum_j\|P_Bg_{jt}\|^2,\qquad B_*=\sum_t B_t .
\]
Use address weights from all \(f_j\) and all \(g_{jt}\) together. Their total is at most \(2q\) since \(\sum_t E_t^2\preceq I\).

Here the direction of the second telescope matters. With the **true** prequery state \(f'_j\), the exact difference is \(u-v=\sum_j V_j(O-O_D)f'_j\), where the difference of the two query unitaries has norm at most two and is supported at the addresses \(B\) on both sides. Thus
\[
\begin{aligned}
 |\langle E_t v,u-v\rangle|
 &\le 2\sum_j\|P_B g_{jt}\|\big(\|P_Bf_j\|+\|f'_j-f_j\|\big)\\
 &\le (2+4q)\sqrt{A B_t}.
\end{aligned}
\]
Write \(\Delta=u-v\). Each probability difference is \(2\operatorname{Re}\langle E_t v,\Delta\rangle+\langle\Delta,E_t\Delta\rangle\). The second terms are nonnegative and sum to \(\|\Delta\|^2\). Taking the Euclidean norm over all outcomes gives
\[
       \|p_O-p_D\|_2\le (4+8q)\sqrt{AB_*}+4qA
                         \le (2+8q)(A+B_*).
\]
The prefix inequality bounds \(A+B_*\) by \(2q/L\). For \(q\ge1\), use \(L=\lceil20q^2/\epsilon\rceil\). Zero queries or zero sparsity give an immediate exact simulation. This argument allows any finite output alphabet. [Exact forward, adjoint and prefix computations](../experiments/sparse_oracle_state_and_probability_proxies.py)

## Matching lower bounds

Take \(q\ge1,s\ge1,\ 0<\epsilon\le1/64\). Start in the uniform address state and make \(q\) usual Grover iterations. Compare a blank table with \(s\) marked positions. Their two real final states have inner product \(\cos(2q\alpha)\) with \(\alpha=\arcsin\sqrt{s/N}\). For the state lower bound take \(N\) to be the largest power of two at most \(sq^2/(4\epsilon^2)\). Then \(4\epsilon\le2q\alpha\le4\sqrt8\,\epsilon<\pi/2\), and \(\sin(2q\alpha)>2\epsilon\). Any putative deterministic simulator making at most \(N-s\) reads on the blank table leaves \(s\) possible unseen marks. Its answer on the two tables would be the same, incompatible with their trace distance. This lower bound allows any classical description of a proxy that needs no further unknown-oracle calls.

For the one-bit lower bound take the largest power of two at most \(sq^2/(4\epsilon)\), and measure the projection off the uniform state. The blank probability is zero and the marked probability is \(\sin^2(2q\alpha)\). The preceding angle bounds hold with \(\sqrt\epsilon\) in place of \(\epsilon\), and \(4\sqrt8\sqrt\epsilon<\pi/2\) for the specified range. Thus the two probabilities differ by more than \(2\epsilon\). Again at least \(N-s+1\) reads are required on blank. These examples prove the claimed worst-case rates as the address space varies. [Grover's search iterate](https://arxiv.org/abs/quant-ph/9605043)

The larger state price also occurs for a **specified measurement with many classical outputs**. Given possible real final states \(u,v\), use one control branch to prepare a uniform reference, and use the other to run the circuit. On the second branch apply a diagonal random sign matrix \(D_\sigma\) followed by the normalized Walsh matrix \(H\). Report the sign seed, the measured address, and the control measured in the \(X\) basis. Each controlled Boolean phase query in the Grover branch uses one ordinary bit-oracle call by placing its response qubit in \(|+\rangle\) or \(|-\rangle\) according to the control. For a fixed seed and address \(j\) the two control probabilities on input state \(u\) are
\[
             \frac14\big(N^{-1/2}\pm (HD_\sigma u)_j\big)^2 .
\]
Subtract the two signs before taking absolute values. The total variation between the output laws for \(u,v\) is at least \(\mathbb E_\sigma\|HD_\sigma(u-v)\|_1/(2\sqrt N)\).

Four-wise independent signs suffice. For any real vector \(d\), the signed sum \(X=\sum_i\sigma_i d_i\) has \(\mathbb E X^2=\|d\|_2^2\) and \(\mathbb E X^4\le3\|d\|_2^4\). Hölder gives \(\mathbb E|X|\ge\|d\|_2/\sqrt3\). Each Walsh row merely flips some fixed signs, giving total variation at least \(\|u-v\|_2/(2\sqrt3)\). The signs can be generated by a uniform random multilinear Boolean polynomial of degree at most three on the address bits, with polynomial seed length and evaluation cost. On any four distinct addresses, products of at most three separating literals interpolate their four point indicators, proving joint uniformity of the four evaluations.

For this last measurement take the largest power of two at most \(sq^2/(64\epsilon^2)\), with \(\epsilon\le1/128\). The Grover angle lies between \(16\epsilon\) and \(4\sqrt{128}\,\epsilon<\pi/2\). The norm of the state difference is at least \(\sin(2q\alpha)\ge(2/\pi)16\epsilon>4\sqrt3\,\epsilon\). Consequently the measured laws have total variation greater than \(2\epsilon\), and the same blank-transcript argument applies. The upper bound follows from the full-state guarantee by data processing. This lower bound concerns production of a deterministic distribution description or an oracle-free sampler description with the stated accuracy.

**A probability floor.** Suppose a specified event has probability at least \(\eta>0\) and the requested error is at most \(\rho\) times its true probability. The scalar upper bound at absolute tolerance \(\rho\eta\) costs \(O(sq^2/(\rho\eta))\) reads. This dependence is necessary in the worst case even with the floor guaranteed on every oracle. In the one-bit Grover example, accept unconditionally with probability \(\eta\), and otherwise measure off the uniform state. Take \(0<\rho,\eta\le1/8\). In the preceding one-bit construction substitute \(\epsilon=\rho\eta\). Its angle bound gives \(\sin^2(2q\alpha)\ge(64/\pi^2)\rho\eta\), so the marked probability exceeds \(\eta(1+\rho)/(1-\rho)\). The two relative accuracy intervals are disjoint. The blank-transcript lower bound again costs \(\Omega(sq^2/(\rho\eta))\). This exhibits the exponential price associated with an exponentially small allowed floor even when the sparse oracle supports deterministic intensive estimates.

## Reproduction

    python3 -B experiments/check_sparse_oracle_state_and_probability_proxies.py

The checker evaluates rational forward states, reference adjoints, prefix restarts and the two types of error. It includes exact Grover overlap polynomials, a four-wise-independent sign measurement, and final passes with unseen positive addresses. [Finite controls](../experiments/check_sparse_oracle_state_and_probability_proxies.py)
