# Certifying one hidden witness after coherent sign reads

On a connected proper source, all but one witness belong to a public code \(H\). The last witness records \(k\) hidden signs in \(k\) named bits. An independent guide reveals it with probability \(e\). For \(M=|H|+1\), put \(p=1/M\). With at most \(b\) coherent indexed sign queries and one classical equality check, an exactly uniform witness costs precisely
\[
  \boxed{\displaystyle \inf_{\cal A}\ \max_J\mathbb E_J T
       =\frac{(p-h)_+}{e},\qquad
       h=2^{-k}\sum_{j=0}^{b}\binom kj .}
\]
The checked rule may report a tag after a positive check or after the guide supplies it. It can generate any common witness directly. Allowing an unambiguous inference after a negative check leaves this price unchanged on the sources here. With no equality check, unambiguous output needs \(p/e\) expected guide draws through \(b=k-1\). Reading all \(k\) signs removes the need for guide draws. On a 671-sign source a single check and 191 coherent reads already give an exact zero-guide sampler. A classical reporter allowed 223 sign reads and the same check needs over \(2^{91}\) expected guide draws. [Source, normalized guide and classical price](one-hidden-witness-on-identical-nonaffine-scopes.md)

## Signed input and query model

Use the registered source for a homogeneous binary parity code. Each new cell contains an active bit, an output and four forced-zero pads. A cycle of equalities forces all active bits to agree. When inactive, the cells admit precisely the public code words extended by zeros. When active, the original variables vanish and the \(k\) outputs equal the tag \(J\). Cell \(i\) has precisely one literal whose sign depends on \(J_i\). The graph, row order, multiplicities and all unsigned scopes agree. Write \(v_J\) for the unique active full raw word. The connected proper source has \(n+6k\) sites when \(H\) occupies \(n\le k\) sites. All claims about validity and checks concern these complete named words.

A sign query is the reversible indexed operation \(\lvert i,z\rangle\mapsto\lvert i,z\oplus J_i\rangle\). All advice and other gates in the raw stage are independent of \(J\). The guide supplies \(v_J\) with probability \(e\) and an independent uniform common word otherwise. The checker compares one **classical** proposed tag to \(J\). Free common draws may be computed with the public basis. Both query budgets are hard per reported witness, even on rare branches. The number \(T\) of independent guide draws can depend on the preceding observations. An implementation that inspects the signed print to perform the equality check pays separately for that access.

## The best checked tag and its circuit

Let \(N=2^k\), let \(B_b=\{S\subseteq[k]:|S|\le b\}\) have size \(V\), and put \(\chi_S(J)=(-1)^{S\cdot J}\). Every individual final basis amplitude \(f(J)\) of a \(b\)-query circuit is in the span of the \(\chi_S\) for \(S\in B_b\). In the answer's character basis a query multiplies by one addressed character or by one. Other operations take linear combinations. Purifying measurements, or fixing a history in unnormalized amplitudes, preserves the degree bound. With counting measure on tags, projection onto this span has diagonal \(V/N=h\), so
\[
                 |f(y)|^2\le h\sum_J|f(J)|^2 .
\]
Sum this inequality for transcripts proposing \(y\), then over \(y\). Under a uniform hidden tag their total correct-check probability is at most \(h\). This is the singleton-target specialization of quantum oracle interrogation. [Van Dam, quantum oracle interrogation](https://arxiv.org/abs/quant-ph/9805006) · [Copeland and Pommersheim, character characterization](https://quantum-journal.org/papers/q-2021-03-07-403/) · [Signed-row formulation](quantum-row-queries-for-switched-source-words.md)

Prepare \(V^{-1/2}\sum_{S\in B_b}\lvert S\rangle\). In query slot \(j\), address the \(j\)-th occupied position of \(S\) using phase kickback, padding shorter lists with the trivial answer character. Erase the computed addresses. A final \(k\)-bit Hadamard transform gives
\[
     \Pr(Y=y\mid J)=
     \frac{\left[\sum_{S\in B_b}\chi_S(y\oplus J)\right]^2}{NV}.
\]
In particular \(Y=J\) with probability exactly \(h\) on **every** print. The superposition can be prepared exactly with finite reversible gates and expected polynomial work. Before any query, prepare a fair superposition of integers of \(\lceil\log_2 V\rceil\) bits, measure the predicate that the rank is below \(V\), and repeat on rejection. Acceptance exceeds one half, including the power-of-two case where it equals one. Reversibly unrank the accepted integer using suffix counts of words of remaining weight at most \(j\), then erase the rank using the inverse ranking map. All counts use \(O(k)\) bits. Computing the sorted addresses and uncomputing them uses polynomially many reversible classical gates and no extra queries. The reference simulator acts on all basis amplitudes at each oracle slot and measures with exact integer masses. [Circuit schedule, unranking and corrected generator](../experiments/coherent_sign_reads_for_a_hidden_witness.py)

To include adaptively stopped guide draws in the lower bound, run the sign circuit with independent common guide words and an independent probability-\(e\) abort flag at each requested draw. Abort at the flag. Until an abort this simulates the original process through its first outlier. Before that event a correct point check still has probability at most \(h\) under the uniform tag. Finite truncation followed by monotone convergence handles unbounded stopping. The expected number of actual outlier arrivals is \(e\,\mathbb E T\), because the decision to make each next draw is past-measurable. Exact support and the required mass \(p\) therefore force \(p\le h+e\,\mathbb E T\) on average, hence the displayed worst-input lower bound.

For attainment if \(h\ge p\), run the circuit and its check with probability \(p/h\). Output the identified witness on success and a fresh uniform common word otherwise. If \(h<p\), always perform the check. On a miss, with probability \((p-h)/(1-h)\) wait for an actual active guide word, and otherwise draw from \(H\). The outer output mass is \(p\) and each common atom receives \((1-p)/|H|=p\). The expected guide price on every tag is the stated lower bound. All these coins have rational biases. The circuit uses no estimate of the guide's rare probability.

## What a negative check can certify

For \(b<k\), write \(P\) for the orthogonal projection on the allowed characters with counting measure. Suppose the checked tag was \(t\) and a negative reply leads to a report \(w\ne t\), possibly after a further measurement of the remaining quantum state. Follow the negative branch on every input, refining its terminal measurement into amplitudes. For each such amplitude the actual negative branch agrees with this degree-\(b\) function at every \(J\ne t\). A common-only guide history multiplies amplitudes by input-independent weights. The sharp posterior fraction of correct mass among these negative reports under a uniform tag is bounded by
\[
    \rho(t,w)=h+\frac{|P_{tw}|^2}{1-h},\qquad
    P_{tw}=2^{-k}[z^b](1-z)^{d-1}(1+z)^{k-d},\quad d=|t\oplus w|\ge1 .
\]
Indeed put \(v_t=P\mathbf e_t\). The denominator for an amplitude \(f\) is \(\sum_{J\ne t}|f(J)|^2=\langle f,(I-v_tv_t^*)f\rangle\). Applying Cauchy–Schwarz in this positive norm gives \(\langle v_w,(I-v_tv_t^*)^{-1}v_w\rangle\) as the maximum fraction. The inverse is \(I+v_tv_t^*/(1-h)\). The attaining vector is \((I-v_tv_t^*)^{-1}v_w\). It can occur up to scalar as a measurement amplitude from the uniform frequency state. The coefficient formula sums character levels through \(b\) by dividing their generating function by \(1-z\). Its maximum absolute value off the diagonal is \(2^{-k}\binom{k-1}b\), attained at \(d=1\) and \(d=k\) by the binomial convolution. Let \(\rho_*\) denote the resulting largest \(\rho\).

An exact inference on a negative reply would require a nonzero amplitude supported on at most \(\{w,t\}\). A function of degree at most \(b\) on \(k\) binary inputs has at least \(2^{k-b}\) nonzero values whenever it is nonzero. To see this, split on the last coordinate. If both restrictions are nonzero use induction on each when \(b<k\). If only one is nonzero, its degree is at most \(b-1\) because their difference has that degree. The endpoint \(b=k\) is immediate. Consequently \(\rho_*<1\) for \(b\le k-2\). At \(b=k-1\) read \(k-1\) individual signs, check one suffix and infer the other after rejection. This identifies every input. Under the positive-check-only convention \(h=1-2^{-k}\) there, already greater than \(p\). With zero checks a conclusive tag amplitude would have singleton support, requiring \(b=k\). Under a rule always demanding a positive check or guide arrival, omitting the check gives price \(p/e\) even if all literal values are known.

## Robustness in the complete physical target

The calibrated balanced source gives equal maximizing fiber size \(F\) to all \(M\) witnesses, maximizing log-weight oscillation at most \(\eta=o(1)\), and total off-maximum weight at most \(e^{-16m}\) times the least maximizing weight. Put \(\zeta=e^{-16m}/(MF)\). The complete law has original outlier probability at least \(p/(e^\eta+\zeta)\) and gives raw nonwitnesses total probability at most \(\zeta\). If the raw reporter can output an unverified word and its subsequent microscopic completion preserves it, then for \(b\le k-2\) and one final classical point check,
\[
    e\,\max_J\mathbb E_J T\ \ge\
      \frac{p}{e^\eta+\zeta}-h-\frac{\rho_*}{1-\rho_*}\zeta .
\]
The first two sources of correct mass are guide arrivals and positive tests. Among no-arrival unverified reports, the negative branch bound charges correct guesses at odds at most \(\rho_* /(1-\rho_*)\) against actual wrong tags. Untested branches obey the smaller posterior cap \(h\). Every wrong tag is a nonwitness. With no point check and \(b<k\) the same result omits the stand-alone \(h\) and uses odds \(h/(1-h)\). Even at \(b=k-1\) these latter odds are at most \(2^k-1\). Thus permitting the true target's tiny nonwitness mass preserves the no-check exponential cost. The bound concerns the raw reporting stage and permits arbitrary conditional filling thereafter. [Named marginal and calibration](rare-witnesses-in-exact-balanced-physical-draws.md)

In the opposite direction, each independent uniform witness drawn by the circuit can feed the exact registered full sampler. It takes a constant expected number of witness calls at fixed retained degree, with the stated hard sign budget per witness call. The full sampler's internal retries have an expected call bound. A single witness call in the guide/fair orientation proposal already gives full reverse moment \(1+o(1)\). [Exact physical completion and fair proposal](completing-uniform-witnesses-on-the-balanced-physical-template.md)

## Growth and tests

On the positive-rate connected parity bases with \(k=n\), the dimension satisfies \(k/7\le d\le2(k+1)/7\). Use \(e=(d+1)p^2\). At \(b=\lfloor k/3\rfloor\), \(h=2^{-k(1-H_2(1/3))+O(\log k)}\), hence \(h>p\) for all sufficiently large sizes. A classical reader's best checked hit is \(2^{b-k}=o(p)\). The coherent sampler costs zero guide calls and the classical price is \((1-o(1))M/(d+1)\). For general \(d/k\to\gamma\in(0,1)\), the first coherent query fraction sufficient for zero guide calls tends to \(H_2^{-1}(1-\gamma)\) on the increasing entropy branch. The classical fraction tends to \(1-\gamma\).

The checker tested 167,424 circuit amplitudes from actual signed cells, 39,014 orthogonal frequency pairs and 3,497,376 literal membership-row evaluations. It verified 1,509 attaining posterior vectors, 4,527 inequalities, 3,008 corrected witness draws and 120 explicit two-suffix identifications. Six growing prints gave first zero-guide budgets \(26,12,24,48,96,191\) at tag lengths \(84,41,83,167,335,671\) and dimensions \(12,8,14,26,50,98\). The first and last classical floors at one-third of the tag length were \(8\) and \(91\) in base-two logarithms. This is a restricted family with a supplied equality oracle and a public common code. A sampler on the general promise-hard source remains open. [Exact reproducer](../experiments/check_coherent_sign_reads_for_a_hidden_witness.py)

    python3 -B experiments/check_coherent_sign_reads_for_a_hidden_witness.py
