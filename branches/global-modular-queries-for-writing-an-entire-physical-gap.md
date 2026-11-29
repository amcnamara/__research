# How many modular queries does it take to write a physical gap?

With a bounded number of private raw-bit reads per emitted row, a constant-error compiler for every NP verifier needs \(\Omega(n)\) global modular queries on \(n\) input bits. The modulus and query degree may be any fixed constants. The queries may be adaptive. Conversely, \(O(n)\) nonadaptive linear queries suffice for the complete original numbered Gibbs reduction, with bounded lookup at each emitted bit. For the parity language over a fixed odd prime, allowing query degrees to grow changes the answer. The optimal total degree is \(\Theta(n)\) for perfect correctness on one side and \(\Theta(\sqrt n)\) for two-sided constant error.

These statements concern the resources used to *write* an instance. The input to a Gibbs estimator is the resulting full numbered clause list. The lower bound leaves general estimators on that input open. [Parent reduction and prime-power estimator lower bounds](a-modular-reduction-to-the-numbered-physical-energy.md) · [Odd residue measurements of received inputs](odd-residue-sums-on-the-complete-physical-gap-pair.md)

## A coupling for adaptive queries and private row reads

At input length \(n\) let the two allowed output sets consist of aligned lists of \(M\) rows. Assume any two outputs on opposite sides differ in at least \(\gamma M\) row positions. This holds with \(\gamma=3/32\) for perfect versus \(3/32\)-far proper clause lists. Changing a row changes the loss on any full assignment by at most one, using the union of all variable names. It also holds with \(\gamma=3\cdot2^{-27}\) for the two legal physical classes at a common total row count and common threshold \(\tau\). The means lie below \(\tau-2^{-26}\) and above \(\tau+2^{-26}\), and each exceeds its own minimum loss fraction by an amount in \([0,2^{-27})\). These hypotheses use the original positive temperature. [Microscopic mean and native minimum](the-unconditioned-energy-of-an-unordered-robust-reprint.md#relating-the-gibbs-mean-to-the-minimum-of-the-received-clauses)

Fix coprime integers \(m,q>1\). The compiler has a shared random tape independent of \(x\). On each path it receives at most \(t\) exact residues modulo \(m\) of polynomials in the raw input bits, of degree at most \(d\) each. Their choice may depend arbitrarily on the tape and preceding answers. A complete output row is then an arbitrary function of the tape, the transcript, and at most \(k\) private adaptive raw-bit reads. Inter-row sharing occurs through the tape and transcript. For a budget per binary output field one can sum the budgets over the fields of a row. The argument allows arbitrary computation, output alphabet and output length.

Suppose the compiler succeeds with probability at least \(1-\epsilon\) on every input, with \(\epsilon<1/2\). Use the language \(|x|\equiv0\bmod q\). It is enough to test the uniform laws on the weight classes 0 and 1. Write \(\Delta=(1-2\epsilon)\gamma\). Fix a tape and hide a uniformly chosen set \(I\) of \(h\) coordinates. Couple the joint laws of the visible exterior \(x_{\bar I}\) and full transcript on the two classes to agree with maximum probability. Given this pair of observations, draw each hidden part from its own conditional law. For each \(I\) the two resulting word marginals are the exact promised input laws. Write \(\delta_h\) for a uniform upper bound on the probability the observations differ.

The set of raw coordinates read by any row on the first word is determined by that word and tape. The first word has the same marginal for every \(I\), so the probability this set meets \(I\) is at most \(kh/n\). If the observations agree and the first read path misses \(I\), induction on its decisions gives equality of the two complete rows. Average over tapes, pairs of inputs and rows. Each input still has its proper marginal independently of the tape. Both outputs succeed with probability at least \(1-2\epsilon\), which gives
\[
                      \Delta\ \le\ \delta_h + kh/n.                 \tag{1}
\]
The coupling keeps the exterior as part of the observation. For \(q>2\), the two classes can give different exterior marginals.

To bound \(\delta_h\), compare each conditioned observation with that of an entirely fair input. For a particular exterior \(z\) and padded transcript leaf \(a\), the indicator of that leaf is a product of \(t\) residue indicators. Along the specified leaf all queried polynomials are fixed. Expanding the indicators by characters of \(\mathbb Z_m^t\) gives a normalized sum of \(m^t\) phases of degree at most \(d\). Setting \(x_{\bar I}=z\) preserves this degree. For each nonzero weight frequency \(b\bmod q\), the normalized exponential sum on the \(h\) remaining bits satisfies
\[
 \left|\mathbb E_u e_m(P(u))e_q(b|u|)\right|
 \ \le\ \exp\!\left[-\frac{c_q h}{(m 2^{m-1})^d}\right],
 \qquad e_j(s)=\exp(2\pi i s/j).
\]
This is the coprime-modulus correlation estimate, including a constant phase by the elementary product formula. It allows composite \(m\) and every nonzero \(b\bmod q\). [Chattopadhyay, 2006, Lemma 3 and equations (10)–(11)](https://eccc.weizmann.ac.il/report/2006/107/download/)

Let \(F\) denote the fair law. For each class \(v\), the joint mass \(F(z,a,|x|\equiv v)\) differs from \(F(z,a)/q\) by at most \(2^{-(n-h)}\exp[-c_q h/(m2^{m-1})^d]\). The uniform summation in the leaf expansion introduces no factor here. Sum absolute differences over all exteriors and at most \(m^t\) leaves. Since \(F(|x|\equiv v)=1/q+O_q(\cos(\pi/q)^n)\), normalizing to each of the two classes and applying the triangle inequality gives
\[
             \delta_h \le C_q m^t \exp[-c_q h/(m2^{m-1})^d]          \tag{2}
\]
for sufficiently large \(n\), after decreasing \(c_q\) if needed. For odd \(m\), linear queries and \(q=2\), a direct bound is \(m^t\cos(\pi/(2m))^h\). The nontrivial weight character is parity and each free coordinate contributes a factor of absolute value \(|1-e_m(a_i)|/2\). The exterior is uniform on both classes in this case.

For fixed \(m,q,d,\epsilon,\gamma\), take \(h=\lceil C(t+1)\rceil\) large enough for the right-hand side of (2) to be at most \(\Delta/2\). If \(h>n\), then \(t+1=\Omega(n)\). Otherwise (1) gives
\[
                           (k+1)(t+1)=\Omega(n).                    \tag{3}
\]
For example, residue queries modulo six of arbitrary fixed degree obey (3) when writing a robust gap for weight zero versus weight one modulo five. The class of permitted output processors already contains every deterministic function of all global answers.

## Linear many nonadaptive modular measurements suffice for all NP

Fix a prime \(p\). Let \(j\ge1\) be least with \(Q=p^j\ge2\lceil n/j\rceil\). In a polynomial basis of \(\mathbb F_Q\), pack successive groups of \(j\) input bits as the coefficients of one field symbol, padding the last group with zeros. Interpret the resulting \(\lceil n/j\rceil\) symbols as the coefficients of a polynomial. Distinct messages have different evaluations at at least \(Q/2\) points. Minimality gives \(Qj=O_p(n)\). Indeed for \(j>1\), \(p^{j-1}<2\lceil n/(j-1)\rceil\) and \(j=O_p(n)\).

For each evaluation symbol use the same collection of at most \(L=16(j+1)\lceil\log_2 p\rceil\) linear functionals to \(\mathbb F_p\). If \(Q\le L\), use every functional. Otherwise start with weight one for each nonzero symbol difference. Repeatedly choose a functional minimizing the total weight of its kernel and double the weights in that kernel. Of all \(Q\) functionals exactly \(Q/p\) vanish on any fixed nonzero difference, so each step multiplies total weight by at most \(1+1/p\). After \(L\) steps every difference has zero count \(s\) satisfying
\[
             2^s \le (Q-1)(1+1/p)^L,\qquad
             s/L < 1/16+\log_2(3/2)<3/4.
\]
The complete set in the \(Q\le L\) case has zero fraction \(1/p\). The one-hot encodings of the functionals' residues therefore differ on at least a \(1/(4p)\) fraction of their binary positions for any two distinct messages. Each scalar residue is one linear form in the \(n\) original bits. There are \(O_p(n)\) such forms. Trial division for an irreducible modulus and enumeration of all inner functionals take polynomial time in \(n\), including weight bit lengths. A query modulo any fixed \(m\) divisible by \(p\) can return the residue using coefficients scaled by \(m/p\).

Use this binary encoding at proximity less than \(1/(4p)\) in the parent proof. Its exposed circuit checks membership in the encoded YES language using the hidden message and verifier witness. All tape expansions, gap amplification, fixed signed multiplicities, and full compact numbering then apply at the new fixed proximity. Each output bit evaluates a bounded Boolean function of the resulting residue tests and, for a marker, its named raw bit. Alternatively include the \(n\) singleton residues to supply every marker with the same global batch. Both original printers retain the registered \(2^{-26}\) margins at their respective fixed thresholds. Thus the linear budget at bounded \(k\) is attained with polynomial-time construction, one nonadaptive layer, and bounded per-bit lookup. The lower for an all-NP construction follows by including the fixed coprime language in (3). [Number-preserving physical reduction](a-modular-reduction-to-the-numbered-physical-energy.md)

## Growing total degree over an odd prime

Take \(q=2\) and \(m=p\) an odd prime. Let \(T\) be the maximum sum of query degrees on any path. For a fixed exterior every event depending only on the global transcript has an indicator polynomial of degree at most \(D=(p-1)T\) over \(\mathbb F_p\). Each leaf has indicator \(\prod_i(1-(P_i-a_i)^{p-1})\), and a sum over disjoint leaves represents any event. This bound prices the degrees on each actual branch.

On a fair \(h\)-cube, a degree-\(D\) polynomial can agree with \((-1)^{|u|}\) on a set of size at most \(\sum_{j\le \lfloor h/2\rfloor+D}\binom hj\). To see this, functions on the agreement set are spanned by restrictions of all parity characters. Replace a character of weight greater than \(h/2\) by the approximating polynomial times the complementary character. After multilinearization all spanning functions have degree at most \(\lfloor h/2\rfloor+D\). Dimension and the central binomial coefficient give the claimed bound and agreement probability at most \(1/2+O((D+1)/\sqrt h)\). Apply this to the best transcript-based classifier, relabeling its two field values to signs. The TV distance of the two equally likely classes' transcripts equals twice the optimal advantage. Their exterior marginals coincide for \(h\ge1\). Hence \(\delta_h=O((D+1)/\sqrt h)\). Taking \(h=\lceil C(T+1)^2\rceil\) in (1), with the same \(h>n\) alternative, proves
\[
                    (k+1)(T+1)^2=\Omega_{p,\epsilon,\gamma}(n).    \tag{4}
\]
The dimension estimate applies without a circuit size bound. [Smolensky's dimension argument](https://people.cs.umass.edu/~immerman/cs601/Smolensky.pdf)

Now require success with probability one on all inputs of one parity and positive probability on each input of the other. Since the cube is finite, almost every tape is correct on the entire protected side at once. Choose a successful opposite-side word \(y\) and a tape with both properties. For each row record its at most \(k\) raw probes on \(y\). Choose \(h=2D+1\) coordinates of least total incidence in these paths, assuming \(h\le n\). They meet at most \(khM/n\) paths. Restrict the input to that subcube through \(y\). Its transcript-leaf indicator is nonzero at \(y\) and has degree at most \(D\). If supported entirely on one parity, multiplying by the full parity character scales it by a sign. Its character support before multiplication has weights at most \(D\). After multiplication the weights are at least \(h-D>D\). Uniqueness of the character expansion holds in odd characteristic. This contradiction supplies an opposite-parity word with exactly the same transcript in the chosen cube. Every row whose path missed the cube agrees, yet the two outputs are on opposite sides. Thus \(kh/n\ge\gamma\). If \(h>n\), the degree bound alone pays. In both cases
\[
                         (k+1)(T+1)=\Omega_{p,\gamma}(n).           \tag{5}
\]

In particular, among \(h>2(p-1)r\) columns of \(\mathbb F_p^r\) some odd-cardinality subset sums to zero. Apply the leaf proof to the \(r\) linear forms, at the all-zero word. Equality is achievable with \(p-1\) copies of each of \(e_i,-e_i\) for every basis coordinate. In a zero sum the two counts at each coordinate must agree as integers, so its cardinality is even.

## Matching parity controls and their evaluation cost

For one exact global query, partition the input sites into two halves and return the difference of their parity characters in \(\mathbb F_p\). Its degree is at most \(\lceil n/2\rceil\), and its value vanishes exactly at even weight. This attains order \(n\) in (5) with no private probes.

For two-sided correctness first mask the bits by an independent fair word \(R\). For every fixed input, \(W=|x\oplus R|\) has the fair binomial law. Let \(P=p^a\) be the least power with \((P-1)^2\ge4n\). In each residue class modulo \(P\) pick the representative in the interval of length \(P\) starting at \(\lfloor(n-P+1)/2\rfloor\). Let \(H(r)\) be the parity of that representative. The probability \(W\) lies outside the interval is at most \(n/(P-1)^2\le1/4\) by Chebyshev's inequality. Correct the answer by the known mask parity.

The entire test uses one residue of degree at most \(P-1=O_p(\sqrt n)\). On \(0,\ldots,P-1\) the Newton basis \(\binom wj\) is unit triangular over \(\mathbb F_p\), so forward differences give coefficients for \(H\). For \(j<P\), \(\binom wj\bmod p\) depends only on \(w\bmod P\) by \((1+z)^P=1+z^P\) over \(\mathbb F_p\). The \(j\)-th elementary symmetric polynomial of the masked bits evaluates to \(\binom Wj\), and each masked bit is affine in the original bit. Dynamic programming evaluates a supplied query in \(O(nP)\) field operations. Pricing it as one nonlinear query measures oracle access. Preparing the coefficients and performing the full computation require polynomial work. Independent repetitions and majority achieve every fixed positive error below \(1/2\) at the same asymptotic total degree. [Probabilistic polynomials for symmetric functions, Alman and Williams, 2015](https://arxiv.org/abs/1507.05106)

To turn either answer into a full physical output, use a fixed three-row connected header \((v,j,k)\) for \(v=1,2,3\) and fresh \(j,k\). Append two packets on the same three sites, each consisting of \(B=\max(n,2)\) repeats of the four clauses enforcing one parity. Select equal versus opposite right-hand sides. The minimum old loss is respectively zero or \(B\) of \(8B+3\) rows. All signed multiplicities within each packet agree between the choices. The two indexed physical prints have the same size and public threshold for a given printer, and are constructible in polynomial time from that one answer. Their thresholds and margins follow from the full parent reduction's calibration for perfect and \(3/32\)-far inputs. This gives the matching high-degree construction specifically for the parity language. General polynomial-time computation can read all \(n\) bits, and none of these encoding bounds yields a separation of NP from P or BQP.

## Reproduction

The checker exhausts 989 reachable states for four sharp zero-fiber lengths, and compares 394,020 distinct input pairs across nine linear codes. A forced greedy inner code on 243 symbols has at most 66 zeros in 192 rows on every nonzero symbol. Eight rational couplings account for 48,926 pairs of full words, including adaptive quadratic residues modulo six and unequal exterior marginals on weight classes modulo five. Across 6,138 half-parity evaluations the exact query separates both sides. All 512 events of a two-query adaptive transcript have ternary degree at most six, and some reach six. Four masked tests sum the exact binomial error masses. At \(p=3,n=1600\), the one degree-80 query errs with probability \(0.042834\) to six decimals. On the \(B=64\) templates the two full printers have 651,384,448 and 857,084,800 rows. The checker verifies the mean margins from the exact old minima and reads all 1,807 designated gate signs in each template of each printer. Exactly 256 signs differ per pair.

    python3.13 -B experiments/check_modular_queries_writing_robust_clause_lists.py
    python3.13 -B experiments/check_coded_inputs_for_the_physical_gap.py
