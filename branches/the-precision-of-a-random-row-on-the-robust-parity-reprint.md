# A random parity row separates the SAT promises on the unconditioned reprint

At the fixed penalty \(t=2^{-256}\), the mean error of a uniformly chosen signed parity row in the side-thirteen reprint decides the original gap promise to additive accuracy \(2^{-22}\). This holds for either native printer, with every private variable free. Every one- or two-bit marginal inside any such row is exactly uniform. A deterministic integer computed from the total clause count and printer type nevertheless estimates the full log partition within \(0.53\) bits per reprinted ordinary clause, even after any uniform repetition of the parity checks.

## Input and probability space

Start with a nonempty proper ternary formula with \(m\) clauses on distinct sites within each clause. Let \(V(x)\) count its failed clauses. The input promise is \(\min V=0\) or \(\min V\ge3m/32\). The side-thirteen construction makes \(G\in[2m,5m]\) gates, \(s\) signed parity rows in \(b=s/4\le9980m\) quartets, and \(O=4G\) odd quartets. It satisfies \(s\ge496G\). Every row has one raw site on each of three shores. A raw word \(w\) has \(H(w)\) wrong parity rows. The source maps give \(2V(\mathrm{dec}(w))\le H(w)-O\) and \(H(\mathrm{enc}(x))-O=2V(x)\). [Encoder, decoder and literal counts](exact-matching-repair-loss-on-synchronized-four-row-lifts.md)

Reprint each parity row by its four ordinary clauses and repeat that orbit \(L\ge1\) times. There are \(S_L=4Ls\) reprinted ordinary clauses. Write \(A=h_1^3 h_3\) for the product of reduced tables on a correct parity and \(\rho=h_0 h_2^3/A\) for the wrong-to-correct weight ratio. Both native printers have \(252<\lambda=-\log_2\rho<253\). Summing the named private sites and the common anchor gives the absolute partition
\[
 Z_L=2^{S_L+1} A^{Ls}\sum_w\rho^{L H(w)}.
\]
In particular the marginal on raw words has weights proportional to \(\rho^{L H}\). The signed discrepancy vector of a word is its row parity vector translated by the required right-hand sides. Every realizable such vector has the same number of raw preimages, the kernel size of the unsigned scope matrix \(D\). Define \(\widehat Z_L=\sum_{e\ {\rm realizable}}\rho^{L(|e|-O)}\). [Absolute partition and quartet multiplicities](a-single-native-reprint-of-robust-matching-loss.md) · [Formal fixed-temperature odds and partition checks](the-full-five-row-partition-and-its-quartic-parity-bound.md)

## Decision from three raw sites

Put \(X=H-O\). On YES, a satisfying word supplies a discrepancy vector of excess zero, so \(\widehat Z_L\ge1\). For \(u=2^{242}\) and \(\eta=u\rho^L<2^{-10}\), we have
\[
 \mathbb E[u^X]\le (1+6\eta^2+\eta^4)^{b-O}\,[4(1+\eta^2)]^O.
\]
The numerator sums only realizable vectors. Dropping the constraints between quartets counts even subsets of size \(0,2,4\) at a clean quartet and odd subsets of size \(1,3\) at an odd quartet, with one unavoidable error already subtracted there. The common kernel multiplicity cancels. Using \(\log_2(1+y)\le2y\), both types cost at most \(14/2^{20}\) log bits per quartet beyond the two bits per odd quartet. Jensen's inequality gives
\[
 242\,\mathbb E X\le 2O+14b/2^{20}
 \le (40+139720/2^{20})m<242m/6.
\]
On NO the decoder gives \(X\ge3m/16\) on **every** raw word. Choose a parity row uniformly, independently of the sampled configuration. Its signed failure probability is \(p=\mathbb E H/s\). On either promise compare \(p\) with the public threshold \((O+17m/96)/s\). The margin is at least \(m/(96s)\ge1/3832320>2^{-22}\). Equivalently, one can average a guaranteed additive estimate over the chosen row. A uniform bounded-error algorithm estimating the mean for \(L=1\) puts the complete gap problem in its decision class. A sample of the signed failure bit with mean within \(2^{-22}\) suffices by a constant number of independent repetitions and a threshold test. Failure probabilities in a bounded-error per-row numerical estimator would first have to be reduced enough to control its mean, for example by median amplification and clipping to \([0,1]\).

After summing the private sites, flipping all raw bits on any two shores preserves every parity and \(H\). The four even shore flips act transitively on the four words of either parity on a chosen row. Within a parity class the triple is therefore uniform. Every marginal of one or two bits of that triple is fair and independent of the signing. This covers sites of the same chosen row with no pins. It imposes no constraint on a joint observation drawn from several rows. The signed third-order statistic is the first informative one within this readout.

The complete gap reduction is polynomial at \(L=1\). If a uniform quantum polynomial-time estimator with this guarantee is constructed, SAT is in BQP and the external hypothesis \(P=\mathrm{BQP}\) implies \(P=NP\). The reduction supplies the threshold and the signed rows. Producing their equilibrium mean from the input is the outstanding computational step. A bound on a proposal's reverse moment alone does not give a bound on its mean bias.

## A scalar estimate using only printed size

Let \(\ell=S_L+1+(S_L/4)\log_2 A\). The residual \(\log_2 Z_L-\ell\) is at most the number of raw sites, which is at most \(3s/2\). Indeed each raw site appears in at least two rows of its quartet, and there are \(3s\) incidences. For the opposite bound, a uniform old word has expected loss \(m/8\). Some old word therefore has \(V\le m/8\), and its encoder has \(H\le O+m/4\le33G/8\). Even that single positive term gives
\[
 -\frac{8349}{15872}S_L\le \log_2 Z_L-\ell\le \frac{3}{8L}S_L.
\]
Here \(8349=253\cdot33\) and \(15872=8\cdot496\cdot4\). Taking \(\lfloor\ell\rfloor\) increases the upper error by less than one bit. Since \(S_L\ge3968\), its absolute error is less than \(0.53 S_L\). The floor is computable by integer bit lengths and a comparison of the numerator and denominator of \(2^{S_L+1}A^{S_L/4}\). At fixed printer and temperature these integers have polynomial bit length in the explicit print. Uniform repetitions preserve this estimate at every scale. In particular, an oracle allowed the registered \(9S_L\)-bit error can answer from size alone on this family.

A finer count can retain the difficulty. Write \(v=\min V\), so \(\min X=2v\) by the two source maps. Then
\[
 0\le \log_2\widehat Z_L+2L\lambda v
 \le 20v+2O+14b/2^{20}<43m.
\]
One minimum vector gives the lower bound. For the upper, put \(u'=2^{L\lambda-10}>1\), so \(u'\rho^L=2^{-10}\). Multiply the tilted quartet bound by \((u')^{-2v}\) to bound \(\widehat Z_L\), then use \(v\le m/8\). The relevant scales are the old clause count and the actual precision promised on the much larger printed input.

With the supplied scopes one can additionally remove the exact kernel multiplicity by binary elimination and the known factor \(\rho^{LO}\). The remaining \(\log_2\widehat Z_L\) lies between \(-253Lm/4\) and \(2O+14b\,2^{-504L}\) by the same quartet count, now at \(u=1\). Its interval midpoint has error below \(0.011S_L\), since \(m\le s/992\), \(O\le s/124\) and \(b=s/4\). This second approximation uses the discrepancy matrix and the public baseline. The size-only bound above uses neither.

## Reproduction

On the matched control both formulas have 16 old clauses and the same forbidden-corner histograms before and after reprinting. The old minima are zero and two. Their 56 gates produce 268,640 signed parity rows and 1,074,560 reprinted clauses apiece. At one copy the size-only floors coincide at 6,235,193 bits bare and 7,390,226 bits decorated. The checker verifies the encoding at all 16 old words on each formula. On a two-quartet control it also enumerates all 1,024 raw words and verifies 192 one- and two-site marginals and the signed parity identity using the exact thermal factors.

Run the exact checks with Python 3.13 from the repository root.

~~~sh
python3.13 -B experiments/check_random_row_on_the_robust_parity_reprint.py
python3.13 -B experiments/check_native_reprint_of_robust_matching_losses.py
~~~

[Random-row checker](../experiments/check_random_row_on_the_robust_parity_reprint.py)
