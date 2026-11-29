# A noisy cold SAT parity against adaptive polynomial sign queries

The genuine withheld SAT decision survives fresh independent noise in every exposed sign. With flip rate \(q=1/1025\) and matched Gibbs row weight \(w=1/1024\), the clean withheld sign has expected score above **0.01899 on good YES** and below **0.00703 on good NO**. The predictor sees the fresh unsigned address, the earlier scopes and their noisy signs in a private uniform site gauge. Its required mean Bernoulli accuracy remains \(0.002\).

On the expanding reduction, any adaptive classical device reading those signs only through arbitrary degree-\(k\) polynomials over \(\mathbb F_2\) needs
\[
        b\ \ge\ \frac{(d-1)\log(1/(1-2q))}{k\,2^{k-1}\log 2}-O(1)
\]
answer bits for constant correlation. Here \(d=\Omega_D(N^{4/5})\) is the minimum nonzero dependency size. Even the coefficients of each query may be tailored to the particular address, the unmasked source and all earlier answers. A coherent device using a fixed dictionary of \(S\) such phase questions instead needs \(t\log S\ge(d-1)\log(1/(1-2q))/(k2^{k-1})-O(1)\). These are restricted access costs for a decision-relevant observable. Reading all noisy signs has polynomial cost, and computing the unrestricted response from them is open. [Original withheld transfer](one-withheld-cold-parity-on-a-stream-of-signed-sat-equations.md) · [Shorter marked-only hypothesis and physical controls](quadratic-sign-queries-on-a-noisy-frustrated-plane.md)

## The capacity margin of the actual stream

Use the original online degree-128 cap on \(M=\lceil26N/25\rceil\) raw positions drawn without replacement from \(P=59522N\). It pays an expected skipped fraction below \(10^{-9}\). A good YES input has a fixed word \(x_*\) missing at most \(\epsilon_0=30\cdot2^{-50}\) of the full row targets. Write \(B_i\) for a row on the named high sites and \(h_i\) for its original sign. Draw a uniform \(g\in\mathbb F_2^N\) and independently flip earlier labels with probability \(0<q<1/2\). At a uniformly random position give the predictor
\[
        (B_j,\ h_j+B_jg+e_j)_{j\ {\rm earlier,\ accepted}},
                        \qquad B_i .
\]
It draws the unsigned \(B_ix\) bit under weights \(w^{\#\text{earlier misses}}\), where \(w=q/(1-q)\). Score against the **clean** withheld bit \(h_i+B_ig\), reporting zero on a skip. The caller can implement this using the original signs and undo the marked gauge when scoring. The predictor receives neither the site gauge nor the added flip locations.

For the analysis also flip every prospective current sign independently. Put \(\rho=1-2q=(1-w)/(1+w)\). At an accepted position let \(s'_i\) be the prior signed agreement with this noisy target. The partition increment is \(((1+w)/2)(1+\rho s'_i)\). The final partition sum is at least the weight of \(x_*+g\). Its expected number of misses on retained rows is at most \(M(q+\epsilon_0)\), since this bounds its raw sampled loss before pruning. Taking expectations of the telescope and using \(\log(1+\rho s)\le\rho s\) gives
\[
  \rho\,\mathbb E S_{\rm noisy}
     \ \ge\ (1-10^{-9})\log\frac{2}{1+w}
         -\frac{25}{26}\log2 -(q+\epsilon_0)\log(1/w).
\]
The expected noisy score is \(\rho\) times the expected clean score: the fresh flip is independent of both the skip and the prior. Thus, for entropy \(H(q)=-q\log q-(1-q)\log(1-q)\),
\[
 \mathbb E S_{\rm clean}\ge
 \frac{(\log 2)/26-H(q)-10^{-9}\log[2/(1+w)]-\epsilon_0\log(1/w)}
      {(1-2q)^2}.                                                     \tag{1}
\]
This argument uses expectations directly. No all-correct prior or independently generated original SAT errors are assumed. The matched weight is the binary-channel likelihood under a putative latent word. The honest word of the actual YES source can already have genuine errors.

On good NO and any fixed gauge, every word has signed full agreement below \(0.007\). After \(j<M\) raw positions, every remaining-population mean is at most \((0.007P+j)/(P-j)\). The prior was formed before drawing the next position; earlier independent noise does not affect this bound. Including expected skips, the clean score is below \(0.00703\). At \(q=1/1025\), (1) is above \(0.01899\). An average Bernoulli error \(0.002\) changes a score by at most \(0.004\), so threshold \(0.013\) distinguishes good prints. Repeat on one good print and amplify across independent reductions. SAT self-reduction and original verification yield SAT in RP for a uniform classical predictor, and SAT in BQP for a uniform quantum predictor. A consequence for \(P=NP\) from the latter uses both that predictor and the external premise \(P=\mathrm{BQP}\).

A second matched choice gives direct word recovery. At \(q=1/2049\), \(w=1/2048\), (1) exceeds \(0.02249\). A site word from the random noisy prefix, drawn before the next address, can be translated by the private \(g\). Replacing the remaining-pool signed agreement by the full-pool mean costs at most \(2M/P\), and replacing skipped trials by ordinary draws costs at most \(10^{-9}\). The expected full score exceeds \(0.02245\). It therefore exceeds \(0.02\) with probability at least \(0.00245/0.98\). The actual all-odd exterior, optimal pivots and native fill then pass the original verifier on the good event. This statement is for a supplied site sample. The decision experiment only needs a bit. [Native threshold on the actual sampled image](near-square-noisy-parity-subsystems-on-the-complete-signed-sat-lift.md)

## Split the real noise into independent small-bias factors

Fix every scope, accepted position, base sign and the unsigned mark. Write \(Y=h+Ag+e\) for training labels and \(Z=h_i+B_i g\) for the hidden clean bit. All bounds below also allow the device to know these fixed base data, including the ungauged signs. Any independent random seed can be fixed first.

For every nonzero character \((T,c)\) on \((Y,Z)\), its mean vanishes unless \(A^\top T=cB_i^\top\). In the latter case the selected training rows together with the mark when \(c=1\) form a nonzero dependency; consequently \(|T|\ge d-1\). Its absolute mean is \(\rho^{|T|}\). For any integer \(k\ge1\), split \(g\) into a sum of \(k\) independent uniform gauges in distribution. Split the independent bit noise into \(k\) independent binary-channel noises of flip probability \((1-\rho^{1/k})/2\). Their XOR has exactly the original product noise law. Add the fixed base translation in the first summand. Each joint sign-and-mark summand fools nonconstant binary characters to error \(\rho^{(d-1)/k}\). The irrational intermediate probabilities, if any, describe an identity of laws; the physical experiment draws the original rational flips.

Viola's published Theorem 2 states that the sum of \(k\) independent distributions each fooling binary degree-one polynomial signs to error \(\delta\) fools all degree-\(k\) polynomial signs to error at most \(16\delta^{1/2^{k-1}}\) relative to uniform. Apply it to the joint noisy labels and the clean mark. Under independent uniform input the mean of \((-1)^{P(Y)+Z}\) is zero. Hence for every binary polynomial \(P\) of degree at most \(k\),
\[
    |\mathbb E(-1)^{P(Y)+Z}|
       \le \varepsilon_k=16\rho^{(d-1)/(k\,2^{k-1})}.                \tag{2}
\]
In particular the same proof permits slowly growing degrees whenever the explicit error tends to zero. The project previously used small-bias sums to derandomize polynomial evaluations on succinct extension-field lines. Here the summands are an exact factorization of the specified noisy physical law, with one clean marked coordinate shared through the gauges. [Viola, Theorem 2, author manuscript of April 15, 2009](https://www.khoury.northeastern.edu/home/viola/papers/d.pdf) · [Published article](https://doi.org/10.1007/s00037-009-0273-5) · [Earlier field-line application](artin-schreier-interfaces.md)

## Adaptive responses and coherent dictionaries

On any branch of a classical \(b\)-answer transcript, the questions \(P_j\) and their desired bit values \(a_j\) are fixed. Its indicator is the product of \((1+(-1)^{P_j(Y)+a_j})/2\). Expanding the product gives a linear combination of degree-\(k\) signs with total absolute coefficients at most one. Equation (2) bounds its signed correlation with the clean mark by \(\varepsilon_k\). At most \(2^b\) leaves give total correlation bounded by \(2^b\varepsilon_k\), including arbitrary bounded leaf outputs. For \(b\) nonadaptive questions, the Walsh expansion of the bounded final function of their answers has coefficient one-norm at most \(2^{b/2}\) by Parseval, improving this multiplier. Counts of signed labels with arbitrary integer weights modulo four cost at most two binary quadratic questions: the low bit is linear, and the carry into the second bit is quadratic. The fresh address may be known before all questions. A separate one-way lower bound prices information retained before an address is disclosed, with unrestricted sign processing. [Pre-address memory result](memory-before-the-address-of-a-cold-sat-parity.md)

For coherent access take a public dictionary of \(S\) phase labels \((-1)^{P_j(Y)}\). Allow arbitrary intervening unitaries and independent ancillary registers. A \(t\)-query final state is a sum of signed path vectors over \(S^t\) address sequences. Construct each unsigned vector by inserting the corresponding address projectors in the unitary computation. The sum of their squared norms is one, by repeated orthogonal resolution and unitary invariance. Their total norm is at most \(S^{t/2}\). In the expectation of any observable of norm at most one, each pair of paths gives a phase of degree at most \(k\); its coefficient magnitude is at most the product of the path norms. Equation (2) therefore gives total signed correlation at most \(S^t\varepsilon_k\). A constant phase address implements controlled queries; a bit oracle in its answer Hadamard basis has at most one such additional phase class. Measurements and classical controls are covered by purification when all their choices lie in the stated fixed dictionary. For polynomial \(S\) and fixed \(k,q\), constant correlation needs \(\Omega(d/\log N)\) coherent queries.

With a dictionary containing all \(2^m\) linear forms on \(m\) earlier labels, one Bernstein–Vazirani phase query recovers all of \(Y\). The Hadamard transform of \(a\mapsto(-1)^{a\cdot Y}\) is concentrated at \(Y\). Dictionaries containing all parities on each disjoint block of \(j\) labels recover the full vector in \(\lceil m/j\rceil\) queries using at most \(2^j\lceil m/j\rceil\) addresses. The remaining Gibbs computation still depends on the recovered input. The model counts oracle accesses, and signing, evaluating, or supplying a large dictionary has its own physical cost. [Bernstein and Vazirani, SIAM Journal on Computing, 1997](https://doi.org/10.1137/S0097539796300921)

The small exact checks reproduce the XOR noise convolution, the unequal finite adaptive and coherent signed moments, and the full linear phase readout. Lean 4.19.0 checks **convolutionCharacter** with **propext** and **Quot.sound**. The physical entropy margin, Viola application and coherent path bound are paper proofs. [Executable checks](../experiments/check_quadratic_sign_questions_on_noisy_cold_prefixes.py) · [Noise and pivot declarations](../lean/NoisyGaugedParityQueries.lean)
