# Local detailed balance for one withheld cold SAT parity

On the expanding near-square SAT restriction, every prefix admits a positive moment matrix of index degree \(12b\), with \(b=\Omega_D(P^{4/5})\), that gives a fair bit at **every** unused sixty-site row. It obeys the actual finite-temperature single-site spin-flip and heat-bath equations, and the next-row Bayes update, through the available degrees. The true cold forecast on good YES has average Bernoulli distance **greater than 0.01125** from this feasible choice. The required error for the decision transfer is 0.002. On the same inputs the genuine Gibbs functional is another feasible point. The result bounds what these equations can certify about the marginal. Selecting a better point using the full signed input remains open. [Withheld cold experiment](one-withheld-cold-parity-on-a-stream-of-signed-sat-equations.md)

The old input has \(P=59522N\) ternary-clause stars over \(N\) exterior names. Its decoded row \(B_j\) is a set of sixty distinct names with sign \(\sigma_j=(-1)^{h_j}\). A prefix \(T\) contains the earlier rows accepted by the online degree-128 cap. Its spin weight is \(W_T(x)=w^{\#\{j\in T:\sigma_j\chi_{B_j}(x)=-1\}}\), where \(\chi_A=\prod_{v\in A}x_v\) and \(w=1/256\). Work on the parent expansion event on the **full** family. Every nonempty set \(F\) of at most \(b\) rows has more than \(55|F|\) private names, hence more than \(55|F|\) names in its odd boundary \(\partial F=\triangle_{j\in F}B_j\). This property holds for every chosen prefix together with its prospective row. The conjunction of the expansion with the original parent event has probability at least \(95/128\) under its sizing. The YES forecast comparison below uses a fixed good YES print on that event, then averages over the original random ordering, caps and address. [Signed-socket expansion](short-pair-products-and-long-triangle-audits-on-signed-sat-stars.md) · [Restriction and constants](near-square-noisy-parity-subsystems-on-the-complete-signed-sat-lift.md)

Spin-flip identities and positivity have been used to bound observables of lattice Ising models. Hard XOR constraints also have established high-degree sum-of-squares lower bounds. Here a mixture over independent errors turns a hard signed moment construction into a locally reversible finite-temperature forecast along the entire signed SAT stream. [Cho and collaborators, lattice spin-flip bootstrap](https://arxiv.org/abs/2206.12538v2) · [Cho and Sun, invariant-measure hierarchy](https://arxiv.org/abs/2309.01016v2) · [Hopkins and Lin, explicit hard XOR systems](https://eccc.weizmann.ac.il/report/2022/077/)

## A strictly positive Gram matrix

Take \(d=12b,\ r=\lfloor b/2\rfloor\), for sufficiently large \(b\). Call \(F\subseteq T\) short when \(|F|\le r\). Each displacement has at most one short representative by expansion and \(2r\le b\). For any set \(S\) of sites, even outside the designated degrees, define \(H_\eta(\chi_S)=\prod_{j\in F}\sigma_j(-1)^{\eta_j}\) if \(S=\partial F\) for short \(F\), and zero otherwise. Choose the \(\eta_j\) independently with \(\Pr(\eta_j=1)=w/(1+w)\). Put \(L_T=\mathbb E_\eta H_\eta\). A represented displacement has value \(\sigma_F u^{|F|}\), where \(u=(1-w)/(1+w)\) and \(\sigma_F=\prod_{j\in F}\sigma_j\). Only the restriction through multilinear degree \(2d\) is used as a moment functional.

On site sets of size at most \(d\), join two indices when their symmetric difference is represented. The relation is transitive. Xoring the two representatives uses at most \(b\) rows and has boundary of size at most \(2d\), so its nonempty cardinality is less than \(2d/55<r\) for large \(b\). In each equivalence class choose one base index. The Gram entries of \(H_\eta\) there are products of the corresponding signs to that base. Thus \(H_\eta\) is positive semidefinite at index degree \(d\), and respects \(x_v^2=1\). Averaging makes each class strictly positive definite. The signs to the base have distinct representing row masks and are distinct Walsh characters of independent bits having full support, multiplied by fixed signs. Different classes are orthogonal. The empty moment is one.

For an unused \(i\), a short representative of \(B_i\) from \(T\) would give a nonempty dependency of size at most \(r+1\) after adjoining \(i\). Thus \(L_T(\chi_{B_i})=0\) for every prefix and signing. In fact all \(2^{60}\) spin words on this address are equally likely in the local marginal: a nonempty short sum supported within \(B_i\) would have fewer than \(60/55\) rows, hence be one identical row, which expansion forbids. For a fixed good YES print the true signed forecast, with zero on skips, is greater than 0.0225 in expectation. Half its mean absolute value is at least half its signed mean. This proves the Bernoulli error claim. In particular the *mean width* of any certified interval enclosing all these feasible marginals exceeds 0.01125, charging zero on skips. The actual bit law on a finite prefix is unique.

## Exact local stationarity

For a set \(U\) of flips write \(x^U\) for reversal of its spins, \(J=\{j\in T:|B_j\cap U|\text{ is odd}\}\), and \(R_U(x)=W_T(x^U)/W_T(x)\). For \(|J|\le\lfloor b/20\rfloor\),
\[
                 L_T(f(x^U))=L_T(f(x)R_U(x))
\]
whenever \(f\) and the multilinear reduction of \(fR_U\) have degree at most \(2d\). This includes every single-site equation for sufficiently large inputs. A simple degree allowance for a monomial is \(|S|+60|J|\le 2d\). Products such as \(R_U\), and transition probabilities below, are ordinary finite functions of the indicated signed row spins, with unique multilinear expansions.

To prove the identity take \(|S|\le2d\) and \(A\subseteq J\). Then
\[
 H_\eta(\chi_{S\triangle\partial A})
      =H_\eta(\chi_S)\prod_{j\in A}\sigma_j(-1)^{\eta_j}.
\]
If \(S\) is represented, its short size is at most \(24b/55\). Even after adding all of \(J\) the result has size less than \(b/2\). Conversely any short representative of \(S\triangle\partial A\) plus \(A\) has size at most \(r+|J|\le b\). Its boundary \(S\) forces it to be short. This proof permits intermediate characters of degree exceeding \(2d\), so cancellation in a final multilinear test is harmless.

At the hard signs, \(R_U=\mu(\eta\triangle J)/\mu(\eta)\), with \(\mu\) the independent error law. Also \(H_\eta(\chi_S(x^U))=H_{\eta\triangle J}(\chi_S)\), since the sign is \((-1)^{|S\cap U|}\) on every represented displacement. Substitute in the identity and change the error summation variable. This gives detailed balance for every test stated above, including arbitrary frustrated prefix signs.

For an explicit heat-bath version take a block \(V\) incident to at most \(\lfloor b/20\rfloor\) prefix rows. Its true conditional resampling kernel makes the displacement \(U\subseteq V\) with probability
\[
 k_U(x)= W_T(x^U)\Big/\sum_{A\subseteq V}W_T(x^A).
\]
It depends only on those incident row spins. At hard signs the same formula in their error bits satisfies \(\mu(\eta)k_U(\eta)=\mu(\eta\triangle J)k_U(\eta\triangle J)\), by permutation of the block orbit. The preceding character identity therefore gives
\[
 L_T[g(x)f(x^U)k_U(x)]=L_T[g(x^U)f(x)k_U(x)] .
\]
It suffices that \(\deg f+\deg g\le2d\) and both displayed integrands fit after reduction. Summing over \(U\) gives reversibility and stationarity of the physical block update. The cap of 128 permits every block of at most \(\lfloor b/2560\rfloor\) sites with the indicated multiplier allowance. The construction applies to each fixed block separately. At full Boolean degree the atom flip identities determine all mass ratios along edges of the connected cube. Positivity and normalization then recover exactly \(W_T/\sum W_T\).

## Sequential likelihood updates

The fair prediction is compatible even with starting at the genuine empty-prefix law and checking the updates between consecutive levels of the stream. For an accepted new row \(i\),
\[
         L_{T+i}(f)=L_T\!\left[f(1+u\sigma_i\chi_{B_i})\right]
\]
whenever both sides fit. At a skip the functional stays fixed. For a character, any short representative in \(T+i\) either omits \(i\) or removing \(i\) gives a short representative of \(S\triangle B_i\) in \(T\). In the reverse direction adjoining one row to a short set uses at most \(b\) rows, and the degree bound on its resulting boundary makes it short. The two alternatives cannot both occur. The noise on the new row supplies its extra factor \(u\sigma_i\). The normalized likelihood has mean one because the new row is fair. On an actual good YES thinning order the true final partition exceeds the product of the resulting fair normalizers \(2^N[(1+w)/2]^{|T|}\) by a factor greater than \(\exp(0.0235N)\). The omitted global normalization is observable in the parent telescoping proof. [Prefix partition comparison](one-withheld-cold-parity-on-a-stream-of-signed-sat-equations.md#reveal-the-test-row-after-forming-the-prior)

## Sampling the local observations

There is an expected-polynomial-time implementation of all marginals on \(24b\) sites, including the transcript of adaptive reads of one local record. Only the signed prefix, its named sites and the certified \(b\) are supplied. No future row sign is used. For one moment entry, apply the existing 56-site flip decoder to the displacement \(S\). Each flip removes at least 52 residual bits, so at most \(24b/52\) flips occur. If there was a short representative, its symmetric difference with the accumulated flips has size at most \(24b/55+24b/52<b\). While nonempty it contains a row with 56 private residual sites, so decoding continues to zero. Conversely a zero residual with at most \(r\) output rows is a certificate of representation. This evaluates an entry exactly. [Received-mask decoder](../experiments/decoding_short_star_syndromes_for_phase_pair_products.py)

For joint observations start with a site window \(S\) of size at most \(24b\). Repeatedly add a prefix row to a collection \(C\) if at least 56 of its names already belong to the enlarged window, and include all its names. Each insertion adds at most four sites. Reaching \(b\) rows would require more than \(55b\) sites while using at most \(28b\). In fact \(0<|C|<|S|/51<b/2\) whenever any row is added. A short \(F\) with \(\partial F\subseteq S\) lies entirely in \(C\). Otherwise the nonempty \(F\setminus C\) has boundary inside the enlarged window and one of its rows has at least 56 private boundary names there, contradicting termination.

For fixed \(\eta\), draw a uniform solution of the equations of \(C\) with targets \(h_j\oplus\eta_j\). The rows are independent. On \(S\), each character has precisely the Fourier coefficient \(H_\eta\), by uniformity on an affine space and the preceding closure argument. This proves consistency under every restriction to a smaller window. The averaged law on each window assigns positive mass to every word, since the reference row errors have full support. It also gives the actual Gibbs marginal **of the subsystem \(C\)** on \(S\): independent row values under uniform site spins acquire exactly the indicated independent error probabilities under positive Gibbs weights.

For adaptive queries choose the errors once. As the observed set grows, recompute its closure and keep all previously returned site values as extra linear equations. Marginal consistency at fixed errors guarantees feasibility for every possible history. Uniform affine extension samples its next conditional law. Along a fixed transcript the adaptive rule fixes the questions, so the prefix probabilities are the same as for their designated joint marginal. The total budget counts distinct sites. Drawing an exact \(1/257\) coin and sampling a uniform affine solution have polynomial expected cost. These compatible reads certify the local equations even when an observer chooses the next site from earlier replies. A full signed Gibbs sample has the different withheld mean already measured above. [Callable local views](../experiments/local_gibbs_views_on_signed_sat_prefixes.py)

Each such window gives positive mass to every word after averaging the errors. Indeed, extend the given site values arbitrarily, choose the finitely many row errors to match that extension, and use positivity of both the error law and the uniform affine draw.

## Global error records and the true conditional law

Let \(A\) denote the \(m\)-row prefix matrix of rank \(a\), and let \(C=h+\operatorname{im} A\) be the affine space of its attainable error records. Each record in \(C\) has \(2^{N-a}\) preimages. Consequently the true Gibbs error law is exactly \(\mu(\cdot\mid C)\). Conditioning the independent errors on \(C\) and then solving one uniform affine fiber produces the true site law. In particular a prefix of independent rows needs **one** such solve even when its next address is an extensive sum of earlier rows.

Write \(k=m-a\). Choose \(k\) coordinates of the error vector uniquely determined by the other coordinates on \(C\). Conditioning on the others gives \(257^{-k}\le\mu(C)\le(256/257)^k\). Direct independent-error rejection therefore gives exact expected-polynomial sampling at \(k=O(\log m)\). On every complete retained restriction with \(m\ge 0.9999\lceil 26N/25\rceil\), the upper bound applies to **every translate** of \(C\) with \(k>19m/500\). The union over all sets of at most \(m/100000\) error edits gives
\[
 \Pr_\mu\{\operatorname{dist}(\eta,C)\le m/100000\}<e^{-m/60000}.
\]
Here \(\log(257/256)>1/257\) and \(H(10^{-5})\le (1+\log 100000)/100000<13/100000\) in nats. Choosing any of \(R\) provisional product records and retaining it up to the stated edits costs a factor at most \(R\) in this probability, regardless of coupling between the trials. For a proposal reporting that edited record, any target supported on attainable records has reverse second moment at least \(e^{m/60000}/R\). A procedure that keeps just one bit or resamples the entire error vector is outside this conclusion. The provisional probability here is \(1/257\) per actual row miss.

The same moment proof allows separate weights \(w_j>0\), replacing \(\mu\) by the corresponding product and \(u^{|F|}\) by \(\prod_{j\in F}(1-w_j)/(1+w_j)\). For \(I_j=(1-\sigma_j\chi_{B_j})/2\) it even satisfies the true local response identity
\[
  \frac{\partial L_T(f)}{\partial\log w_j}
        = L_T(fI_j)-L_T(f)L_T(I_j)
\]
through every fitting degree. Differentiate the finite product error law and use the hard-sign toggle for the single row on every monomial of \(f\). Thus the local constraints allow the entire analytic path from the true uniform point with apparent single-row failure \(w_j/(1+w_j)\). The independent included-row audit studies the different observable obtained by integrating a common temperature on the complete retained matrix. [Full-matrix temperature experiment](temperature-averaged-included-row-loss-on-the-full-signed-sat-restriction.md)

## Literal checks

Use one sixty-site row for the sixty edges incident to each vertex of \(K_{61}\). Pack the sixty endpoints in thirty ordinary ternary clauses with one pivot of balanced signs. Five or fewer rows have at least 56 private sites per selected row. Omit one vertex. The other sixty rows are independent and their sum is the omitted mask. Its actual signed mean is therefore \(\pm(255/257)^{60}\), while its local value is zero already on the entire address. The prefix here can be solved in polynomial time by the full affine draw above. With all 61 rows and odd target parity, every complete error record has odd parity. These finite controls use the actual bare and decorated gadget printers and a smaller exterior degree than the growing SAT construction.

The two copies were signed, renamed, shuffled, decoded, and recomputed from 34,770 and 45,750 physical clauses. Their true signed means were \(-0.6257825176\) and \(+0.6257825176\). The checks include 732 online identities, 5,917 flip comparisons, 1,922 Gram entries, 160 adaptive histories and 640 exact projections. The direct six-spin enumerations recovered 1,953 Gibbs atom ratios and 1,984 Fourier coefficients, with 29,760 block updates. A 128-occurrence center, all 129 incident error counts and forty complete affine error-fiber controls test the degree cap and global conditioning separately. A further 1,152 exact temperature derivatives and 685 represented displacements test heterogeneous fields and windows requiring repeated scans to close. [Exact checker](../experiments/check_local_detailed_balance_on_withheld_sat_parities.py)
