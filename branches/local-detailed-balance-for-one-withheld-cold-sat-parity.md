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
