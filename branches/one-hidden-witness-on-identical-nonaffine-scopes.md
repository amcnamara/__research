# One hidden witness on identical nonaffine scopes

A connected bounded-occurrence source can have a scored guide whose full balanced physical reverse moment tends to one while exact witness generation costs exponentially many guide draws. The raw routine may produce any word, query its normalized probability or membership, read an adaptive set of signed source literals and use a public basis for all the common witnesses. Its worst-case sign-read and point-query budgets determine the optimal expected number of guide draws exactly. On a different connected nonaffine family, a supplied Latin operation and its left division give exact uniform witnesses in \(O(D)\) expected calls when the guide has reverse moment \(D\). The Latin operation in that example has a relative translation that no group isotope can realize. [Calibrated affine guide theorem](uniformizing-a-scored-affine-witness-guide.md)

## The same rows hide one additional word

Start with a connected homogeneous binary parity source on \(n\) named sites whose code \(H\) has dimension \(d\ge1\). Take \(k\ge\max(n,3)\) and a hidden string \(J\in\{0,1\}^k\). Each new cell has active bit \(a_i\), output \(t_i\) and four pad sites \(p_i,u_i,v_i,w_i\). Impose even parity on every triple of its four pads. The binary coefficient matrix \(I+\mathbf1\mathbf1^T\) squares to the identity, forcing all four pads to zero. Put one even equation on \((a_i,a_{i+1},p_i)\) around the ring. This forces all active bits equal. Print each even equation by its four proper forbidden corners.

Include the two clauses \((\neg t_i\lor a_i\lor p_i)\) and \((\neg a_i\lor \ell_i(t_i)\lor p_i)\), where \(\ell_i(t_i)=t_i\) for \(J_i=1\) and \(\neg t_i\) for \(J_i=0\). On the first \(n\) cells include \((\neg a_i\lor\neg x_i\lor p_i)\) for the corresponding base site \(x_i\). The \(n+6k\) variables and all \(s_0+22k+n\) unsigned row scopes, multiplicities and orders agree across the \(2^k\) inputs, where \(s_0\) is the base clause count. Exactly one literal per cell carries its hidden sign. The patch is connected through the active cycle, its pads and its base clauses. A pad occurs in at most nineteen clauses, and each base site's occurrence increases by one.

When the active bits are zero the outputs vanish and any \(x\in H\) is valid. When active, the base must vanish and \(t=J\). Denote that single word by \(v_J\), so
\[
              W_J=H\ \dot\cup\ \{v_J\},\qquad M=|W_J|=2^d+1 .
\]
Here the common words extend by zero on every new site. The \(v_J\) are pairwise distinct across inputs. The odd cardinality above rules out a binary affine witness space. The distance on each \(W_J\) is at least the lesser of its base distance and \(k\), since an outer word has \(k\) active ones. With \(k=n\), the positive-rate, positive-distance base of the affine lower bound preserves both properties on the \(7n\) named bits. Its dimension satisfies \(n/7\le d\le 2(n+1)/7\). [Connected base and distance certificate](rare-witnesses-in-exact-balanced-physical-draws.md#linear-edit-budgets-on-a-connected-proper-source) · [Literal outlier printer and indexed sign access](../experiments/one_hidden_witness_and_latin_source_operations.py)

Give \(v_J\) guide mass \(e\in(0,1/M)\) and the remaining mass uniformly to \(H\). For \(p=1/M\),
\[
       C(U_J,\mu_J)=\frac{(1-p)^2}{1-e}+\frac{p^2}{e}
                   =1+\frac{(p-e)^2}{e(1-e)} .
\]
We use \(e=(d+1)/M^2\), so the reverse moment is \(1+O(1/d)\). The normalized score at a common word is identical on every input. Any other ambient word can test at most one tag. Membership has the same property. The guide can draw and score in polynomial time on a known print.

## Exact minimax guide cost

Give the raw reporter all public data, including \(H\), its basis and the full row order. Access to \(J\) comes from independent guide words, at most \(b\) classical reads of hidden literals, and at most \(B\) classical membership or score calls at arbitrary words. Both caps hold on every execution. Queries may be interleaved, and internal randomization and computation are unrestricted. A counted read of an entire registered row reveals at most its one private sign. We take \(0\le b\le k\). Let
\[
             L=2^{k-b},\qquad
             h=\begin{cases}B/L & B<L-1,\\ 1 & B\ge L-1.\end{cases}
\]
Among routines that report exactly uniform witnesses on every \(J\), the minimum of the worst expected number of guide draws is
\[
                          T^*_{b,B}=\frac{(p-h)_+}{e}.                 \tag{1}
\]

For the lower bound use a uniform hidden tag. Before seeing an outer guide draw, every received guide word is common. Its value and the likelihood of a sequence of common draws are independent of the tag. On this branch replace all off-code point replies by zero until the first correct outlier test. Conditional on the random seed and common draws, the sign reads in that simulation form a binary tree with at most \(2^b\) transcript leaves. Each leaf tries at most \(B\) outliers, so the probability of a correct test before an outer draw is at most \(B/L\). This remains valid for unbounded stopping times by applying the argument at finite truncations. A fresh guide draw is outer with conditional probability \(e\), hence the probability of seeing one by stopping is at most \(e\,E T\).

When \(B<L-1\), a no-hit transcript fixes at most \(b\) bit values and excludes at most \(B\) tags. At least \(L-B\ge2\) tags remain equally consistent. A proposed outer word on that transcript is invalid on at least one of those inputs. Exact witness support on every input therefore precludes outputting an unverified outer word there. This argument can be made conditional on a finite stopped transcript since its positive likelihood of common guide words agrees for all surviving tags. The required outer mass \(p\) is at most \(h+e\,E T\) after averaging. When \(B\ge L-1\) the zero lower bound suffices.

For attainment read \(b\) distinct sign positions and retain the \(L\) possible suffixes. Choose a uniform starting suffix and test a cyclic interval of \(B\) distinct guesses, or stop after \(L-1\) negative replies and infer the last suffix. This identifies the outlier with probability exactly \(h\) on **every** \(J\). If \(h\ge p\), run this test with probability \(p/h\) and output a common uniform word unless it identifies the outlier. If \(h<p\), always perform the test. On a miss, with probability \((p-h)/(1-h)\) draw the guide until an active word appears. Otherwise use a fresh common uniform word. Each common atom receives \((1-p)/|H|=p\) and the outlier receives \(p\). The mean guide price is (1), and the algorithm does not need \(e\) to choose its branches. It handles an exponential suffix space by integer indexing. [Executable optimal generator](../experiments/one_hidden_witness_and_latin_source_operations.py)

For \(k=n,\ b\le k/2\) and polynomial \(B\), the dimension bound gives \(h=o(1/M)\). The cost is \((1-o(1))M/(d+1)\) even through this linear number of literal reads. With all signs available, an elementary exact generator selects its outer branch with probability \(1/M\), reads the \(k\) hidden literals only on that branch and otherwise draws from \(H\). It uses zero guide calls and \(k/M\) expected literal reads. Equation (1) prices the hard read cap, which can be much more restrictive than an expected read budget.

## The raw report in a full physical draw

Use the calibrated seven-window compiler at fixed retained degree. Let \(X\) denote its named original report and \(P_J\) its full target. Its \(M\) witness fibers have equal maximizing multiplicity \(F\), with maximum-to-minimum maximizing weight ratio at most \(e^\eta\), \(\eta=o(1)\). The total nonmaximizing weight is at most \(\delta=e^{-16m}\) times the least maximizing weight at program length \(m\). Thus, writing \(\zeta=\delta/(MF)\),
\[
         P_J(X=v_J)\ge \frac{1}{M(e^\eta+\zeta)},\qquad
         P_J(X\notin W_J)\le\zeta .
\]
These statements include both selector majorities and all named microscopic completions. [Calibrated mass of a named witness report](rare-witnesses-in-exact-balanced-physical-draws.md#fair-proposals-nonmaximal-reports-and-exact-physical-draws)

Consider an exact full sampler whose raw reporting stage uses only the preceding oracles and whose completion preserves \(X\). Under a no-hit terminal transcript and a uniform hidden input, an unverified outer guess has conditional odds of being correct at most \(1/(L-B-1)\) when \(B<L-1\). A wrong outer guess is a nonwitness. The physical law permits total mass at most \(\zeta\) for all such guesses. The earlier arrival and verified-test bounds consequently give
\[
       \max_J E_J T \ \ge\
       \frac{1}{e}\left[\frac{1}{M(e^\eta+\zeta)}
                    -\frac{B}{L}-\frac{\zeta}{L-B-1}\right]_+ .
\]
This again costs at least \((1-o(1))M/(d+1)\) when \(b\le k/2\) and \(B\) is polynomial.

On these same printings, propose a uniform maximizing orientation above one guide witness with probability \(1-\nu\), or a fair orientation with probability \(\nu=2^{-m}\), and use the true conditional law for the remaining names. With \(a=6m+2\) orientation bits its full reverse moment obeys
\[
          C(P_J,Q_J)\le
             \frac{e^{2\eta}}{1-\nu}C(U_J,\mu_J)+2^a\delta^2/\nu=1+o(1).
\]
The fair component supplies every nonmaximizing atom. The exact logical generator also composes with the full balanced race when that race may read its physical input to select and restore a label. The lower bound charges the information available during selection of the original report. [Moment comparison and exact conditional proposal](rare-witnesses-in-exact-balanced-physical-draws.md#how-much-a-second-moment-can-hide) · [Positive exact full completion](completing-uniform-witnesses-on-the-balanced-physical-template.md)

## A nonaffine positive control with a Latin operation

Suppose a finite witness set of known size \(M\) has an efficient public Latin operation \(\circ\) and left division \(x\backslash z\), the unique \(y\) for which \(x\circ y=z\). The capped-guide correction applies with exactly the same \(O(D)\) expected score and draw bounds as in the affine case. With capped density \(a\), mass \(\kappa=E_Ua\) and independent \(Y_1,Y_2\sim a/(M\kappa)\), propose \(z=Y_1\circ Y_2\). Its relative density is \(b(z)/\kappa^2\), where \(b(z)=E_U[a(x)a(x\backslash z)]\). For fixed \(z\), the map \(x\mapsto x\backslash z\) is a permutation because right translations are bijections. Thus a fresh capped \(X\) and the probability \(a(X\backslash z)\) give the same \(b(z)/\kappa\) coin with the same lower bound. Reciprocal acceptance cancels the unknown scales. All support and bit-cost arguments carry over, including the total-variation promise \(v<1/2\). The routine uses the named operation and division without a basis. [General implementation and calibrated constants](../experiments/uniformizing_scored_affine_witness_guides.py)

Here is a growing connected Boolean print for which the supplied operation is not isotopic to any group. Encode each ternary coordinate by three one-hot bits, forbidding its five other Boolean corners by five proper clauses. For every homogeneous ternary-field equation on three coordinates include one negative triple for each of its eighteen forbidden symbol configurations. Let the ternary code have dimension \(d\). Add \(r\ge2\) copies of a three-bit nonzero symbol, giving seven choices per copy before equality. Each copy's single positive triple excludes zero. Force corresponding bits equal by directed implications around a cycle, using both signs of a different bit of the same copy as a third literal. The clause \((\neg x_0\lor\neg x_1\lor h)\) joins the two parts, where \(x_0,x_1\) belong to the same one-hot triple and \(h\) is in the first seven-symbol copy. It is true at every valid word. The full witness count is \(7\cdot3^d\).

Combine ternary coordinates by subtraction modulo three. On the seven nonzero three-bit labels put \(s*s=s\) and \(s*t=s\oplus t\) when \(s\ne t\). This is the Steiner quasigroup of the Fano plane. Its left translations are involutions, as are the maps \(y\mapsto x-y\) on the ternary part. The product operation therefore gives its own left division. To see the obstruction to a group isotope, write \(L_x(y)=x\circ y\). In an isotope with \(\gamma(x\circ y)=\alpha(x)\beta(y)\) in a group, every \(L_xL_{x'}^{-1}\) is conjugate to left group multiplication, which has equal cycle lengths on the entire set. Choose equal ternary words and seven-symbol labels 1 and 2. The relative translation on each ternary fiber has cycles \((1,2,3),(4,7),(5,6)\). This certifies the assertion about the supplied operation. The underlying set also admits direct sampling by solving the ternary equations and choosing the seven-symbol label.

For positive rate and distance use \(n_0\) primary trits and three independent partitions into sets of six, with \(6\mid n_0\). Require zero sum on every block. The dimension is at least \(n_0/2\). A nonzero support of size \(t\) has no singleton block in any partition. Set \(u=\lfloor t/2\rfloor\). For fixed support the chance in one partition, for \(2\le t\le n_0/2^{18}\), is at most \(\binom{n_0/6}{u}(3t/n_0)^t\), by covering all marked positions by \(u\) blocks. The binomial factor is at most \((en_0/(3t))^{t/2}\), using monotonicity of \((eN/x)^x\) up to \(N\). Across all three partitions and all supports the contribution at size \(t\) is at most
\[
              \left(3^{3/2}e^{5/2}\sqrt{t/n_0}\right)^t.
\]
The base is less than \(1/4\) throughout the range. The sum from \(t=2\) is less than one, and singleton supports are impossible. Thus there are growing instances with primary distance greater than \(n_0/2^{18}\).

Replace each six-term equation by four ternary checks using three unique partial sums. Join every two successive primary sites by a check with a fresh, uniquely determined sum. There are \(7n_0/2-1\) trits. Take \(r=n_0\) seven-symbol copies. Each variable has bounded occurrence, and the incidence graph is connected. Distinct ternary words change two Boolean bits per differing primary symbol. Distinct seven-symbol values change at least \(n_0\) Boolean bits. The full relative distance and binary rate are bounded below by positive constants. The known count and the two named operations give an exact full balanced sampler at bounded guide moment, via the same physical completion. [Constructors and named operations](../experiments/one_hidden_witness_and_latin_source_operations.py)

## Reproduction

The checker evaluates 3,411,968 ordinary rows at all free flag and output configurations in its small hidden sources, solves 69 optimal adaptive query recurrences and exercises 15,064 actual guess intervals. It checks 520 exact price/atom comparisons and 480 reports under hard read caps. Three positive-distance prints on 287, 434 and 581 raw sites have respective witness counts 257, 2049 and 16385, with zero-probe expected guide prices \(257/9,683/4,3277/3\). For the 21-raw-site source it evaluates 385,602 actual first-stage rows and computes the 32,547,313,163,040-row second-stage length from the compiler. On the positive control it classifies all 32,768 Boolean assignments of a miniature, tests all 3,969 Latin products, both cycle lengths and direct corrected draws. The growing 807-site control checks 450,048 signed rows on ternary/Fano products. [Independent exact controls](../experiments/check_one_hidden_witness_and_latin_source_operations.py)

    python3 -B experiments/check_one_hidden_witness_and_latin_source_operations.py
    python3 -B experiments/check_uniformizing_scored_affine_witness_guides.py
