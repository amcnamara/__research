# Generating the joint retained SAT error law with two-input Boolean functions

On the successful near-square SAT restriction, a mixture of subexponentially many generators with two independent binary input sites per output has exponentially small affinity with the true joint error record. The input biases can be arbitrary. Different outputs may reuse input sites, use different truth tables, or have identical scopes. The bound holds for every signing and every common Gibbs weight from \(1/256\) to \(1\). It concerns a whole named record. Computing the probability of failure at one included address remains a separate decision route. [Included-address experiment](temperature-averaged-included-row-loss-on-the-full-signed-sat-restriction.md) · [Exact sampler on transmitting two-terminal factors](reading-the-included-sat-row-on-a-connected-graph-of-weak-block-couplings.md)

Let \(A\) be the received matrix of \(m\) retained sixty-site rows on \(N\) true sites. Use the successful thinning event \(m\ge.9999\lceil26N/25\rceil\), named site degree at most 128, and minimum nonzero row dependency size \(d=\Omega_D(N^{4/5})\). The geometric proof below only requires \(d/\log m\to\infty\). Fix any signs \(h\). Draw \(x\) with probability proportional to \(w^{|Ax+h|}\) on the site cube and let \(P\) be the law of \(Ax+h\). The same argument allows separate row weights in \([1/256,1]\). The target has full support on that affine code. [Expansion and sampling event](near-square-noisy-parity-subsystems-on-the-complete-signed-sat-lift.md)

A chart draws mutually independent binary variables with any specified Bernoulli parameters, then emits one deterministic Boolean function of at most two of them at each named row. All parameters, scopes and functions may depend on the entire signed input and temperature. With \(H(P,Q)=\sum_y\sqrt{P(y)Q(y)}\), there is a constant \(c>0\) such that every chart satisfies \(H(P,Q)\le e^{-cm}\) for sufficiently large \(N\), uniformly over this family. For a mixture of weights \(a_j\) the upper bound is multiplied by \(\sum_j\sqrt{a_j}\). The reverse second moment is at least \(H^{-2}\), by Jensen applied under \(P\) to the inverse square of \(\sqrt{Q/P}\). Total variation is at least \(1-H\). These bounds also apply after projection from any completion that has the asserted row marginal.

## Linear dependencies of the truth tables

On Boolean inputs \(x,y\), write each permitted function in its unique squarefree form \(b+u x+v y+txy\) over \(\mathbb F_2\). Equal arguments reduce to a unary function. Use one formal coordinate per latent site and one per unordered pair carrying a nonzero mixed coefficient. Write \(B\) for the row matrix of these coefficients after omitting constants. Every nonzero binary combination of its coordinates is a nonconstant function on the full latent cube, by uniqueness of the multilinear expansion. Its affine hull in output space therefore has dependency code \(D'=\ker B^\top\), with offsets fixed by the constants. This statement about the containing affine space is sufficient even when some input values have zero probability.

We will also discard up to \(m/128\) output rows and fix any number of latent bits. On the surviving row index set \(I\) form \(B\) from the resulting truth tables. Put \(C=\ker A_I^\top\) and
\[
 p=\dim D'-\dim(C\cap D'),\qquad q=\dim C-\dim(C\cap D').
\]
The directional puncturing lemma chooses \(p\) true site coordinates that separate \(A_I^\top D'\). Removing the rows touching them costs at most \(128p\), leaving a set \(J\) on which every formal dependency is a true one. Indeed a surviving dependency has zero on the separating coordinates in its true image, which then vanishes. In particular its minimum nonzero weight is at least \(d\). Shortening at one output costs at most one dimension. The resulting inequality is
\[
 127p+q\ \ge\ \dim C-\dim\ker B_J^\top .
\]
This is the published named-coordinate lemma. The following reduction prices its last term for all two-input truth tables. [Directional puncturing proof](lifting-a-single-thermal-sector-of-the-retained-sat-parities.md#bounded-occurrence-forces-a-linear-rank-cost)

Within \(J\), choose one representative row for each mixed coordinate. Add that representative to every other row containing its mixed coordinate. This removes the quadratic coefficient from those rows. Each sum uses at most the two original endpoints as linear coordinates. The representative now has a private coordinate, so no dependency uses it. After dropping the representatives the remaining matrix is graphic. A singleton connects to a common extra vertex, a pair is an edge, and a zero column in the transposed representation is a loop. The transformation preserves nullity. Every dependency on \(s\) surviving graphic rows lifts to a nonzero dependency on at most \(2s\) former rows, since each transformed row used at most two original rows. Consequently the graphic girth is at least \(d/2\). Its cycle space has dimension \(O(m\log(2m)/d)=o(m)\) by the irregular Moore bound, including disconnected graphs after removing their trees. This argument allows repeated scopes and dependent rows on one pair. [Graphic excess estimate](reading-the-included-sat-row-on-a-connected-graph-of-weak-block-couplings.md#coverage-on-the-genuine-sparse-sat-restriction) · [Alon, Hoory and Linial, *The Moore Bound for Irregular Graphs*](https://doi.org/10.1007/S003730200002)

We obtain \(127p+q\ge |I|-N-o(m)\ge m/64\) for all sufficiently large sizes. All error terms are uniform in the chart and the discarded rows. The large surplus here comes from the actual retained density.

## Probability of satisfying the other law's equations

First suppose every remaining latent input has both probabilities at least \(s>0\) and occurs in at most \(\Delta\) output rows, with \(\Delta\ge2\). A nonconstant quadratic polynomial \(L\) with \(t\) nonzero nonconstant coefficients then satisfies
\[
 \left|\mathbb E(-1)^{L}\right|\le e^{-a t},
 \qquad a=\frac{s^2}{3\Delta(\Delta+1)} .
\]
To see this, let \(e\) count its quadratic monomials and \(l\) count its linear monomials on vertices incident to no surviving quadratic monomial. Then \(t\le3e+l\). The quadratic edges have an induced matching of size at least \(e/[2\Delta(\Delta+1)]\). Greedily selecting one edge discards at most \(2\Delta(\Delta+1)\) edges, by counting all incidences at the endpoints and their neighbors. Condition on every input outside the matched pairs and the \(l\) isolated linear sites. Inside each pair the mixed coefficient is still one. Each Boolean value therefore occurs with probability at least \(s^2\), whatever the conditional linear coefficients. The remaining blocks are independent. Multiplying their absolute biases gives the stated exponent, also when \(e=0\).

On the retained coordinates, membership of a generated word in the true affine code requires \(q\) equations with independent coefficient vectors on the formal monomials. Expand their joint indicator in binary characters. On a uniform combination of these \(q\) equations, the coefficients at \(q\) pivot monomials are independent fair bits. The preceding bound and the binomial generating function give
\[
 Q(\text{true affine code})\le
 2^{-q}\sum_{v\in\mathbb F_2^q}e^{-a\,|\text{pivot coefficients}(v)|}
 =[(1+e^{-a})/2]^q\le e^{-a q/4}.
\]
The phases from constants and target signs can only reduce the upper bound. The last inequality uses \(1-e^{-a}\ge a/2\) for \(0\le a\le1\).

Conversely membership of a true word in the chart's containing affine space imposes \(p\) independent affine conditions on the original **site** bits. Any named site, conditional on every other site, has both probabilities at least \(\lambda=1/(1+256^{128})\). Flipping that bit changes at most 128 row weights in the full Gibbs measure. Select \(p\) independent site columns for the imposed conditions. Fixing all other sites determines at most one vector on these pivots. Each successive specified value has conditional probability at most \(1-\lambda\), by averaging the full one-site bound over the as-yet unexposed bits. Hence \(P(\text{chart affine space})\le(1-\lambda)^p\). This applies to the marginal of the original thermal law after deleting outputs, with all original rows still contributing energy.

Only the intersection of the two containing spaces can contribute to affinity. Cauchy–Schwarz on that intersection and the preceding directional inequality yield
\[
 H(P_I,Q_I)\le e^{-\lambda p/2-aq/8}
            \le e^{-b(s,\Delta)m},\qquad
 b(s,\Delta)=\frac1{64}\min\{\lambda/254,\ a/8\}.
\]
Projection only increases affinity, so this bounds the whole output. More generally the target can be any law on the original named sites with this two-sided full-conditional floor.

## Arbitrary biases and arbitrary reuse of a latent bit

There are at most \(2m\) latent incidences. For a latent bit \(v\) write \(t_v\) for its less likely probability and \(d_v\) for the number of row functions using it. Set \(s_0=1/4,\Delta_0=2\). At each step choose smaller \(s_{i+1}>0\) and larger integer \(\Delta_{i+1}\) with
\[
 2\sqrt{s_{i+1}}\le b(s_i,\Delta_i)/8,\qquad
 (\log2)/\Delta_{i+1}\le b(s_i,\Delta_i)/8.
\]
The bad sets \(U_i=\{v:t_v<s_i\ \text{or}\ d_v>\Delta_i\}\) decrease. Of the 256 disjoint differences \(U_i\setminus U_{i+1}\), some difference has at most \(2m/256\) total incidences. Delete the output rows incident to that difference. This costs at most \(m/128\) rows regardless of the probabilities in the difference.

Condition on all bits in \(U_{i+1}\), with weights equal to their actual product probabilities. For one fixed bit the sum of square roots of its two weights is at most \(e^{\sqrt{t_v}}\) and at most \(\sqrt2\). There are at most \(2m\) used bits with \(t_v<s_{i+1}\), and at most \(2m/\Delta_{i+1}\) with \(d_v>\Delta_{i+1}\). The sum of square roots of the weights of all conditional charts is at most \(\exp[b(s_i,\Delta_i)m/4]\). Every remaining bit used in a surviving row now has both probabilities at least \(s_i\) and occurrence at most \(\Delta_i\). The previous bound is uniform over the pin values. Subadditivity of the square root proves the theorem with \(c=\tfrac34\min_{0\le i<256} b(s_i,\Delta_i)>0\). This is a size-independent asymptotic constant. The finite experiments below use the individual support probabilities directly.

Even after an arbitrary informed edit of at most \(r\) output bits, the resulting distribution is bounded pointwise by the sum of all Hamming translates of the unedited law of weight at most \(r\). Each translate is generated by flipping the appropriate output constants. The affinity upper bound thus gains at most \(\sum_{j\le r}\binom mj\). Choosing one of \(T\) generated words, with any dependence between draws, costs an additional factor at most \(T\) if each available marginal obeys the bound. In particular sublinear edits and subexponentially many such draws still give exponentially large full reverse moment. These restrictions place no limit on the time available to choose a chart from the signed input.

For comparison, if the true row-dependency dimension is \(k\), an independent error bit per row with failure odds \(w\) gives the true error law when conditioned on its affine support. The exact probability of that support is at least \([w/(1+w)]^k\), by solving for \(k\) pivot bits after fixing the rest. The single unconditioned proposal has reverse moment equal to the reciprocal, and rejection gives an exact sampler with this mean work in trials. Thus \(k=O(\log m)\) can suffice at every registered temperature even if the shortest dependency is very long. On the successful near-square event it is the extensive surplus of dimensions together with the growing distance and bounded true occurrence that drives the lower bound.

The finite routines convert each received truth table to its squarefree coefficients, compute the separating physical coordinates, and return every surviving graphic row together with its original lift. [Feature and puncturing routines](../experiments/two_input_boolean_charts_on_retained_sat_rows.py)

The archive checks include 12,800 truth-table atoms, 7,518 lifted cycles (92 attaining the factor two), 360 directional comparisons, 2,048 signed characters and 8,640 thermal cross-support atoms. For a reproducible sequence of scales let $s_i=2^{-u}$ and $\Delta_i=2^v$. With $u=2,v=1$ initially, $b\ge 2^{-E}$ for $E=6+\max(1033,2u+2v+6)$. The next exponents $2(E+5),E+4$ satisfy both requirements. All 256 steps can be checked with ordinary integers. [Finite tests and scale arithmetic](../experiments/check_two_input_boolean_laws_on_the_retained_sat_rows.py)

A separate connected family on both printers has an exact three-input sampler at every common temperature and exponential reverse moment for two inputs. Its independent Fano blocks have short dependencies. [Finite gap and native construction](three-local-hot-rows-on-a-connected-native-fano-family.md)

Independent private sampling at each output preserves the exponential bound. If shared inputs can be correlated and the label menu can be countable, the minimum sum of label entropy and conditional total correlation for reverse moment at most $B$ is of order $m/B$ through $B=\exp(cm/4)$. [Private rows and information cost](private-row-coins-and-shared-information-in-two-input-sat-generators.md)
