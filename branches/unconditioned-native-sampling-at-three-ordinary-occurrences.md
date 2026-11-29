# A hard unconditioned native sampler on always-satisfiable three-occurrence sources

Consider proper ordinary three-literal clauses with each variable occurring at most three times. A deterministic polynomial-time algorithm constructs a **perfect physical word** for either five-row printer on every such input. Yet a polynomial-time proposal of polynomial reverse second moment for the **unconditioned full physical law** on this class exists exactly if SAT belongs to BQP for quantum proposals, or if \(\mathrm{NP}=\mathrm{RP}\) for classical proposals. These statements use the original activity \(t=2^{-256}\). The hardness already holds on connected pair-linear sources with every raw and physical bit free, even if a perfect word is supplied. Each assignment of the designated cubic core extends to a perfect ordinary word, so the hard information is in the weights of the extensions.

The general upper endpoint for exact expected-polynomial sampling at maximum ordinary occurrence **two** follows from the earlier winding sampler. Every site is incident to at most two groups and every group has at most two clauses; its complementary-product test passes. The same result gives randomized relative counts. The degree here counts occurrences in the ordinary source before the 19- or 25-row expansion. [Degree-two winding theorem and full sampler](winding-sampling-for-signed-five-row-source-triples.md)

## A perfect word directly from the input

For any set of \(j\) clauses there are \(3j\) incidences with their neighbor variables, each used at most three times. There are therefore at least \(j\) neighbors. Hall's theorem supplies a distinct variable to each clause. Find a saturating matching by augmenting paths, set each chosen variable to satisfy its owner's literal, and fill all unused names with zeros. This works after any site switches, relabeling, permutation of clauses or reordering of literals. This occurrence-three observation is classical. [Tovey, *A simplified NP-complete satisfiability problem*](https://www.sciencedirect.com/science/article/pii/0166218X84900817)

For a satisfied row with ordered truth bits \(u,v,w\), run its path through \(0,u,u\lor v,1\) at common anchor zero; choose each right bit and helper one, each decoration opposite the preceding path vertex, and each closing pad zero. A path change occurs at a true literal, and the closure passes. This gives a complete numbered word of zero original loss in either printer. The implementation returns the actual named bits and compresses sparse identifiers only during construction. The verified section also works at a specified opposite anchor by its local gauge. [Physical section](local-degree-transfer-for-five-row-source-loss.md) · [Numbered pointwise theorem](lean-pointwise-loss-for-both-five-row-printers.md)

The same witness can be recovered from the shuffled physical clauses alone under arbitrary microscopic name permutations and bit switches. A singleton helper's clause identifies the raw literal and its private right bit by incidence when the source is reused. When the source occurs just once, both have native degree three; exchanging the two **signed** roles preserves all five port rows. Choose either deterministically. The closing pads identify a common path endpoint; on a single source clause either path direction works. The decoder infers the path gauges, reconstructs a full signed name bijection and accepts it only after reprinting and comparing the entire microscopic row set. Apply the matching to the recovered source and translate the completed word back. The same bijection transports every finite-temperature probability, including the algorithmic core and attachment draws below. [Physical decoder](../experiments/recovering_signed_five_row_paths.py) · [Printed-input witness and draw](../experiments/unconditioned_three_occurrence_native_sources.py)

## Replacing every observation by ordinary clauses

Start with a connected simple cubic graph with a supplied perfect matching. Give each edge a new site \(z_e\) and one proper source clause. Its endpoint literals are both positive on matching edges and both negative on the remaining edges. Its third literal is \(+z_e\). The earlier reduction required observing each \(z_e=0\); here each \(z_e\) is free. At such a root attach at most two clauses \((\neg z_e,y_1,y_2)\), with two fresh variables per clause. Apply the same construction recursively at its children according to a fixed finite tree. Every variable occurs at most three times and no two clauses share more than one site. With the core fixed arbitrarily, setting every attachment variable to one passes the entire ordinary formula. Any raw-site switch transports that extension. [Conditional cubic construction](evidence-on-private-leaves-of-the-native-sampler.md)

Let \(H_j\) be the original private path sum for \(j\) true literals. For a rooted attachment let \(D_0,D_1\) be its two partition sums with the root fixed, excluding the shared anchor and pad factors, and put \(\mu=D_1/D_0\). A site with no descendants has \(D_0=D_1=1\). If the child trees in one clause have odds \(x,y\), its contribution to the odds at its parent is
\[
 U(x,y)=\frac{H_0+(x+y)H_1+xyH_2}{H_1+(x+y)H_2+xyH_3}.
\]
Independent incident clauses multiply. Summing the root of a main edge with \(j\) true endpoint literals gives \(D_0 B_j\) where \(B_j=H_j+\mu H_{j+1}\). For \(s\) total ordinary clauses the exact marginal summand at any core word is
\[
 2^{s+1}\prod_{e}D_{e,0} B_{e,j_e}.
\]
This sum includes every attachment and all its private paths. The factor \(2^{s+1}\) pays for the one common anchor and every closing pad. [Exact numbered native partition](the-full-five-row-partition-and-its-quartic-parity-bound.md)

For an identical attachment on every edge set \(A=B_0,B=B_1,C=B_2\), \(v=AC/B^2\), \(c=B/C\), and \(\lambda=\sqrt v\). Each table equals a constant times \(\lambda^{[a=b]}(\sqrt{C/A})^{a+b}\) in literal coordinates. Each cubic site sees one positive and two negative literals, so the law in canonical raw bits is
\[
 \Pr(x)\propto b^{|x|}\lambda^{e_=(x)},\qquad b=\lambda c .
\]
The parameters are strictly positive and \(0<v<1\) at every finite \(\mu\ge0\) here. Indeed \(B^2-AC\) has positive constant and linear coefficients and nonnegative quadratic coefficient, by \(H_1^2>H_0H_2,\ H_1H_2>H_0H_3,\ H_2^2\ge H_1H_3\).

## An exact threshold in the attachment odds

Rescale the cubic-tree raw cavity odds by \(\lambda\). The binary recursion becomes
\[
 f(x)=g\frac{(1+vx)^2}{(1+x)^2},\qquad g=c/v.
\]
It is strictly decreasing with one positive fixed point. After clearing denominators, the numerator of \(f(f(x))-x\) factors into the numerator of \(f(x)-x\) and
\[
 Q(x)=(1+gv^2)^2x^2+(2g^2v^3+gv^2+4gv+2-g)x+(1+gv)^2 .
\]
Its discriminant is \(-g^2(1-v)^2[(3+4c)v^2+(6+4/c)v-1]\). If the bracket is negative, \(g>4g^2v^3+3gv^2+6gv+4\), and hence \(Q\)'s linear coefficient is negative. The two roots are distinct and positive. The map permutes them: all roots of \(f^2(x)=x\) lie in fixed points or two-cycles, and a strictly decreasing map has only one positive fixed point. Two distinct positive roots of \(Q\) therefore give a two-cycle (if one were the fixed point, the other would need a partner). If the bracket is positive, there are no further real roots and the unique fixed point is strictly attracting. For the last assertion a derivative of magnitude one would make the fixed point a root of \(Q\); magnitude bigger than one would force other fixed points of the increasing two-step map between its extreme boundary iterates. Thus the strict signs give the usual uniqueness and nonuniqueness regimes on the cubic tree.

Multiplying the bracket by \(B^4\) gives
\[
 D(\mu)=3A^2C^2+4A^2BC+6AB^2C+4ABC^2-B^4.
\]
In each original printer the coefficient of \(\mu^0\) is negative and those of \(\mu,\ldots,\mu^4\) are positive, checked by rational convolution of the literal \(H\)'s. There is exactly one positive threshold \(\mu_*\). The checker certifies the following strict enclosures using the actual positive \(t\).

| Printer | \(10^{12}\mu_*\) lies between | Last unique minimum odds | First nonunique minimum odds |
|---|---:|---:|---:|
| Bare | 23,999,438,618 and 23,999,438,619 | \(0.0249875\ldots\) at 16 clauses | \(0.0231649852213\ldots\) at 17 |
| Decorated | 23,536,900,903 and 23,536,900,904 | \(0.02380285\ldots\) at 12 clauses | \(0.0225201086533\ldots\) at 13 |

### Why 17 and 13 are minimal for homogeneous signed pendant trees

Permit every sign and every shape of a finite clause-variable incidence tree rooted at the main-clause leaf. Each site has at most two further incident clauses, each with two new children. Work in truth coordinates for the occurrence pointing to the parent. In an outgoing clause, a negative occurrence of that coordinate at its root contributes \(U(x,y)\); a positive occurrence contributes \(1/U(x,y)\). The \(H_j\)'s increase strictly, so \(0<U<1\). The numerator of the \(x\)-derivative of \(U\), after clearing the positive squared denominator, is
\[
 (H_1^2-H_0H_2)+y(H_1H_2-H_0H_3)+y^2(H_2^2-H_1H_3)>0 .
\]
The derivative in \(y\) is identical after swapping the two inputs. Thus the smallest attainable root odds at a fixed size use a negative root literal in each outgoing clause and independently minimized child truth odds. Signed literal reversal at a child's parent is covered by naming that child's truth coordinate there.

With \(m_0=a_0=1\), the following finite rational recurrence finds an actual minimizing tree and the minimum for **every** allowed signed tree of size \(j\):
\[
 a_j=\min_{i+i'=j-1} U(m_i,m_{i'}),\qquad
 m_j=\min_{i+i'=j}a_i a_{i'}.
\]
Here \(a_j\) is one arm (starting with one clause) and \(a_0=1\) allows the other arm to be absent. The checker proves \(D(m_j)>0\) for all smaller \(j\), and \(D(m_j)<0\) at the stated first size. Both minimizing trees have clause depth three. At depth two there can be at most ten clauses. The bare 17-clause tree itself works for **both printers**, with decorated odds \(0.01686194512\ldots\). In particular 17 is the smallest common size in this family. Another simple common choice uses the complete depth-three tree with \(2+8+32=42\) clauses. These minima concern an identical pendant tree per main edge in the matched cubic construction.

## Consequences for positive algorithms and hardness

For homogeneous attachments with \(D(\mu)>0\), degree three is strictly inside tree uniqueness; degree two has strict log contraction for a single positive antiferromagnetic bond. Li, Lu and Yin's bounded-degree strong spatial mixing theorem therefore applies to the homogeneous core with these fixed parameters, including arbitrary pins. Every homogeneous signed rooted tree of at most 16 clauses bare, or 12 decorated, gives a deterministic relative partition FPTAS and an exact expected-polynomial full sampler on this matched family. The constants depend on the parameters' distance from the threshold. [Li, Lu and Yin, *Correlation Decay up to Uniqueness in Spin Systems*](https://arxiv.org/abs/1111.7064)

The implementation constructs the deletion tree of each core conditional. At the truncation boundary it bounds the multiplier from each unseen neighbor by its two extreme pinned values and propagates rational intervals. The equivalent self-avoiding tree for the homogeneous Ising model has fixed cycle-closing leaves; moving the table's unary factors to the vertices only rescales cavity odds by constants. On this tree the propagated extremes amount to assigning the unknown boundary spins, so exponential strong spatial mixing makes their root probability difference exponentially small in depth, uniformly in the earlier pins. Finite energy at the bounded degree and fixed positive parameters bounds both bit probabilities away from zero. This converts the probability error to a relative odds enclosure. The algorithm increases depth until the ratio is at most \(1+\delta\); depth \(O(\log(n/\delta))\) suffices and the finite unrolled recursion also becomes exact by depth \(n\). All rational bit lengths grow polynomially in the number of unrolled nodes.

There is a separate direct guarantee for heterogeneous attachments and arbitrary endpoint signs on cubic cores. The cross ratio \(v(\mu)\) increases strictly on \([0,\infty)\). Clearing its derivative denominator gives a linear polynomial with positive constant \(H_1(H_0H_3+H_1H_2)-2H_0H_2^2\) and positive linear coefficient \(2H_1^2H_3-H_2(H_0H_3+H_1H_2)\), by exact evaluation. For attachments of size at most 8 bare or 7 decorated, \(v(m_j)>1/9\) at every such size. The total nonroot log influence is at most \(2(1-\sqrt{v_{\min}})/(1+\sqrt{v_{\min}})<1\). The same interval sampler and deterministic count work, allowing every tree and its signing to differ across edges. Sizes 9 and 8 respectively already fall below the \(1/9\) certificate for a minimizing tree. An exact tree computation integrates arbitrarily many pendant sites in time polynomial in their explicit input length.

For either positive guarantee use each write's lower odds from the enclosure with \(\delta=\varepsilon/(2n)\). The approximate proposal \(q(x)\) has uniform total log error at most \(\varepsilon/2\). Therefore \(W(0)/q(0)\) estimates the **absolute full native partition** to relative error \(\varepsilon\), \(0<\varepsilon\le1\). With total log error \(1/8\), the reference envelope \(2W(0)/q(0)\) permits exact rejection with constant mean proposals. Given the sampled core and its \(j_e\), draw each \(z_e\) with odds \(D_{e,1}H_{j_e+1}/(D_{e,0}H_{j_e})\). Down each rooted clause, draw the pair of children with the four exact weights \(D_{a,i}D_{b,j}H_{\ell_{\rm parent}+i+j}\). Undo the raw gauges and draw all physical path sites, helpers, decorations and pads. The full reverse moment is then one. The code recognizes the core by repeatedly removing vertices of degree at most one in the bipartite site–clause incidence graph. The surviving clause nodes have two neighbors, the surviving variable nodes have three, and every other site is rooted at one of the resulting edges. On a matched input the minority occurrence at a core vertex determines its gauge and matching edge. This procedure uses the ordinary signed input alone. [Native source recognizer, counter, sampler and witness](../experiments/unconditioned_three_occurrence_native_sources.py)

For \(D(\mu)<0\), the hard joins in the earlier cubic reduction may be used at the **new effective parameters**. In Sly and Sun's construction the conditional terminal distributions in the two phases tend to their product limits for any fixed antiferromagnetic parameters strictly inside nonuniqueness. The retained-matching argument selects a regular join with exactly the signs used here. For any fixed cubic Max-Cut approximation gap \(\delta_0>0\), a sufficiently large fixed number of ports makes the target phase cut within \(\delta_0 m\) of optimum with probability at least \(1-2^{-m}\), where \(m\) counts input vertices. The true law of the canonical cores in the unconditioned native sampler is exactly the integrated Ising law just calculated. A proposal of full reverse moment \(C\) therefore yields such an actual cut with probability at least \((1-2^{-m})^2/C\). Polynomially many independent outputs and direct cut scoring give the one-sided classical or bounded-error quantum decision consequence. The partition comparison in the same reduction rules out a classical FPRAS for the full native partition unless \(\mathrm{NP}=\mathrm{RP}\); its conversion factor \(\prod D_{e,0}\), the Ising table normalization and \(2^{s+1}\) are all computable to sufficient relative precision. [Matching-preserving reduction and phase inequality](evidence-on-private-leaves-of-the-native-sampler.md#adjacent-false-pins-already-encode-a-hard-sampler-at-degree-three) · [Sly and Sun, primary proof §4](https://arxiv.org/pdf/1203.2602)

Every fixed incidence-girth lower bound can also be imposed. The equal-cycle refinement chooses the base from simple Hamiltonian cubic graphs of sufficiently large fixed girth and preserves the desired matching through a constant number of paired deletions. Its simultaneous finite-gadget selection uses only strict nonuniqueness for each parameter pair, so it applies to both new pairs. Each pendant incidence tree attaches at a single main clause, hence every source incidence cycle is a subdivision of an original core cycle. The complement of the matching can consist entirely of cycles of one fixed even length, with those cycles and the matching disclosed. The threshold concerns the full law even with this information. [Fixed-girth, equal-cycle construction](equal-cycles-in-the-cubic-private-leaf-hard-family.md)

Conversely, a SAT oracle and randomized approximate counting can sample the full unconditioned native bits with pointwise probability at least \(0.9P(\omega)\). A word of native loss \(j\) gets \(2^{256(M-j)}\) padding strings for \(M\) actual native rows; prefix weights become ordinary NP-witness counts. The uniform conditional estimates and exact finite-coin correction are those of the preceding proof. Amplifying the oracle decisions gives a uniform bounded-time quantum proposal if \(\mathrm{SAT}\in\mathrm{BQP}\), or a classical one when \(\mathrm{NP}=\mathrm{RP}\). This proves the claimed equivalences. The public perfect-word algorithm has no sampling premise. To conclude \(P=NP\) from \(P=BQP\) by this route still requires the unconditional polynomial-moment quantum proposal on these growing cores. [Padded-prefix proof](evidence-on-private-leaves-of-the-native-sampler.md#adjacent-false-pins-already-encode-a-hard-sampler-at-degree-three) · [Stockmeyer's counting theorem](https://epubs.siam.org/doi/10.1137/0214060)

## Reproduction

    python3 -B experiments/check_unconditioned_three_occurrence_native_sources.py
    python3 -B experiments/check_evidence_on_private_leaf_bonds.py
    python3 -B experiments/check_recovering_signed_five_row_paths.py

The first checker verifies the rational second-iterate factorization, coefficient signs, threshold enclosures, minimum-size dynamic program and an independent list of signed trees through four clauses. It sums all 16,384 original source assignments on each nonuniform miniature, compares interval messages with every exact prefix, and prices full draws against literal microscopic scores. It also recovers single-use source sites from fully shuffled and gauged microscopic inputs. On the two hexagonal controls its returned 23,293- and 22,645-bit words pass all 36,936 and 37,800 received rows. Contracting their core matching recovers a square torus. These finite controls verify the native reduction and the algorithms; the NP-hard cut family follows from the phase theorem. [Independent finite controls](../experiments/check_unconditioned_three_occurrence_native_sources.py)
