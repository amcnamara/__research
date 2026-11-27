# Full sampling on a connected nonlinear source with a signed equality expander

A recognizable class of width-three sources with unbounded incidence treewidth admits a full polynomial-time approximate Gibbs sampler on the strictly positive IS ring at fixed, bounded interaction and occurrence parameters. Its variables include a heavily tested signed-equality expander. Removing these core variables leaves bounded private components, whose choices can still give exponentially many satisfying source words. Arbitrary bounded-occurrence nonlinear residual clauses may use several core variables. Both YES and constant-gap NO inputs occur in the class. The proof allows *both* source and selector defects in the positive bridge expansion. [IS physical compiler](interior-selector-marginal.md) · [Selector and bridge polymer algorithm](positive-selector-polymers.md)

## SC-RECOGNIZE. A test on the raw clause multiset

Fix a positive integer \(R\) and constant degree, occurrence and private component bounds. Collapse repeated occurrences of an identical literal within each raw clause for the purpose of identifying binary clauses; each original instance remains in the physical construction. A signed equality \(x_i+x_j=\sigma_{ij}\) over \(\mathbb F_2\) is expressed by the two binary clauses that forbid its two incorrect pairs. Scan the input for unordered pairs supporting at least \(R\) copies of each such clause. Use one edge per qualifying pair and remove precisely \(R\) copies of each of its two clauses from the residual-work list. Reject this recognition if both parities qualify on one pair. Let \(H\) be the resulting simple graph on its incident variables, the core. Require a connected bounded-degree \(H\) with a potential \(u\) satisfying \(u_i+u_j=\sigma_{ij}\) on each edge. Breadth-first traversal finds it or discovers inconsistency. Its two ideal patterns are \(u\) and \(u+\mathbf1\).

Require constants \(h_x>0,\tau>0\) and a bound \(B_x\) on the number of residual clauses containing any core bit, with \(Rh_x-B_x\ge\tau\). A polynomial-time sufficient certificate for edge expansion \(h_x\) checks
\[
    L_H-2h_x(I-\mathbf1\mathbf1^\top/k)\succeq0,
\]
where \(k=|V(H)|\). For a set \(D\) of size at most \(k/2\), its indicator gives \(|\partial_H D|\ge 2h_x|D|(1-|D|/k)\ge h_x|D|\). A rational \(h_x\) permits exact positive-semidefiniteness testing by rational symmetric elimination. Check that the full source occurrence bound is \(D_x\), and that after deleting the core variable vertices each connected component in the source clause-variable incidence graph has bounded size. The latter restriction includes the auxiliary source variables attached by nonlinear clauses. Require the compiled selector count \(N\le Ck\) for a fixed \(C\). For a connected source with bounded incidence and bounded components after deleting the core, such a constant follows because every remaining component touches at least one core incidence. All conditions and the phases are located from the raw clauses in polynomial time. This is a sufficient recognition algorithm.

## SC-GAS. Two types of Boolean defects

Choose the two IS selector phases \(b=0,1\). In the passive phase use source core reference zero. In the active phase use each of the two signed patterns. For a fixed chart let \(S\) be the flipped selector sites, \(D\) the flipped core bits, and \(T\) the open bridges from SP-GAS. On fixing all selectors and all core values the isolated edge system has bounded independent blocks: use the private source incidence components with their private clause gates and associated work edges, one block for each core-bit passive pin, each reward bit and each remaining independent controlled pair. Every work occurrence belongs to a block containing all the unconditioned Boolean values it needs. The bounded private components and fixed repetitions ensure the construction is polynomial. Write \(H_{b,c}\) for the exactly computable product of isolated block normalizers at the reference selector and core values.

First at homogeneous selector \(b\), sum a source clause's private gate. Its isolated soft factor is
\[
 G_b(\ell_1,\ell_2,\ell_3)=\sum_{s=0}^1
 \lambda^{[s\ne b\land\neg\ell_1]+[s=1,\ \ell_2=\ell_3=0]},
\]
where the first bracket compares \(s\) with the Boolean value \(b\land\neg\ell_1\). Common physical edge scales have been removed. In the passive sector \(1+\lambda^2\le G_0\le1+\lambda\), independent of \(\ell_1\). In the active sector \(G_1=\lambda^{[\mathrm{clause\ fails}]}d\) with \(1\le d\le2\): a false clause has two extensions each with one violation, and a satisfied one has a valid extension and at most one other contribution of magnitude one. This accounts for auxiliary gates at finite temperature.

Compare the core configuration obtained by flipping \(D\) to its reference while fixing all private *source* bits. In the passive phase its own unary pins give \(\lambda^{|D|}\) and at most \(D_x|D|\) clause factors change. In the active phase, for \(|D|\le k/2\) the heavy equalities gain \(R|\partial_H D|\) violations, the other clauses can recover at most \(B_x|D|\) violations, and the nuisance \(d\)-factors cost at most \(2^{D_x|D|}\). The comparisons persist after summing the private source bits. Hence the isolated ratios are bounded by \(q_b^{|D|}\), for
\[
       q_0=\lambda(1+\lambda)^{D_x},
       \qquad q_1=2^{D_x}\lambda^{Rh_x-B_x}.
\]
For the passive phase the bound holds for every \(D\). In either chart, perturbing the selectors at *fixed* core values costs at most \(q_t^{|S|}\) when \(|S|\le N/2\), with \(q_t=\lambda^{Jh_t-B}\) from SP-GAS. The latter comparison holds term by term before summing any nonselector Boolean variables.

The host objects are selectors, core bits, and bridges. Join two objects that touch the same isolated block; also include the two expander edge sets. For defect objects, touching means appearing in the block's control scopes; a bridge touches its two endpoint blocks. On a connected set of objects give the exact weight from the product of changed isolated block normalizers relative to the reference, multiplied by \(\kappa^{|T|}\) times the probability of the opened equality tests under the changed product of block laws. Weights factor over host components, since their touched blocks are disjoint. Every component with \(|S|\le N/2\), and also \(|D|\le k/2\) in the active phase, satisfies
\[
                  w(S,D,T)\le q_t^{|S|}q_b^{|D|}\kappa^{|T|}.
\]
The maximum host degree is bounded by a polynomial in the IS repetition \(a\) and selector coupling \(J\), with the recognition constants fixed. Choose a fixed \(J\) so \(Jh_t-B>0\). Increasing \(a\) decreases \(\lambda=(z_0/z_1)^a\) exponentially, so all three defect bounds \(q_t,q_0,q_1\) eventually satisfy the polymer sampling criterion. Increase the fixed bridge spacer length \(K\) to make \(\kappa\) equally small. These are constants on the recognized family and can also satisfy the original IS decision-gap inequalities.

Apply the positive two-spin host polymer FPRAS and sampling theorem from SP-GAS separately to the three charts. For computational feasibility enumerate the connected supports up to \(O(\log(L/\epsilon))\), evaluate their exact weights by enumerating bounded touched blocks, and bound the probability of larger supports by the sum of their activities as in SP-GAS. For phase assembly reject if the reference \(b\) is not the canonical selector majority, and in the active charts also reject if the signed reference is not the canonical nearest of \(u,u+\mathbf1\). Every true augmented configuration is represented in exactly one accepted chart. The probability of a wrong selector chart is bounded by its unrestricted relative weight
\[
  2^N q_t^{N/2}(1+q_b)^k(1+\kappa)^M.
\]
For an active chart the wrong signed majority similarly costs at most
\(2^k q_1^{k/2}(1+q_t)^N(1+\kappa)^M\). Here \(M\le D_0N\) and \(k\le N\le Ck\). Strengthen the fixed small-activity conditions so each bound is at most \(1/4\). This is possible since \(D_0\) grows polynomially in \(a,J\) while \(K\) can be increased after them. The empty configuration alone gives relative weight one. Consequently choosing a chart with probability proportional to \(H_{b,c}Z_{\rm gas,b,c}\) and restarting on a rejected majority has constant overhead. Approximate partition and sampling errors \(O(\epsilon)\) give \(O(\epsilon)\) output variation distance. After sampling occupied objects, sample touched private Boolean blocks conditional on their bridge events in the small polymers, complete untouched independent blocks, then sample the full physical ring given the Boolean word. [Chen et al., Theorems 5 and 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol145-approx-random2019/LIPIcs.APPROX-RANDOM.2019.41/LIPIcs.APPROX-RANDOM.2019.41.pdf)

For example take a bounded-degree simple expander \(H\) and \(R\) signed equality copies per edge with all edge signs zero. Add the ternary clause \(x_i\lor x_j\lor z_e\) on each edge \(e=ij\), with a private \(z_e\). The all-one core leaves every \(z_e\) free, giving at least \(2^{|E(H)|}\) satisfying words. The residual degree per core bit is at most the expander degree; choose \(R\) large enough. Adding the two contradictory units on each private \(z_e\) gives a connected constant-gap NO family with the same core. The source incidence graph in both cases contains the expander as a minor and has unbounded treewidth by its linear balanced-separator bound. The named physical probability has its IS decision gap on these examples, and the sampler estimates it uniformly at fixed bounded occurrence and field strengths. The source decision itself is easy on this class by testing both core patterns and solving the bounded private components. The additional result is sampling the full positive law, including energetically defective configurations, on a high-width nonlinear source with growing solution entropy.

## SC-SUBMOD. Exact recognition of an extensive source margin under every private boundary

The polymer proof also works on sources having no heavy equality constraints. Let \(V(x,z)\) count the violated **original source clauses**, with core variables \(x\) and private variables \(z\); after deleting the core require bounded private incidence components as above. Try, for example, the all-variable core and every core consisting of variables above an occurrence threshold, then verify the test below. A supplied candidate core can be tested directly. Fix a uniform positive rational \(\tau\). The desired certificate is one reference \(c\) for which
\[
             V(x,z)-V(c,z)\ \ge\ \tau\,d_H(x,c)
                      \quad\hbox{for every }x,z. \tag{1}
\]

For a source of width at most three one can decide if a gauge of its variables makes the entire violation function submodular. Expand the multilinear polynomial for each clause-violation indicator and collect terms. The discrete mixed derivative in coordinates \(i,j\) is affine in the other variables; its minimum and maximum on the cube follow by summing the negative or positive linear coefficients. If it has both signs, no gauge can make it always nonpositive. For each nonzero derivative with one sign, require its sign to become negative under the parity of flips at \(i,j\). Solve these binary pair constraints. Flipping other coordinates only permutes the assignments at which the derivative takes its values. Thus the test is necessary and sufficient and handles cancellations between clauses.

In a successful gauge, use set order on core and private bits. A minimizer on the core with the private bits fixed at zero supplies the only possible candidate \(c\) if (1) holds, since a successful candidate is its unique minimizer. For this candidate (1) is equivalent to the following two restricted inequalities:
\[
\begin{aligned}
 V(c\cup P,\mathbf1)-V(c,\mathbf1)&\ge\tau|P|
              &&(P\subseteq X\setminus c),\\
 V(c\setminus Q,\mathbf0)-V(c,\mathbf0)&\ge\tau|Q|
              &&(Q\subseteq c).
\end{aligned}
\]
Necessity is immediate. For sufficiency start from \((c,z)\) and first remove \(Q\). Submodular diminishing returns means that the cost of removing \(Q\) is at least its cost at the minimum private boundary. Next add \(P\): its cost at \((c\setminus Q,z)\) is at least its cost at \((c,\mathbf1)\). The two bounds add to (1). Each test is a submodular minimization after subtracting a modular function. The removal test may use the remaining subset \(c\setminus Q\) directly. With the initial minimization this is a deterministic polynomial test from the raw clauses. A change of coordinates preserves Hamming distance, and the certificate can be translated back to the original source convention. [Schrijver’s submodular minimization theorem](https://doi.org/10.1006/jctb.2000.1989)

Use two selector charts: the passive original-zero core and the active translated-back \(c\). Neither chart needs a source-majority cap. In the active chart the gate-summed isolated comparison at fixed private source word costs at most \((2^{D_x}\lambda^\tau)^{|D|}\) by (1) and the exact \(G_1\) bounds. This remains true after summing the private variables. The passive and selector comparisons and the bridge expansion are unchanged. The polymer sampling and chart rejection proof therefore gives a polynomial randomized full sampler at fixed strengths. This uses the source marginals' stability under *every private boundary*; an energy bound verified on ground states alone does not justify that integration.

An example with no binary equality edges uses a periodic square grid of core variables. At each edge \(ij\) introduce a private \(z_e\) and the local source violation function
\[
              f_e(x_i,x_j,z_e)=(1-x_ix_j)(1+z_e).
\]
Realize it by including the ternary clause excluding each local triple with multiplicity equal to its value \(0,1,2\). The resulting nine clauses per edge have a genuinely cubic aggregate. Its pair derivatives are \(-(1+z_e),-x_i,-x_j\), so the full sum is submodular. From the all-one core each flipped set of vertices removes at least \(2|D|\) fully-one edges (each vertex has degree four and each edge has two ends), and every affected edge increases the cost by at least one at every fixed \(z\). Thus (1) holds with \(\tau=2\). Core variables have 36 raw occurrences and private ones nine. The all-one core permits every private bit, giving \(2^{|E|}\) satisfying words. Adding opposite unit clauses on every \(z_e\) adds a constant to the aggregate violation energy and yields a connected NO family of violation fraction at least \(1/11\), preserving the same certificate. The source grid has unbounded treewidth without uniform edge expansion. The polynomial full sampler handles both stationary named-probe intervals on this fixed-strength family.

The checker verified all 16 local gate factors, 288 pointwise and private-summed source defect bounds, 320 exact comparisons of the full submodular margin with its two boundary tests, and 64 nonlinear edge examples. [Checker](../experiments/signed_source_core_sampling.py)
