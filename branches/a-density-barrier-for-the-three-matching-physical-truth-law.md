# A density barrier for the truth variables under three physical matchings

There is a deterministic sequence of connected, satisfiable signed ternary formulas on \(n\) variables, with bounded occurrence and three distinct variables per clause, for which the following holds. Apply the three binary matchings directly to the list of \(m\) clauses on the unsigned \(K=36m\) parity path. At every original fixed strength and every private-edge order, the conditioned physical target assigns probability at least \(1-2^{-17m}\) to old assignments with strictly fewer than \(m/16\) failed clauses. Start instead with an independent fair old word and draw every other variable from its **exact physical conditional** given that word. For any prescribed sequence of invariant kernels changing at most \(\lfloor n/6\rfloor\) old coordinates per step, the probability of ever producing a pass through \(T\) steps is at most
\[
              2e^{-n/20000}+(T+1)2^{-2m/5}.
\]
The reporter can choose the step after seeing the trajectory and change up to \(\lfloor n/3\rfloor\) more old bits. More generally **moves of up to \(\lfloor n/4\rfloor\) bits followed by \(\lfloor3n/8\rfloor\) reporting edits** have the same bound with \(2^{-m/50}\) in place of \(2^{-2m/5}\). Each kernel may refresh every auxiliary, depend on the input and current state, and be nonreversible. The same bound holds for a walk on the exact old-word marginal alone. A schedule drawn independently of the trajectory is covered by conditioning on it.

Both the initialization and a contrasting global invariant update have expected-polynomial implementations. Counting literal polarities gives a perfect assignment on this family. From the same fair start the global update returns it with probability at least \(1-2e^{-n/20000}-2^{-41m}\). This is a one-step verification guarantee. The distribution of the resulting word can still differ substantially from equilibrium. Generating the appropriate global choices for general signed inputs remains open.

Two prescribed invariant updates suffice with a worst-case cap of \(\lfloor0.27n\rfloor\) bits per update. From fair initialization they return the perfect assignment except with probability \(2e^{-n/2000000}+2^{-m/25}+2^{-41m}\). Thus the critical jump fraction for polynomial-horizon passage on this family lies between \(0.25\) and \(0.27\), with exponential failure at the lower endpoint and an executable two-step guarantee at the upper endpoint.

## Printing the old clauses

Take a square \(n=s^2\ge100000\), the degree-eight Margulis–Gabber–Galil multigraph with loops and multiplicities, and its lazy transition \(H=(I+A/8)/2\). Each row has 16 labeled choices. Write \(P=H^{256}\), \(D=16^{256}\), and \(\Pi={\bf1}{\bf1}^{T}/n\). The established \(5\sqrt2\) bound for the unnormalized adjacency, and laziness, give \(\|P-\Pi\|\le\ell=(19/20)^{256}\). The implementation uses the same four positive generators as the formal spectral theorem, adds their inverses and includes the eight holding choices. [Karayel, *Expander Graphs*, Archive of Formal Proofs, 2023, theorem mgg_numerical_radius](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html) · [Prior use of lazy powering](verifier-walk-marginals.md)

For each ordered triple of distinct vertices \(a,b,c\), repeat a group of ten clauses \(D^2 P_{ab}P_{bc}\) times. Nine clauses in the group are \((\neg a,\neg b,c)\) and one is \((a,b,c)\). Multiplicities denote ordinary repeated printed rows. The true word sets every variable to one. Before deleting collisions, each variable contributes \(D^2\) paths in each of its three roles, giving at most \(30D^2\) signed occurrences per variable. Every original nonloop edge \(a,b\) occurs in a proper walk, since \(P\) allows \(b\) to reach a third vertex within 256 lazy steps. Hence clause incidence is connected. The three matchings have simple cubic union by the occurrence construction. This occurrence bound is a very large fixed constant. The printer emits integer multiplicities so that finite checks need not materialize the repeated list. [Three-matching encoder and simple cubic geometry](the-first-path-bit-from-three-binary-matchings.md)

Let \(p\) be the fraction of ones in an arbitrary old word. For three independent uniform vertices the expected fraction of failed rows is
\[
 g(p)=\{9p^2(1-p)+(1-p)^3\}/10=(1-p)(10p^2-2p+1)/10 .
\]
For the stationary two-step \(P\) walk the probability of a prescribed three-bit pattern is \(\langle f,P\,\mathrm{diag}(h)\,Pj\rangle\) in uniform \(L^2\), for the respective bit indicators \(f,h,j\). Replacing the two transitions by \(\Pi\) changes this by at most \(2\ell\), by telescoping contractions. The collision probability \(\tau\) is bounded by \(2\,\mathrm{tr}(P)/n+\mathrm{tr}(P^2)/n\le3/n+2\ell+\ell^2\). Conditioning on the three vertices being distinct changes the probability of any event by at most \(\tau\). Applying this to each signed row type gives, simultaneously for every word \(x\),
\[
  |F(x)/m-g(p)| < 10^{-4},\qquad m=10nD^2(1-\tau)\ge20n.
\]

On \([0,1/4]\), \(1-p\ge3/4\) and the quadratic factor in \(g\) is at least \(9/10\). On \([1/4,8/9]\) its only interior stationary point as a cubic is a maximum. Both endpoints exceed \(1/16+10^{-4}\). A pass therefore needs \(p>8/9\). On \(I=[5/9,13/18]\) the smaller endpoint value of \(g\) exceeds \(0.132+10^{-4}\). On \(J=[0.495,0.505]\) the function increases and its endpoint values lie inside \((0.12+10^{-4},0.126-10^{-4})\). Thus \(F(z)\ge0.132m\) on \(I\) and \(0.12m<F(x)<0.126m\) on \(J\). All constants are checked with rational arithmetic.

## The physical mass of the intervening densities

For a fixed old assignment let \(d_i(x)\) be the number of true literal positions in its \(i\)th clause. The exact physical mass \(W(x)\), in common units, satisfies
\[
 B(x)\le W(x)\le \Phi B(x),\quad
 B(x)=\sum_b a_b\prod_{i=1}^{m}(d_i(x)+e_b),\qquad
 0<e_b=q_b^4\le2^{-356},\quad \Phi<2^{36m/1200}.
\]
Here \(a_b>0\) includes the homogeneous selector weight and \(q_b^{26m}\). Summing clause choices includes choosing none for a true clause. The two inequalities hold for an entire fiber by summing the pointwise syndrome bounds. The established strict-verifier estimate follows by comparing every high-loss word to a perfect assignment. [Clause-choice identity and verifier probability](the-first-path-bit-from-three-binary-matchings.md#evidence-probability-and-verified-generation) · [Uniform physical envelope](sat-from-equal-weight-words-in-three-binary-matchings.md)

At a fixed \(x\) of density in \(J\), each \(z\) of density in \(I\) has chart-weight ratio at most \((3+e_b)^m e_b^{0.006m}\). Each satisfied factor in the denominator is at least one and each failed factor is \(e_b\). Use this ratio within each chart, sum over the charts, and apply \(\Phi\) only in the numerator. Since \((3+2^{-356})^5<2^8\), summing over the possible strip words gives
\[
 \frac{\mu(I)}{\mu(x)}
 \le 2^{n+(36/1200+8/5-356\cdot0.006)m}<2^{-2m/5}
\]
for the normalized marginal \(\mu\). This comparison holds even if neither chart dominates uniformly over the strip.

At start \(x\), its exact microscopic conditional is dominated by the stationary law divided by \(\mu(x)\). Invariance preserves that pointwise domination through every step. At each prescribed time the chance to be in \(I\) is at most the displayed ratio. A union bound pays \(T+1\); Hoeffding's inequality on the fair start pays \(2e^{-n/20000}\) for densities outside \(J\). A step of at most \(\lfloor n/6\rfloor\) cannot jump over the closed strip, whose width is \(1/6\). Until the strip is hit, the density is strictly below \(5/9\). Even \(\lfloor n/3\rfloor\) final edits leave it below \(8/9\). This proves the probability statement, including arbitrary stopping and edit selection. Independently initiated attempts, or attempts with a fresh fair start and the stated conditional guarantees given their past, cost a factor of at most their number \(R\). For any reported full proposal \(Q\), projection onto the verified event and Cauchy–Schwarz give
\[
  \sum_\omega \frac{\pi(\omega)^2}{Q(\omega)}
  \ \ge\ \frac{(1-2^{-17m})^2}{R[2e^{-n/20000}+(T+1)2^{-2m/5}]}.
\]
Here the final auxiliaries can be drawn by any rule. The assumption of exact conditional initialization pertains to the microscopic walk.

To extend the radius to \(n/4\), retain the multiplicities of the true positions. Under independent vertices the fractions of clauses having two and three true literal positions respectively are
\[
 v_2(p)=[9(1-p)^3+21p^2(1-p)]/10,\qquad
 v_3(p)=[9p(1-p)^2+p^3]/10 .
\]
For the actual proper list the fractions differ by at most \(3\cdot10^{-4}\) and \(10^{-4}\), by the same pattern bound. Both polynomials decrease on \([0.495,0.76]\): the numerator of the derivative of \(v_2\) is \(-27+96p-90p^2\), always negative; the convex derivative numerator \(9-36p+30p^2\) for \(v_3\) is negative at both endpoints. Write \(h_b(x)=m^{-1}\sum_{i:d_i>0}\log_2(d_i+e_b)\). In \(J\), the endpoint \(p=0.505\) gives \(h_b(x)>0.560\) by \(\log_2(3)>1.5\) and the two error bounds. Throughout the larger strip \(I'=[0.51,0.76]\), using \(v_2(1/2),v_3(1/2)\), \(\log_2(3+e_b)<1.6\) and \(\log_2(1+e_b)<10^{-4}\) gives \(h_b(z)<0.576\).

The two endpoints of \(I'\) now give \(F(z)/m\ge0.12604\); the upper endpoint of \(J\) gives \(F(x)/m<0.12585\). In fact \(m\ge1000n\) by the printed count. Thus
\[
 \mu(I')/\mu(x)
 <2^{m(0.001+0.03+0.576-0.560-356\cdot0.00019)}<2^{-m/50}.
\]
The strip width is \(1/4\) and \(0.51+3/8<8/9\). The same trajectory argument gives both the strengthened hitting result and its full second-moment bound.

## Drawing the complete physical law at a supplied truth word

This construction applies to every old signed list encoded by the three matchings. At fixed truth bits, the truth quartets and padding have unique parities. For each clause the twelve consecutive choice edges can be all ones, or have the quartet of one true literal set to zero and the other two quartets set to one. Each of the two to four possibilities for a satisfied clause is counted once. A failed clause has a single pattern. These tables and singleton pins describe the exact fiber. When applied to a guarded list, the supplied word must also include the switch and all its logical helpers.

More generally, take any partition of the decoded simple path into intervals of size at most \(s=12\), each with a nonempty parity table. Unmentioned edges are unrestricted singleton intervals. Path-edge order here is independent of the microscopic order on the ring. Use the marked-block sampler with its original selector and spacer rates \(\lambda,\theta\). A block has at most \(120s\) selector and \(1008sa\) spacer incidences. A host object touches at most two blocks or parent pins and hence at most \(2(s+1)\) parents. All the parents of **one interval together** meet at most that interval and its two adjacent intervals. The two initially touched objects consequently add at most six block zones in total, together with at most \(2(s+1)\) parent-pin zones. Each pin adds one selector and at most \(2a\) spacers. This bound also covers an initial parent pin, which meets at most two intervals. Add these conservatively to the previously proved local bound before joining parents. The resulting closed-neighborhood rate is at most
\[
 [\max(240s,120s+8)+720s+2(s+1)]2^{-96}
 +\frac{\max(2016s,32J+1008s+2+2/96)+6048s+4(s+1)}
 {700\cdot1024J}.
\]
The original integer coupling \(J\ge2\), and each branch decreases with \(J\). At \(s=12,J=2\) this is below \(0.068<1/8\). It follows that the original insertion bounds, component acceptance coins, canonical selector-majority test, and conditional microscopic decoration all apply. Summing up to \(2^{12}\) patterns per touched interval is a fixed cost. This gives exact expected-polynomial full draws and deterministic relative scores of the clamped mass and compatible complete atoms, including with rare pins. The original dispersed-block guarantee through four edges still applies independently. [Block sampler and parent neighborhoods](sampling-disjoint-tables-of-physical-path-parities.md#dependencies-at-arbitrary-separation) · [Original lower bound on the coupling](the-first-path-bit-from-three-binary-matchings.md#two-executable-full-physical-distributions) · [Interval implementation](../experiments/disjoint_xor_parity_blocks.py)

## One nonlocal, invariant update

Variable relabelings, independent polarity reversals and row permutations preserve the construction. To find its planted word \(u\), satisfy the less frequent literal of each variable. In canonical signs let \(A_v,B_v,A_v\) count the proper paths with \(v\) in its first, middle and last role, including multiplicities. The outer counts agree by reversibility. The negative occurrences exceed the positive occurrences by \(8B_v-2A_v\). Given the middle \(v\), the endpoints are independent draws from \(P_{v\cdot}\), giving
\[
 B_v/D^2\ge 1-2P_{vv}-(P^2)_{vv}\ge 1-3/n-2\ell-\ell^2>1/2.
\]
Since \(A_v\le D^2\), the polarity rule recovers every planted bit, and the signed clauses verify the word directly. In a changed polarity gauge the density statements above measure coordinates equal to \(u\).

From any \(x\ne u\) propose \(u\). From \(u\) propose a uniformly random old word, holding if it equals \(u\). On the edge \(\{x,u\}\), select the destination \(u\) with probability \(W(u)/(W(u)+2^n W(x))\) and otherwise select \(x\), in either direction. The factor \(2^n\) is the reverse proposal correction. Detailed balance holds since the proposal from \(u\) chooses each leaf with probability \(2^{-n}\). To implement the selection, take the two selector charts at each fixed truth word and multiply the two prefactors at \(x\) by \(2^n\). The exact positive chart selector chooses among these four charts. Repeat after a noncanonical majority and then draw the complete conditional at the selected word. The weighted stage selection gives the displayed probability, and the final conditional update preserves the full law. All four chart computations and the completion have expected polynomial bit cost. [Exact weighted choice and canonical rejection](../experiments/affine_physical_xor_path.py) · [Full implementation and small physical checks](../experiments/physical_truth_star.py)

For \(x\) in \(J\), the single witness \(u\) has all \(d_i(u)\ge1\). Consequently \(2^n W(x)/W(u)\le 2^n\Phi(3+2^{-356})^m2^{-356\cdot0.12m}<2^{-41m}\). This proves the one-step bound.

The same update works on any proper signed ternary source given a word \(u\) with \(F(u)\le m/32\). If the maximum occurrence is \(d\), fair bits give \(\mathbb E F=m/8\) and the bounded-difference sum is at most \(\sum_v d_v^2\le3dm\). Thus \(\Pr[F(x)<m/16]\le e^{-m/(384d)}\). On its complement compare the two clamped chart weights with \(F(x)-F(u)\ge m/32\), using \(n\le3m\) after dropping unused variables. The probability of staying at \(x\) is below \(2^{(3+0.03+1.6-356/32)m}<2^{-6m}\). A single such word suffices for an executable invariant move to pass with probability at least \(1-e^{-m/(384d)}-2^{-6m}\). The density-barrier construction supplies this word from the signs. On an arbitrary gap input obtaining the word remains a search task.

### Bounding both physical moves by 27 percent

Work in coordinates of agreement with the recovered \(u\). Let \(L=\lfloor0.7695n\rfloor\) and \(r=\lfloor0.27n\rfloor\). The first kernel connects words \(x\) in the band \(0.4995n\le i\le0.5005n\), where \(i\) is the number of agreements, to their extensions \(y\) of exactly \(L\) agreements. From the band, choose a uniformly random set of \(L-i\) current disagreements and correct them. From the shell, retain each of the \(L\) agreements by an independent fair bit and turn the others into disagreements. Hold if the proposed endpoint lies outside the band. Hold at states in neither set. Every permitted change has size at most \(r\). For a proposed pair with \(H=\binom{n-i}{L-i}\), the respective proposal probabilities are \(1/H\) and \(2^{-L}\). Select \(x,y\) with weights \(2^LW(x), H W(y)\) by the four-chart sampler. Multiplying by the corresponding proposal probabilities gives equal stationary flow in both directions.

For a band word, the same pattern estimates give \(F(x)/m>0.12482\) and \(h_b(x)<0.576\). For a shell word, \(L/n\in[0.7695-10^{-5},0.7695]\). On this interval \(0.12<F(y)/m<0.12417\) and \(h_b(y)>0.420\). These bounds follow by evaluating \(g,v_2,v_3\) at the endpoints with the previous three-bit errors; both multiplicity polynomials continue to decrease up to \(0.7695\). Consequently
\[
 \frac{2^LW(x)}{H W(y)}
 < 2^{m(0.001+0.03+0.156-356\cdot0.00065)} <2^{-m/25}.
\]
This holds for every proposed extension. For the second kernel use the star update with all edges of length greater than \(r\) deleted in both directions, converting their transitions to holds. Any shell word has distance \(n-L\le r\) from \(u\). Its loss exceeds \(0.12m\), so this step reaches \(u\) with probability at least \(1-2^{-41m}\) by the earlier star estimate. Hoeffding's inequality supplies the stated fair-start bound. In contrast, a single such move cannot pass from the band because \(0.5005+0.27<8/9\). The finite checks replay both proposal directions and the four-chart selection. [Bounded physical updates](../experiments/physical_truth_star.py) · [Rational margins and detailed-balance controls](../experiments/check_bounded_physical_truth_moves.py)

The finite construction checks enumerate every two-step labeled walk and every old word on a nine-vertex control, and test the full exponent 256 there with randomized signed relabelings. The asymptotic probability bounds use the spectral theorem and rational inequalities. Small physical controls compare interval masses, marked coefficients and complete sampled atoms to direct microscopic calculations. [Powered printer and density checks](../experiments/physical_truth_density_barrier.py) · [Fixed-word physical checks](../experiments/check_fixed_truth_parity_intervals.py)
