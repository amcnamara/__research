# Interference controlled by all original clause failures

For a printed proper 3CNF let \(Y(x)\) be the vector of its individual clause-failure bits. Start the word register in \(|+\rangle^{\otimes N}\). While retaining the word, operate on ancillary registers using \(Y(x)\) as a classical coherent control. This permits any joint function of all failures, unlimited value queries, arbitrary ancillary quantum circuits, branching and normalized postselection on a positive-probability transcript. Finally apply Hadamards to the word and measure it. Every pre-Hadamard amplitude, including its unmeasured ancillary vector, is constant on each fiber of \(Y\). A pure scalar amplitude proportional to any specified complex function on the fibers is mathematically attainable by a bounded filter and postselection. Computational cost and postselection probability are separate requirements for an algorithm. This model includes interference over arbitrary subsets of clauses and arbitrary coefficients on the resulting branches. Earlier local constructions instead prepared relative-sign Fourier labels or interspersed transverse mixers. [Fourier-label erasure](native-fourier-erasure.md) · [Source phase and mixer circuits](quantum-source-advice.md)

## A complete proper-clause image with an exponential loss bound

Start with a proper bounded-occurrence gap formula \(F\) on \(m\) clauses with one selected old site \(a\) per clause and absolute NO threshold \(\gamma m\), \(0<\gamma<1/2\). Append a block to each clause. Its six fresh sites are \((r_j,y_j,z_j)\), \(j=0,1\). Six proper clauses on \((a,r_0,r_1)\) forbid the six tuples outside \((a,a,1-a)\). Two more clauses for each guard are
\[
 (\neg r_j\lor y_j\lor z_j),\qquad
 (\neg r_j\lor\neg y_j\lor\neg z_j).
\]
Thus an active guard requires \(y_j\ne z_j\). For every old word the minimum resulting loss over private bits is exactly its old loss. There are \(11m\) clauses, the degree of an old site increases by at most six per selected occurrence, and every private site occurs at most eight times. The fractional NO threshold becomes \(\gamma/11\); all counts below use the original absolute budget. No private site has a constant value across the valid local extensions of both old port values. A connected input incidence graph stays connected. [Source gap and occurrence assumptions](pinned-gibbs-clauses.md)

**Theorem.** Write \(B\sim\mathrm{Bin}(m,1/2)\). On every output of this reduction the probability of a measured word with at most \(s\) raw failures is at most \(\Pr[B\le s]\). In particular exact success is at most \(2^{-m}\), and success at the original threshold is exponentially small. The conclusion holds separately for every normalized residual-control branch. The initial state on the old sites and side information can even be arbitrary, as long as the private registers obey the following local subspaces.

For one guard let
\[
K=\operatorname{span}\{|0\rangle|++\rangle\}
 \;\oplus\; |1\rangle\otimes(\mathbb C^2)^{\otimes2}.
\]
When \(r=0\), the two guarded clauses always pass and all other reports are independent of \((y,z)\). Thus any operator on side information controlled by \(Y(x)\) commutes with the projector onto \(K\), including on an entangled input. The initial uniform private state belongs to every \(K\). In the measurement basis its image under the three Hadamards is
\[
K'=\operatorname{span}\{|+\rangle|00\rangle\}
 \;\oplus\; |-\rangle\otimes(\mathbb C^2)^{\otimes2}.
\]
Conditional on an odd measured pair \((y,z)\), its guard therefore has state \(|-\rangle\), giving probability one half for the required \(r=1\). Equivalently, the squared operator norm of the projection from \(K'\) onto \(\{r=1,\ y\ne z\}\) is \(1/2\).

Condition on any measured old word. Its selected site specifies the index of the required active guard in every block. The preceding private subspaces survive this conditioning. The valid-block projection, compressed to its two private guard subspaces, lies between zero and \(I/2\), since the active requirement already does. The compressed two-outcome measurements for distinct blocks act on distinct tensor factors. In their joint eigenbasis the number of valid blocks is a mixture of sums of independent Bernoulli variables of parameters at most \(1/2\), even for entangled initial blocks. Every invalid block costs at least one printed failure. This proves the stated tail. The one-half block constant is sharp for the subspace calculation. For the active guard prepare \(|1\rangle(|00\rangle-|11\rangle)/\sqrt2\) before Hadamards. Its pair is then always odd and its final guard unbiased. The difference of the two original guarded failure indicators is proportional to precisely this local filter on a uniform input. A uniform passive guard yields \(000\) after Hadamards.

## Coherent interventions on a superposition of sites

Allow a step to be a sum of operators that each act on at most \(d\) private blocks and arbitrarily on old sites and ancillary systems. A query controlled by a superposition of site addresses is one example. Between steps permit unlimited controls that commute with every block subspace projector, including the complete raw failure oracle. Let \(k\) be the sum of the per-step bounds \(d\) along the retained computation, with every adaptive history subject to the same bound.

Decompose the private space by which blocks are outside their two-guard subspace. The sectors are orthogonal. Acting on at most \(d\) blocks increases the maximum occupied sector weight by at most \(d\), including for a coherent sum over choices of the sites. Hence the premeasurement state is supported on sectors of weight at most \(k\), after arbitrary intermediate normalization. For a fixed exceptional set of size \(j\le k\), even granting it zero failures, the preceding tail bound holds with \(m-j\) fair trials. For a coherent combination use the triangle inequality after projecting onto the low-loss event and Cauchy--Schwarz on the sector norms. For \(0\le k\le m\) this gives
\[
 \Pr[V\le s]\ \le\
 \min\left\{1,\left(\sum_{j=0}^{k}\binom mj\right)
        \Pr[\mathrm{Bin}(m-k,1/2)\le s]\right\}.
\]
Mixed states follow by purification. For \(s\le\gamma m\) with fixed \(\gamma<1/2\), even \(k=o(m)\) yields exponentially small success. A sufficiently small positive linear fraction works too, by the displayed bound and binomial entropy estimates. The resource here counts the blocks directly modified along one term. A parallel product of source mixers can modify linearly many blocks in one circuit layer.

There is an exact conditional repair on the same image. Given any measured old word, set \((r_0,r_1)=(a,1-a)\), and set each private pair to \((0,1)\). This leaves exactly the old loss. These controlled writes also implement a reversible coherent extension from fresh zero registers. The theorem concerns the word measured directly after Fourier readout. Arbitrary postprocessing that regenerates private registers changes its conclusion. The old witness construction remains open.

## Hardness of certifying an exact output of a residual phase

For a full target word \(w\), the maximum conditional probability that a scalar global residual filter followed by Hadamards outputs \(w\) is
\[
 2^{-N}\sum_{s:\,Y^{-1}(s)\ne\varnothing}
       \frac{\left|\sum_{x:Y(x)=s}(-1)^{w\cdot x}\right|^2}{|Y^{-1}(s)|}.
\]
Indeed it is the squared norm of the orthogonal projection of the normalized Walsh character onto the space of functions constant on the fibers. Side registers do not improve it. It equals one precisely when every pair \(x,x'\) with the same report obeys \(w\cdot(x+x')=0\). Consequently the exact reachable words form a binary linear space. A colliding pair with opposite signs certifies nonmembership.

**Theorem.** Testing membership even for a specified coordinate vector \(w=e_b\) is coNP-complete on proper bounded-occurrence 3CNFs supplied with a satisfying assignment. This concerns the probability of the *entire Fourier output* equaling \(e_b\).

Given a bounded-occurrence proper 3CNF \(F(x)\), introduce a flag \(b\). For each old clause introduce \(t_e\) and print
\[
 (\neg b_e\lor \ell_1\lor t_e),\qquad
 (\neg t_e\lor\ell_2\lor\ell_3).
\]
For each \(z\) among the old \(x\)'s and the split variables \(t_e\), impose \(b_z\lor\neg z\). Print this binary as its two proper ternary extensions with a fresh padding bit and its negation. Use distinct flag copies for the \(b_e,b_z\), linked to the distinguished root \(b\) by a path of equalities. Each equality has two binary implications, each printed with the same two-clause padding construction and private padding. Size and occurrence stay bounded linearly and constantly, respectively. Setting all flags, old bits, split bits and padding to zero is a printed satisfying assignment.

Suppose two inputs have the same full raw report and opposite values of the root. Inductively their flags differ at every point on the path. In fact if the equality on the next edge failed in either input, its raw nonzero report would identify the oriented mismatch, hence the value of the current flag in *both* inputs. Thus both words satisfy each equality, and the flags are homogeneous. Every pin is inactive on the one-flag word. Equality of reports forces every pin on the zero-flag word to pass, setting all its old and split bits to zero. All its guarded and split clauses now also pass. The common report is therefore all zero, and the one-flag word exhibits a satisfying assignment of \(F\). Conversely any solution of \(F\) extends through the split clauses with all flags one and gives a collision with the publicly supplied zero-flag word. The parity \(x\mapsto x_b\) is therefore exactly recoverable from the raw failure vector if and only if \(F\) is unsatisfiable. Combined with the pair certificate this proves completeness. A rare collision can give an arbitrarily small shortfall from unit probability. The reduction prices exact reachability and supplies no constant promise gap.

There is an explicit polynomial-size phase for the approximate problem on this very image. If any copy edge fails, its report fixes its oriented endpoints. Every edge report says whether it is an equality or a mismatch on the realized word. Propagate from that known endpoint to recover the root. If no edge fails, the flags are homogeneous. A failing pin then certifies root zero, and if every pin passes a failing guard or split clause certifies root one. Return zero on the remaining all-zero report. This decoder \(d\) is wrong only on satisfying words with all \(L\) flag sites one, of uniform probability \(\varepsilon\le 2^{-L}\). The unimodular phase \((-1)^{d(Y(x))}\) produces the full word \(e_b\) with probability \((1-2\varepsilon)^2\), on YES and NO alike. Thus the exact reachability obstruction survives even on instances with an efficiently implemented exponentially accurate filter.

The [finite checker](../experiments/original_clause_interference.py) computes the compressed valid-block spectrum, checks the full raw Fourier measurement for entangled residual filters, tracks coherent sector exceptions and enumerates collision and phase-recovery controls on split proper sources.
