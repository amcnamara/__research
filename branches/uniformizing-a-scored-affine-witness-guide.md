# Uniform witnesses from an arbitrary scored affine guide

Let \(W\) be an affine binary witness space of known cardinality \(M\), let \(U\) be uniform on \(W\), and let \(\mu\) be a guide supported on \(W\). Give the correction routine one origin \(o\in W\), independent draws from \(\mu\), its normalized point probabilities and the operation \(x+y=x\oplus y\oplus o\). For every known finite bound
\[
                     C(U,\mu)=\sum_{x\in W}\frac{1}{M^2\mu(x)}\le D
\]
there is an exact uniform witness generator using \(O(D)\) expected guide calls and point scores. At \(D\le1.01\) the routine caps at exactly \(1/M\), even with arbitrarily many severely underrepresented atoms. Its output is the affine sum of two retained guide words. Extra guide samples decide whether to accept it. The generator requires no witness basis, conditional guide sampler or score of the convolution.

The linear dependence on \(D\) is necessary for this oracle interface on a connected bounded-occurrence family, even allowing arbitrary proposed words and polynomially many point scores. A separate sufficient promise is any known \(\operatorname{TV}(\mu,U)<1/2\) bounded away from \(1/2\), allowing guide probabilities of zero. The endpoint \(1/2\) admits indistinguishable guides for different connected sources. [Single-suppressed-atom predecessor and connected base code](rare-witnesses-in-exact-balanced-physical-draws.md)

## Cap the guide and sum two words

Put \(g(x)=M\mu(x)\), so \(E_Ug=1\) and \(E_U[1/g]=C(U,\mu)\). Choose a cap \(t/M\). For \(D\le10/9\), take \(t=1\). For larger \(D\) take \(t=2/(3D)\). Define
\[
              a(x)=\min(1,g(x)/t),\qquad \kappa=E_U a.
\]
A fresh guide draw \(x\) retained with probability \(\min(1,t/g(x))\) has unnormalized mass \(t a(x)/M\), hence total retention probability \(t\kappa\). Repeating gives independent words \(Y\) with law \(A(x)=a(x)/(M\kappa)\). Only sampled words are used as denominators in this thinning step.

At \(t=1\), \(1-\kappa=\operatorname{TV}(\mu,U)\le\sqrt{D-1}/2\), by Cauchy–Schwarz under \(\mu\). In particular \(\kappa\ge19/20\) at \(D\le1.01\) and \(\kappa\ge5/6\) at \(D\le10/9\). For the other cap, \(g(1-g/t)_+\le t/4\) pointwise implies \(1-\kappa\le tD/4=1/6\). Thus all these calibrations guarantee \(\kappa\ge5/6\).

Propose \(z=Y_1+Y_2\) from two independent capped draws. Its probability relative to \(U\) is \(b(z)/\kappa^2\), where
\[
                         b(z)=E_U[a(y)a(z+y)] .
\]
A new \(Y\sim A\) and the rational coin of probability \(a(z+Y)\) give a coin with success probability \(p_z=b(z)/\kappa\). The failure probability \(q_z=1-p_z\) satisfies
\[
              q_z=E_A[1-a(z+Y)]\le(1-\kappa)/\kappa\le1/5.
\]
Every remaining probability is computed from known rational scores or independent draws of this coin. Neither \(\kappa\) nor \(b(z)\) is supplied. The independent guide samples and fresh random bits for the acceptance test are essential.

Accept immediately on heads of a fair coin. On tails use the bounded Bernoulli factory that returns heads with probability \(q_z/(1-q_z)\). The overall acceptance at \(z\) is \(1/(2p_z)\). Therefore the probability of proposing and accepting each named \(z\) at one trial is
\[
               \frac{b(z)}{M\kappa^2}\,\frac{1}{2p_z}
                     =\frac{1}{2M\kappa}.
\]
Repeat the trial on rejection. This identity gives the exact output law on all \(M\) witnesses. Near-unit guides with positive and negative nontrivial Fourier coefficients are included. A guide with a positive coefficient \(0<\lambda<1\) already rules out exact correction by taking a finite random number \(K\) of independent affine summands when \(K\) is independent of the guide draws. The corresponding output coefficient is \(E[\lambda^K]>0\). [Executable correction](../experiments/uniformizing_scored_affine_witness_guides.py)

## Calls, bits and the total-variation endpoint

The existing odds factory uses an exact \(2q\) coin. If that coin fails, return zero. If it succeeds, use a fair bit to return one or repeat. Its success probability \(h\) satisfies \(h=q+qh\). The implemented \(2q\) factory starts with scale \(c=2\), slack \(\eta=1/2\), height \(H=128\) and position one. At a walk step move up with probability \(1/(1+c)\), down with probability \(cq/(1+c)\) and otherwise stay. At zero return one. On reaching \(H\), continue with probability \((1+\eta/2)^{-H}\), multiply \(c\) by \(1+\eta/2\), halve \(\eta\) and double \(H\), keeping the current position. A failed continuation returns zero. The harmonic function \((cq)^i\) at position \(i\) agrees across both exits, including the change of scale at the top. Termination and the cost bound below justify the identity. [Linear factory of Huber](https://arxiv.org/abs/1308.1562) · [Implemented rational walk and acceptance coins](../experiments/known_parent_xor_gas.py)

At every level \(c\le2e^{1/2}<10/3\), so for \(q\le1/5\) the walk has upward drift \((1-cq)/(1+c)\ge1/13\). Its expected time to hit an endpoint is at most \(13H\), by stopping the drift inequality first at a finite time and then taking the limit. Each level is continued with probability at most \(1/33\), since \(H\eta\ge64\). Summing the doubled heights bounds the expected number of underlying \(q\) calls per \(2q\) coin by \(13\cdot128\cdot33/31<1800\).

Given \(z\), the expected number of such scaled coins in the fair-or-odds acceptance test is \(1/(2p_z)\). Under the candidate law \(E[1/p_z]=1/\kappa\). A trial succeeds with probability \(1/(2\kappa)\). Each fresh capped word takes \(1/(t\kappa)\) expected guide draws. Summing over independent trials gives
\[
        E[\text{guide draws}]\ \le\ (4+1800/\kappa)/t .
\]
This is less than 1900 for \(D\le1.01\) and at most \(3246D\) for all \(D\ge1\). Each guide draw needs one point score, and each probe needs at most one additional translated score. The same order applies to score calls.

More generally a known total-variation bound \(v<1/2\) permits \(t=1\), \(\kappa\ge1-v\) and \(p_z\ge L=(1-2v)/(1-v)>0\). If \(L<4/5\), put \(\beta=L/2\). With probability \(\beta\) accept immediately. Otherwise use a linear factory of scale \(c=1/(1-\beta)\) on \(q_z\). On its success repeat this acceptance test, and on failure reject the candidate. The continuation probability is precisely \(q_z\), so acceptance equals \(\beta/p_z\). The trial now puts mass \(\beta/(M\kappa)\) on each word. The linear factory has uniform slack \(\eta=(L-\beta)/(1-\beta)>0\), which the algorithm computes from the promise.

At level \(j\) of this general factory the scale stays below \(2e\), the slack is at least \(\eta/2^j\), and the height is \(2^j\lceil64/\eta\rceil\). The walk takes \(O(4^j/\eta^2)\) expected steps conditional on entering that level. Its probability of being reached is at most \(33^{-j}\). The rational scales there have bit length polynomial in \(j\) and in the supplied bound's encoding, by multiplying the \(j\) rational gains. This proves expected polynomial bit work in the input size and \(1/L\), with constant expected guide calls at each fixed \(v<1/2\). For the moment calibration the corresponding overhead is polynomial in \(D\) and the bit size. These assertions take independent draws and rational point scores of polynomial bit cost as inputs. [Odds factory](../experiments/exact_padded_old_transfer.py) · [Exact controls](../experiments/check_uniformizing_scored_affine_witness_guides.py)

## Connected sources that price access to a rare coset

Start with a homogeneous connected affine ternary source with solution space \(H_0\) on \(n\) named sites. For each \(i\) on a cycle of \(k\ge3\) cells add five sites \(y_i,r_i,s_i,t_i,w_i\). Impose homogeneous parity on every triple of \(\{r_i,s_i,t_i,w_i\}\). The four-by-four matrix is \(I+\mathbf 1\mathbf 1^{T}\), whose square over the binary field is \(I\), so all four sites are zero. Add \((y_i,y_{i+1},s_i)\) as an even triple. All the \(y_i\) share one free bit. Add one fresh bridge \(b\) with even triple \((x_1,y_0,b)\), where \(x_1\) is a base variable. Print each parity with its four proper ternary clauses. Finally a hidden string \(J\in\{0,1\}^k\) determines which of the named \(y_i,r_i\) to exchange in the whole print, including the bridge. Every source is connected and all ternary scopes are proper. [Literal constructor](../experiments/uniformizing_scored_affine_witness_guides.py)

For the added free bit zero, all tag sites vanish and \(b=x_1\). They give the same subspace \(H\) for all \(J\). For free bit one exactly one member of each named pair is one and \(b=1-x_1\). This gives \(2^k\) pairwise disjoint sets \(S_J\) of size \(|H|\), each an outer coset. The witness space of print \(J\) is \(H\cup S_J\). Its size \(M=2|H|\) and the all-zero origin are public. The maximum original occurrence is constant when that of the base is constant. The new minimum distance is at least the lesser of the base distance and \(k\). Taking \(k=n\) on the connected positive-rate, positive-distance base gives both properties on the actual \(n+5k+1\) named raw sites. Elimination on a given printed system recovers a basis and gives an independent uniform witness generator. [Connected base and distance proof](rare-witnesses-in-exact-balanced-physical-draws.md#linear-edit-budgets-on-a-connected-proper-source)

Let the guide give total mass \(1-e\) uniformly to \(H\) and \(e\) uniformly to \(S_J\), with \(0<e\le1/2\). Its exact reverse moment is \(D_e=1/[4e(1-e)]\). Give the oracle algorithm \(H\) and its basis for free. Its only information about \(J\) comes from guide draws and normalized point scores. It may query arbitrary ambient words and report any computed word. For uniform random \(J\), let \(\overline T,\overline S\) be its expected numbers of draws and scores. For any positive integer \(B\), the probability of reporting a point of \(S_J\) is at most
\[
            e\overline T + (B+1)2^{-k}+\overline S/B .
\]
Indeed the probability of seeing an outer guide draw before stopping is at most \(e\overline T\) by summing conditional expectations at fresh draws. Truncate at \(B\) scores, with error at most \(\overline S/B\). Couple the remaining computation to one receiving only common draws, common scores on \(H\) and zero scores elsewhere. Until the first query in \(S_J\) these responses agree on the event of no outer draw. Each of the first \(B\) queries on the common transcript and a final guess test at most one of the \(2^k\) possible outer cosets. Their union gives the middle term. For a pathwise score cap \(B\) the last term can be dropped.

An exactly uniform witness lies in \(S_J\) with probability \(1/2\) on every print. If \(\overline S\) is polynomial in \(k\), take \(B=\lceil2^{k/2}\rceil\). Some print then requires \((1/2-o(1))/e=\Omega(D_e)\) expected guide draws. In particular one can take \(1/e\) growing polynomially and match the upper order with polynomially many score probes. At \(e=0\), the guide itself and every point score are identical for all \(J\), while its total variation from each \(U_J\) is exactly \(1/2\). Even unlimited calls cannot give the correct uniform law on every such space through this interface.

The same event prices the full calibrated seven-window target when the proposal chooses its named original report through these oracles and its completion preserves that report. The target gives \(S_J\) mass at least \(1/2-o(1)\), by the equal maximizing fibers and the bound on total nonmaximizing mass. With pathwise caps \(T,B\) on calls and scores, some \(J\) has full reverse second moment at least
\[
                  \frac{(1/2-o(1))^2}{eT+(B+1)2^{-k}} .
\]
For \(e=2^{-k}\) the moment is exponential at polynomial budgets. The native printer contains the hidden exchanges, so an algorithm that reads its equations during report selection has additional information. The calibrated upper bound uses the full physical print to complete its uniform witness. [Physical mass of named witness reports](rare-witnesses-in-exact-balanced-physical-draws.md#fair-proposals-nonmaximal-reports-and-exact-physical-draws)

## Physical completion and checks

Use the exact corrected witness as input to the balanced-template race. Conditional on a witness, that race samples its maximizing orientations uniformly and also prices positive nonmaximizing orientations. It takes a bounded expected number of independent uniform witness draws at fixed retained degree, then restores all named physical bits and microscopic colors by their actual conditional law. The composed full sampler has reverse moment one and \(O(D)\) expected guide calls, with expected bit work polynomial in the explicit print and \(D\). The many-rare-atom fixture uses \(M=2^{4h+8}\), with \(2^{3h}\) atoms each of probability \(2^{-h}/M\) and all other atoms sharing the remaining mass. Its reverse moment is at most \(257/256\) for every \(h\). [Exact two-sector completion](completing-uniform-witnesses-on-the-balanced-physical-template.md) · [Composed sampler](../experiments/uniformizing_scored_affine_witness_guides.py)

The checker prices 21,824 ordered pairs and 992 accepted atoms on nonradial, heavy-tailed and partially supported finite guides. It tests both signs of the Fourier coefficients, both reciprocal branches and rational first-exit identities for the underlying walk. At \(h=42\) it produces uniform witnesses with \(2^{126}\) rare atoms in a space of size \(2^{176}\). On 344 literal switched sources it checks the complete solution count by elimination, the disjoint outer cosets and 425,216 actual clause evaluations. Three connected extensions on 247, 373 and 499 sites have native raw distances 8, 9 and 10. The physical controls exercise a 131,042-bit production maximizing orientation, 144 named output addresses, 340 normalized microscopic masses and eight full draws on a 48-row dispersed miniature. [Reproducible controls](../experiments/check_uniformizing_scored_affine_witness_guides.py)

    python3 -B experiments/check_uniformizing_scored_affine_witness_guides.py
