# Leaving the empty signed-star current in one collective update

Gaussian elimination on a random set of actual pivots takes the positive closed-current chain from the empty word to at least $N/8$ occupied pivots in one update with probability $`1-e^{-\Omega(N)}`$. Here $N$ counts the exterior variables of the complete folded SAT reduction. A small change in the activity makes the dimension argument work and preserves a decision gap for the physical one-pivot observable. The signed character averaged over this update has an exact input-only interpretation. It equals the indicator that the selected parity equations admit a common word.

The classical graph analogue samples an even subgraph uniformly from the cycle space of a random-cluster bond set. Grimmett and Janson treat the graphic case in their published *Random even graphs*, Electronic Journal of Combinatorics 16 (2009), R46, preprint v3 of March 25, 2009. The calculation below proves the coupling directly for these binary matrices, and evaluates its first update and its signed conditioning on the SAT image. [Primary source](https://arxiv.org/abs/0709.3039v3)

## A positive transition with an extensive first draw

On a successful print recover its $P$ original pivots, $N=P/59522$ exterior names and signed matrix $C$. Its binary reduction $B$ has sixty distinct exterior names per row. The all-odd four-residue word $`{\bf1}+2x`$ misses the target two on the support of $Bx+h$, with $`h_i=1+(C{\bf1})_i/2\bmod2`$. Put $`K=\ker B^\top`$ and assign weight $`u^{|d|}`$ to each $`d\in K`$. The old activity $131071/8589803521$ gives $`uP< N`$. For this test choose $`u=2^{-15}`$ and put $`\lambda=\log[(1+u)/(1-u)]`$. The physical sign-balanced prefix statistic $J$ of the parent proof still obeys
```math
 \text{good YES: } J<30\cdot2^{-50}+2\lambda<0.000124,\qquad
 \text{good NO: } J>0.4965-\frac{\log 2}{59522\lambda}>0.30.
```
Indeed the parent telescoping proof works at every positive $`\lambda`$, and $`2u\le\lambda\le 2u/(1-u)`$. A $0.01$-accurate mismatch sampler at the new activity would still give a randomized SAT decision. [Physical observable, actual sign path and verifier](one-weak-parity-marginal-on-a-sign-balanced-path-between-sat-prints.md)

From $d$, retain every occupied row and add each absent row independently with probability $u$, obtaining $S$. Draw $d'$ uniformly from $`K_S=\{e\in K:\mathop{\mathrm{supp}}\nolimits(e)\subseteq S\}`$ by taking fair independent coefficients of a Gaussian kernel basis. For the joint law with unnormalized mass
```math
 {\bf1}_{d\in K_S}u^{|S|}(1-u)^{P-|S|},
```
the two updates are exactly the two conditional laws. Summing over $S$ gives $`u^{|d|}`$. Swapping $d,d'$ leaves their stationary joint law invariant, proving reversibility. Each step uses polynomial time on every input.

From any start, $S$ contains a coupled independent Bernoulli-$`u`$ set. Its mean size exceeds $1.81N$. The elementary multiplicative Chernoff bound gives $`|S|\ge 3N/2`$ except with probability at most $`e^{-N/50}`$. Conditional on that event, $`k=\dim K_S=|S|-\mathop{\mathrm{rank}}\nolimits B_S\ge N/2`$. A $k$-dimensional binary linear space has $k$ coordinates whose projection is a bijection with the $k$-cube. Its uniform word therefore has weight at least a coupled $`\mathrm{Bin}(k,1/2)`$, which is at least $N/8$ except with probability $`e^{-N/32}`$. This removes the sparse-start barrier for bounded-batch current moves. A fixed uniform sample of $`\lceil26N/25\rceil`$ rows also has $`k\ge N/25`$ deterministically, producing weight at least $N/100$ except with probability $`e^{-N/400}`$. The latter is a single proposal with a different support law. Neither estimate supplies a mixing-time bound. [Earlier barrier and target positive law](open-current-excursions-on-the-complete-signed-star-lift.md)

## The exact signed observation

Character orthogonality on $`K_S`$ gives
```math
  \mathbb E[(-1)^{h\cdot d'}\mid S]
    = {\bf1}\{B_Sx=h_S\ \text{is feasible}\}.
```
If the affine system is inconsistent, a dependency with odd $h$-parity pairs each shortened current with a current of opposite sign. In the feasible case every sign equals one. Gaussian elimination calculates the conditional expectation and, on success, returns an exterior word.

From the empty state write $`H_h(u)`$ for the feasibility probability. For any fixed word missing a fraction $`\delta`$ of all rows, the probability it fits the independent support is $`(1-u)^{\delta P}`$. A union over all $2^N$ words shows that the probability *any* fitted word has full agreement below 51% is at most $`2^N(1-u)^{0.49P}\lt e^{-P/320000}`$. On good NO every word misses more than $0.4965P$, giving $`H_h(u)\lt e^{-P/300000}`$. Good YES supplies an honest word missing fewer than $`\epsilon_0P`$ for $`\epsilon_0=30\cdot2^{-50}`$. This only gives $`H_h(u)\ge(1-u)^{\epsilon_0P}`$. A uniform inverse-polynomial lower bound on $`H_h`$ on the good YES image would suffice to recover a passing native word by repeating the proposal. The obtained $x$ gives the all-odd physical colors, optimized pivot bits and the canonical fill of the original printer. Repeating inside a fixed successful reduction before amplifying over independent reductions handles the latter's constant error. SAT bit self-reduction with final verification gives SAT in RP under that additional premise. [51% recovery theorem and good reduction event](rounding-four-residue-signed-star-profiles-on-the-complete-folded-sat-test.md)

At positive equilibrium $S$ has mass proportional to $`u^{|S|}(1-u)^{P-|S|}2^{|S|-\mathop{\mathrm{rank}}\nolimits B_S}`$. Equivalently, put $p=2u/(1+u)$ and tilt Bernoulli-$`p`$ row sets by $`2^{-\mathop{\mathrm{rank}}\nolimits B_S}`$. Conditional on feasibility, draw $x$ uniformly from the affine solutions on $S$. The joint weight of a compatible pair $(S,x)$ is then proportional to $`p^{|S|}(1-p)^{P-|S|}`$. Summing over subsets of the satisfied rows gives $x$ precisely the Gibbs weight $`(1-p)^{|Bx+h|}=e^{-\lambda|Bx+h|}`$. Thus the equilibrium feasibility probability is $Z(h)/Z(0)$. The mismatch at one addressed row is determined by linear algebra if its parity is forced and is a fair bit otherwise. The unexplained operation is efficient access to the correctly conditioned supports. Rapid positive mixing alone would leave the rejection probability to pay.

The accompanying [near-square transfer and connected controls](near-square-noisy-parity-subsystems-on-the-complete-signed-sat-lift.md) show that exact support feasibility can be exponentially rare on a sign-balanced, degree-matched, natively satisfiable family even when the numerical good-YES error bound holds. They also show which approximate subsystem answers would already recover native witnesses on the actual reduction. [Collective transition and input-only readers](../experiments/shortened_currents_and_sampled_star_equations.py) · [Exact finite laws](../experiments/check_collective_currents_and_near_square_signed_stars.py)
