# Exact sampling equivalence on the fixed-activity apex graph

On the original complete marked-edge reduction, exact uniform sampling of the old satisfying words and exact sampling of the full physical Gibbs law reduce to each other with at most \(325/256\) expected oracle samples per output. Neither direction requires their number. There is consequently an oracle-free expected-polynomial sampler for the full physical law on **every NO input**, and for the full law conditioned on the dummy guard on every input. The missing constructor is on the satisfying words with the other guard value. [Physical graph and transfer factors](fixed-activity-apex-paths.md)

## A reference word pays for a rare correction

Orient the apex, let \(n\) denote the number of logical sites and write \(\ell=4m-C\) for the integer loss from the known optimum. The projected weight after dropping a common constant is

\[
 w(b)=f(b) U^{-\ell(b)},\qquad f(b)\in\{5,4R_L\},\quad 4\le f\le5,\quad U\ge64\,2^n.
\]

Let \(G\) be the \(S\ge1\) zero-loss words and fix the printed dummy \(b_0\in G\). Membership in \(G\) is checkable. Run independent trials using one uniform \(G\)-sample per trial.

- With probability \(64/65\) take the sampled word as the candidate, and accept it with probability \(f/5\).
- Otherwise require that the sampled word equal \(b_0\). If so, draw a uniform \(n\)-bit candidate, require it to have positive loss, and accept it with probability \(64\,2^n U^{-\ell}f/5\).

All acceptance probabilities are at most one. A specified word in either class is accepted in one trial with probability \(64w(b)/(325S)\). Since \(\sum_b w(b)\ge4S\), the expected trial count is at most \(325/256<1.27\). Given the endpoints draw the probe and each physical path interior by its exact transfer tables; toss a fair global orientation if required. All arithmetic uses polynomially many bits and comparisons of unbiased random bits with rationals. Equality with a dummy drawn from the oracle generates exactly the missing inverse normalization in the correction branch.

Conversely, take a full Gibbs sample, fix its orientation relative to the apex and extract the old word. Keep it only at zero loss, and then with probability \(4/f\). Each zero-loss word has the same retained mass. The normalization is at most \(5(S+2^n/U)\), so the reverse acceptance probability is at least \(4S/[5(S+1/64)]\ge256/325\). This conditional extraction gives the uniform **logical** word even though the path multiplicities depend on the guard.

A sampler with total variation error \(\eta\) per independent oracle call in either direction changes the accepted output law by at most \((325/256)\eta\), by coupling trials to the exact process until its first success or a disagreement. The altered trials still accept with probability at least \(256/325-\eta\). Exponentially decreasing trial tails allow a polynomial cutoff at any requested inverse-polynomial error. Standard uniform NP-witness generation with an exact NP oracle therefore gives an expected-polynomial oracle sampler. If SAT is in BQP, bounded-error simulation of its polynomially many adaptive queries, with amplification and a cutoff, yields arbitrarily inverse-polynomial total variation accuracy. The conditional converse uses the constant-gap probe. The external premise P=BQP would give P=NP once SAT in BQP is established. [Bellare, Goldreich and Petrank, SIAM Journal on Computing, 2000](https://csaws.cs.technion.ac.il/~erez/Papers/bgp.pdf)

For the NO promise substitute the known dummy for the sampler on \(G\): it is the only old optimum there. On a YES input the same procedure samples the distribution restricted to the dummy and all positive-loss words, because the evaluable loss test still excludes every other optimum. Its omitted unnormalized mass is exactly \(5(S-1)\). To condition on guard zero on either input, restrict the fair-bit draw to this guard, use its actual number of free bits in the factor \(64\,2^{n-1}\), and use the dummy as the sole optimum. These are genuine full physical samplers under their stated promises. In particular an accurate description of all the nonground errors does not distinguish the two input classes.

The independent finite controls check the distribution in both directions on all 256 old configurations of each of two examples and all 262,144 microscopic configurations of a small path-and-probe graph. [Checker](../experiments/guarded_ground_lift.py)
