# The native loss conditional on the sockets seen before first polarization

November 29, 2026. Run the original repeated affine heat bath on a single random signed socket matching. At the first polarized fill, the inspected positions and their clone names give an exact conditional mean for **each orientation's full optimized native loss**. The computation takes polynomial time in the printed size and works at an arbitrary finite stopping time based on the inspected marks and the chain's independent randomness. Its conditional tail, uniform over those histories, is
\[
 \Pr\{|V_b-M_b|\ge hP\mid{\cal H}\}
 \le 2\exp[-h^2P/(15+10h)],\qquad b=0,1.                              \tag{1}
\]
Thus the first word passes with probability at least \(1-2\exp[-h^2P/(15+10h)]\) if one mean is below the strict cutoff by more than \(hP\). If both means are above the cutoff by more than this amount, passage costs at most \(4\exp[-h^2P/(15+10h)]\). The two private printers have exactly the optimized ordinary loss. This tests the unmodified, possibly adaptively selected, exterior. [Heat bath and first entrance](the-transition-into-first-polarization-on-the-genuine-folded-sat-lift.md) · [Ordinary and microscopic loss identity](local-degree-transfer-for-five-row-source-loss.md)

## Reading the uninspected sockets

Only the two designated pairs at an offered pivot need to be revealed to update the word. The same names are used if the pivot is offered again. Condition on the inspected positions and their named values, the independent transition randomness used to that point and the stopped exterior \(y\). The latter is computed from this history. Each remaining signed type pool is a uniform permutation of its remaining labelled sockets, independent across pools. This follows by successive sampling without replacement, with the next request chosen from the previous observations. Equivalently preassign an independent random permutation to every pool. Conditioning on a stopping rule determined by the revealed portion adds no restriction on any unseen suffix. The complete realized matching may be held fixed throughout execution. The conditional probability here averages the unrevealed part of the original randomized compiler.

For orientation \(b\), set an inspected slot's probability to one or zero according as its literal at \(y\) is false or true after that orientation. At an uninspected slot use the residual fraction of labelled sockets of its signed pool giving a false literal. The sixty types within a pivot are distinct. Its sixty bits therefore have independent conditional laws, including the deterministic slots. The product of the two probabilities in a row is its probability of being doubly false. For pivot \(e\) let \(K_{e,+},K_{e,-}\) count the independent indicators in its two banks. Multiplication of fifteen linear polynomials gives the two rational tail tables. The desired answer is
\[
 M_b=\sum_{e=1}^P\sum_{j=1}^{15}\Pr(K_{e,+}\ge j\mid{\cal H})
                                   \Pr(K_{e,-}\ge j\mid{\cal H}).
\]
This sums the mean of \(\min(K_{e,+},K_{e,-})\) separately over all pivots and respects arbitrary shared pools between pivots. The fractions have polynomial bit length. On a repeated frame, an uninspected pivot uses two ordinary tables. For an offered pivot delete its tagged pair from each table and shift the remaining count by the recorded deterministic bit. Grouping identical addresses and bits avoids enumerating all full microscopic clauses just to compute the mean.

## A tail bound with the exact socket quotas

In one residual pool the word flags form a uniformly permuted fixed multiset of zeros and ones. For increasing functions \(f,g\) on disjoint sets of positions, condition on \(j\), the count in the first set. The two functions are conditionally independent. By adding a uniformly selected one, the expectation of \(f\) increases with \(j\); on the complement the available count falls, so the expectation of \(g\) decreases. The covariance is nonpositive, by multiplying the differences of the two conditional expectations at independent choices of \(j\). The same covariance bound holds for decreasing functions by negation. Independent pools preserve this property: first apply it within one pool for each fixing of the other positions, then apply it to the resulting expectations as functions of those other disjoint positions. Deterministic inspected bits cause no difficulty.

Each optimized pivot loss increases in its own collection of false flags. Thus the exponential moment of the sum of the pivot losses is bounded above by the product of the individual moments, for either sign of its argument. This follows inductively since a product of positive increasing functions is increasing, and likewise for decreasing functions. Within a pivot, resampling one independent pair indicator changes the minimum by at most one. The independent-coordinate variance inequality therefore gives
\[
 {\rm Var}(\min(K_{e,+},K_{e,-})\mid{\cal H})
 \le\sum_{i=1}^{30}p_i(1-p_i)\le 7.5 .
\]
For instance, the resampling inequality follows by summing the conditional variances in the usual product-space martingale, with an independent copy at each site. Each centered pivot loss has absolute value at most fifteen. Applying the scalar Bernstein moment bound to the product proves (1). This proof also gives \({\rm Var}(V_b\mid{\cal H})\le7.5P\).

On a typical fixed *repaired* matching, formula (1) transfers as a joint statement about the chain and its prediction. For a fixed horizon stop at the first entrance, or at that horizon if none occurs. Each prescribed switch list preserves the signed-pool law. Take the union over the \(\exp[o(N)]\) registered lists before choosing the actual repair, then apply Markov's inequality to the resulting layout exception. At \(h=10^{-5}\) the exponent before this conversion is above \(3.96\cdot10^{-7}N\), with \(P=59522N\). A rate \(10^{-7}N\) still holds jointly at the first entrance on typical successful layouts. A union over up to \(\exp(10^{-8}N)\) horizons is also affordable. On typical YES layouts, division by the published \(0.05\exp[-4.31\cdot10^{-15}N]\) one-sweep passing-entrance floor keeps an exponential conditional tail given entrance or a passing entrance by any such horizon. Exact conditional independence of residual pools is for the original permutation experiment; the transfer handles the extra information used by the adaptive repair. [Layouts, history bound and one-sweep floor](the-transition-into-first-polarization-on-the-genuine-folded-sat-lift.md)

## A strict finite entrance near the cutoff

The same original-degree four-frame prototype and trajectory seeds as the first-entrance experiment give the following conditional means before closing the rest of the matching. Reported means are rounded to one hundredth of a row. The checker computes exact rational values.

| Seed | First sweep | Distinct pivots inspected | Ordinary mean | Complement mean | Ordinary score | Complement score |
|---:|---:|---:|---:|---:|---:|---:|
| 2620 | 1 | 2287 | 160727124.28 | 160727121.86 | 160712461 | 160706798 |
| 2680 | 3 | 7191 | 159714102.02 | 159714094.51 | 159711832 | 159707363 |
| 2685 | 13 | 30367 | 161298450.06 | 161298447.47 | 161298914 | 161293888 |
| 2703 | 16 | 36791 | 161990784.23 | 161990796.03 | 161990889 | 161996333 |
| 2705 | 3 | 6975 | 164465359.21 | 164465358.54 | 164471983 | 164464428 |

At seed 2620 both conditional means exceed 160709400, while the realized complement passes by 2602 rows. The other four verdicts agree with the signs of both conditional margins. Independent small checks summed all 1,296 layouts of four shared three-socket pools, with the inspected addresses and the stopped word depending on previous named observations. Both orientations agreed on all 49 resulting transcripts. A separate two-row-per-bank experiment evaluated 640 literal assignments with fixed and free tagged pairs. The five prototype runs replay 39,600 microscopic clause checks. These calculations give the loss conditional on the observed history. The distribution of the margins over genuine YES first entrances remains to be determined. [Conditional-mean calculator and literal replay](../experiments/predicting_native_loss_at_a_folded_socket_stopping_time.py)
