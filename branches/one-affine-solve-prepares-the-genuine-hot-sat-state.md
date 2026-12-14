# One affine solve prepares the full named Gibbs state on 2,667 genuine SAT temperatures

On the typical genuine matching and restriction event, one random subset of the included equations and one binary linear solve sample **all named sites** to total-variation error $`\exp[-\Omega_D(L)]`$ at every original temperature with index $0$ through $2666$. A uniform quantum circuit prepares their pure positive Gibbs amplitudes to the same exponential order in trace distance. Both guarantees hold simultaneously after any deletion of rows and for all remaining signs. Earlier coherent preparation on this input corrected dispersed errors at two weak activities. Here the observable rank of a random subset and its explicit conditional law on a site word supply the preparation. [Genuine signed matching estimate](one-cold-included-row-after-the-hot-bulk-of-the-genuine-sat-restriction.md) · [Earlier weak-activity preparation](coherent-dispersed-error-preparation-on-the-sparse-signed-sat-lift.md)

Let $A$ be the retained binary masks or any subset, $h$ any target, and $`w\in[w_{2666},1]`$. Write $m$ for its number of rows, $t=(1-w)/(1+w)$, $p=1-w$ and $`\rho_t`$ for independent Bernoulli-$`t`$ row selections. The true site law $`P_h(x)`$ assigns a named word probability proportional to $`w^{|Ax+h|}`$. For a subset $K$ put $`\nu(K)=|K|-\mathop{\mathrm{rank}}\nolimits A_K`$ and
```math
 W_h(K)=2^{\nu(K)}\mathbf1\{h_K\in\mathop{\mathrm{im}}\nolimits A_K\}.
```
The exact joint law first draws $K$ with density $`W_h/S_h(t)`$ relative to $`\rho_t`$, then chooses a uniform named solution on $K$. Here $`S_h(t)=\sum_{A^\top b=0}(-1)^{h\cdot b}t^{|b|}`$. Given $x$ in the joint law, the rows it satisfies are included independently with probability $p$. [Signed expansion and the two conditionals](one-cold-included-row-after-the-hot-bulk-of-the-genuine-sat-restriction.md#one-addressed-decision-and-the-cost-of-sampling-hard-subsets)

## A bounded-time draw and a reversible preparation

Draw $K$ from $`\rho_t`$. Use Gaussian elimination to draw a uniform solution if compatible. On an incompatible set return independent fair values on all named sites. The true law assigns zero mass to that exit, so this specifies a common conditional kernel on the entire subset space. The rare event for this algorithm has a first-moment identity,
```math
 \mathbb E_{\rho_t}(2^{\nu(K)}-1)
 =\sum_{0\ne b:\ A^\top b=0}\Pr[K\supseteq\mathop{\mathrm{supp}}\nolimits b]
 =S_0(t)-1=:\epsilon .
```
An independent set is always compatible. At a dependent set, $`|W_h-1|\le2^\nu-1`$, even if it is incompatible. Hence $`|S_h-1|\le\epsilon`$ and the subset TV is at most $`\epsilon/(1-\epsilon)`$ when $`\epsilon<1`$. Applying the common conditional kernel preserves this upper bound on the full joint and on the named output. Deleting rows only removes terms from $`S_0`$. The matching first moment at $`t_0=0.94738`$ and the dependency distance of order $L$ give exponential decay of $`\epsilon`$ uniformly up to $`t_{2666}\lt t_0`$.

For a bounded fair-bit implementation, round $t$ down to a dyadic with $`N+m+\lceil\log_2(m+2)\rceil+\lceil\log_2(\mathop{\mathrm{den}}\nolimits(t)+1)\rceil+3`$ bits. At each nontrivial coin both atom probabilities change by a relative factor within $`1\pm2^{-N-m}/(m+1)`$. This bounds relative error for every subset, including the rare ones, and gives polynomial worst-case running time on every input. Sample at $t=0$ by ordinary fair site bits. The implementation returns the subset and the compatibility flag with the named word. [Bounded sampler](../experiments/hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction.py)

For the pure state first put each subset qubit in $`\sqrt{1-t}|0\rangle+\sqrt t|1\rangle`$. Reversibly compute a row echelon form of the selected equations. Conditional on compatibility, apply Hadamards to all free site coordinates and fill the pivot coordinates in elimination order. On the incompatible branch apply Hadamards to all site coordinates. Reverse the elimination workspace using the unchanged $K$ register. This prepares positive amplitudes $`\sqrt{Q(K,x)}`$ of the algorithm's joint law. Its overlap with the corresponding exact joint vector is at least $`1-\|P-Q\|_{\rm TV}`$, by summing the smaller joint mass at each atom. The trace distance is at most $`\sqrt{2\|P-Q\|_{\rm TV}}`$.

Compute the satisfied rows reversibly from $x$ and the given signs. On each correct row apply the inverse of the one-qubit rotation preparing $`\sqrt{1-p}|0\rangle+\sqrt p|1\rangle`$. Uncompute the correctness flags. On the true joint vector this leaves exactly $`|0^m\rangle\sum_x\sqrt{P_h(x)}|x\rangle`$. Unitarity bounds the error on the prepared vector, including residual subset-register entanglement. The deterministic rational parameters yield the controlled rotations to operator error $`2^{-\Theta(N+m)}`$ with polynomially many gates over a fixed universal set. The sum of gate errors is negligible on the asserted scale. This is a uniform polynomial-size construction on the usual binary inputs. [Dawson and Nielsen, *The Solovay–Kitaev algorithm*, v2, 2005](https://arxiv.org/abs/quant-ph/0505030v2)

## Point probabilities and importance sampling

Let $`Q_{\rm fit}(x)`$ count just the compatible part of the algorithm's site probability. Sum over subsets of the correct rows of $x$, denoted $G(x)$. A uniform solution contributes $`2^{\mathop{\mathrm{rank}}\nolimits A_K-N}`$. Tilting $`\rho_t`$ by $`2^{|K|}`$ on $`K\subseteq G(x)`$ gives exactly Bernoulli-$`p`$ thinning on $G(x)$, of total mass $`(1+t)^m w^{|Ax+h|}`$. Consequently
```math
 \frac{Q_{\rm fit}(x)}{P_h(x)}
 = S_h(t)\,\mathbb E_{K\sim{\rm Ber}(p)\text{ on }G(x)}[2^{-\nu(K)}].
```
This formula prices a rare site word directly. If $`1-w\lt t_0`$ by a fixed margin, the expectation is at least $`1-(S_0(p)-1)`$ on every set of satisfied rows by the same positive sum. Thus $`Q(x)\ge(1-\exp[-\Omega_D(L)])P_h(x)`$ simultaneously at every atom through cell $2174$, since $`1-w_{2174}=0.9473371394\ldots\lt t_0`$. In particular $`\sum_x P_h(x)^2/Q(x)\le1+\exp[-\Omega_D(L)]`$. The dyadic implementation has the same bound by its subset-wise relative estimates.

At the last hot cell $2666$, this particular sampler still has exponentially small TV. On the full genuine clean YES restriction its reverse moment satisfies
```math
 \sum_x P_h(x)^2/Q(x)\ \ge\ \exp(0.001\,m)
```
for sufficiently large typical inputs. Choose an honest named word $`x_*`$ with at most $`10^{-8}m`$ misses. With $`m\ge(1-10^{-8})M`$ and $`S_h(t)=1+o(1)`$, its mass is at least $`\exp[-(0.00003517+o(1))m]`$, from $`P_h(x_*)=2^{-N}(1+t)^m w^{L_h(x_*)}/S_h(t)`$. Here $`p=1-w_{2666}=0.9729458801\ldots`$. Conditional $p$-thinning of its correct rows falls below $0.965m$ with probability at most $`\exp[-0.0010994m]`$, by the binomial divergence on at least $`(1-10^{-8})m`$ trials. Above that size, $`2^{-\nu(K)}\le2^{N-0.965m}<\exp[-0.0023993m]`$. The incompatible fallback contributes at most $`2^{-N}`$ to $`Q(x_*)`$. Substitute both bounds in the atom identity and use just $`P_h(x_*)^2/Q(x_*)`$ in the moment sum. This lower bound applies to the stated affine proposal and its fair fallback. The small preparation error suffices for bounded measurements of either the classical sample or the quantum state.

The checker compared 4,032 named atom identities over 20,160 subsets, prescribed all 256 compatibility and fallback choices on a four-row system, and priced the rare honest atom with rigorous logarithm bounds. It also checked coherent erasure against explicit joint amplitudes. On native sixty-site socket miniatures it produced complete words at cells 0, 2174 and 2666 on 145,920 and 192,000 shuffled physical rows. The small controls exercise both exits of the sampler. The growing theorem uses the signed matching, distance and original subsampling. [Signed-archive checks](../experiments/check_one_affine_draw_on_the_hot_sat_interval.py)
