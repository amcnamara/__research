# Reading SAT from a reservoir bond at one specified total energy

A deterministic polynomial reduction from the bounded-occurrence signed NAE gap prints a bounded-degree zero-field Ising Hamiltonian, a grid energy, and an explicit word at that exact energy. Under the uniform law on this shell, the disagreement probability of **any one reservoir bond** is above a public constant by a fixed margin on YES and below it by a fixed margin on NO. The bond can be chosen before inspecting the clauses. The same instance separates the log cardinality of one shell around a computable threshold by a quantity linear in system size. It also separates the ratio of two adjacent shell counts by a constant. Its only ground words are the two printed constant signs, with a linear Hamming energy margin.

The previous [fixed cut shell](a-fixed-cut-shell-for-the-named-pair.md) used a quadratic reservoir to approximate the canonical law of a cut graph pointwise. Its reservoir-edge estimator telescoped pinned-sector odds across many shell energies. Here the large-deviation bound for the **total** thermal energy permits a linear reservoir, a constant margin on a single bond, and two neighboring unpinned shells. A standard reservoir supplies a Gibbs factor via its density of states. The binomial calculation below quantifies how much distortion the decision tolerates. [Riera, Gogolin and Eisert, *Thermalization in Nature and on a Quantum Computer*](https://arxiv.org/abs/1102.2389)

## A finite binomial bath

Take the base Ising model with the energy reporters of the [total-energy reduction](total-energy-at-the-selector-temperature.md). Its $n$ spins obey $`m\le n\le A m`$ for a fixed $A$. Its energy $H$ is nonnegative and $E=DH$ lies in $`\{0,\ldots,M\}`$ for a fixed positive integer $D$ and known bound $`M\le C m`$. At inverse temperature $`\ln 2`$ its Gibbs law has weight $q^E$ for $`q=2^{-1/D}`$. Choose the base constants to satisfy the [product free-energy bounds](product-free-energy-and-native-word-extraction.md) as well as the energy bounds. Both allow the selector and reference expander strengths to be increased first and the reporter multiplicity to be fixed afterwards.

Attach $L$ fresh pendant spins to each base site, for one sufficiently large fixed integer $L$. Each of the $K=Ln$ new bonds costs $1/D$ on disagreement and zero on agreement. Conditional on the old spins, arbitrary subsets of the bonds can disagree and each subset specifies exactly one filling. Write $p=q/(1+q)$ and $`T=\lfloor pK\rfloor`$. Comparisons of integers $j$ with $pK$ use $`2j^D\le(K-j)^D`$. All claims below apply to both $j=T$ and $j=T+1$ in grid units. Every old word extends to both shells by choosing exactly $j-E$ disagreements. Start with the all-positive ground word and set any designated $j$ leaves negative to print a member in advance.

If $`A_j`$ is the number of joint words at energy $j/D$, their weights on any old word of grid energy $e$ are proportional to $`\binom K{j-e}`$. For $`K\ge4(M+2)/\min(p,1-p)`$ put $`b=8(M+1)^2/[Kp(1-p)]`$. Then
```math
 e^{-b}\ \le\ \frac{\binom K{j-e}}{\binom Kj q^e}\ \le\ e^b .
```
Indeed the ratio is a product indexed by $`0\le i\lt e`$ of $(1+(j-pK-i)/(pK))/(1+(pK-j+i+1)/((1-p)K))$. Each log has absolute value at most twice the size of its perturbation under the stated bound on $K$. Summing gives the displayed estimate for either rounding of $pK$. The normalized shell marginal relative to the Gibbs law is between $`e^{-2b}`$ and $`e^{2b}`$ pointwise. Also
```math
      |\ln A_j-\ln\tbinom Kj-\ln Z_H|\le b,\qquad Z_H=\sum_x 2^{-H(x)} .
```

At the target temperature, the old energy per site is below $`\theta-d/10`$ on YES and above $`\theta+d/10`$ on NO, each with failure at most $`e^{-c m}`$ for all sufficiently large sources, with $`\theta=19/52`$ and $d=3/13$. Choose $L$ such that $`2b\le cm/2`$ and $`b\le m\ln2`$. These choices are possible at fixed $C,A,p,c$ with $`K\ge Lm`$. Either exact shell still has failure probability at most $`e^{-cm/2}`$. The same reasoning preserves the exponentially likely [verified native-word decoder](tempering-the-specified-thermal-edge.md#a-flat-energy-histogram-is-already-enough-for-native-word-search) on YES, increasing $L$ for its tail constant. Its success depends only on the pre-reporter spins, whose law the energy reporters preserve at the central temperature. This density comparison uses the exponential event margins. A linear reservoir need not approximate the entire Gibbs distribution in total variation.

## A single bond and the entropy change by one energy unit

In a uniform shell all $K$ bond disagreements are exchangeable conditional on the old word. The disagreement probability on a specified new bond obeys
```math
       u_j=\frac jK-\frac D L\,\mathbb E_j[H/n].
```
The old energy density is uniformly bounded. Hence its mean on each shell remains on the proper side of $`\theta`$ by $d/20$ for large $m$. Take $`u_*=p-D\theta/L`$ and enlarge $L$ if needed so $`0\lt u_*<1`$. Since $`|j/K-p|\le1/K`$, there is a fixed $`\delta=Dd/(40L)>0`$ for which both shell probabilities exceed $`u_*+\delta`$ on YES and lie below $`u_*-\delta`$ on NO. Boundedly many smaller sizes can be handled by direct solution or padding at the source. Under the ordinary augmented canonical law the same bonds have mean exactly $p$ on **both** answers at the central temperature. The sign gap on the bath appears when total energy is fixed.

Count all ways to add one disagreeing bath bond at energy $T/D$ or remove one at $(T+1)/D$. The very same instances satisfy
```math
              \frac{A_{T+1}}{A_T}=\frac{1-u_T}{u_{T+1}} .
```
Thus the ratio falls below $`(1-u_*-\delta)/(u_*+\delta)`$ on YES and exceeds $`(1-u_*+\delta)/(u_*-\delta)`$ on NO (reduce $`\delta`$ to keep the fractions positive). This is a fixed gap in the forward difference of the microcanonical entropy even if the two individual counts have a large, common unknown normalization.

There is a separate absolute threshold for one coefficient. In the pre-reporter model the [free-energy argument](product-free-energy-and-native-word-extraction.md#an-entropy-test-on-the-actual-unpinned-base) supplies a public reward and padding factor $`K_0`$ and fixed field $h$ such that
```math
 \log_2 Z_{\mathrm{old}}\ge\log_2 K_0+(h-1/4)m-1\quad(\mathrm{YES}),\qquad
 \log_2 Z_{\mathrm{old}}\le\log_2 K_0+(h-32)m+2\quad(\mathrm{NO}).
```
For the lower bound evaluate the variational score at the product state defined by a witness. For the upper bound every native conflict score on NO is at most $(1-g)m$, so the bad-event bound there applies to the full partition. If $B$ reporters are placed per clause, $`Z_H=(13/8)^{Bm}Z_{\mathrm{old}}`$ exactly at the target temperature. Subtract from $`\log_2 A_T`$ the explicit number
```math
     \log_2\tbinom KT+\log_2 K_0+Bm\log_2(13/8)+(h-16)m .
```
The result exceeds $8m$ on YES and is less than $-8m$ on NO for sufficiently large $m$, allowing additive $8m$ error in the shell entropy. The enlarged site count is at most $(1+L)A m$, giving fixed additive accuracy per physical site. Rounding the computable threshold to fixed absolute precision has ample slack.

If the old word has Hamming distance $`d_0`$ to its nearer constant sign, extending that orientation has distance at most $`(1+L)d_0+w`$ where $w$ is the bath disagreement count. The joint energy is at least $`\gamma d_0+w/D`$ for the original fixed margin $`\gamma`$. This gives a fixed Hamming margin and exactly the two constant ground words. At any canonical temperature the old marginal is unchanged, as summing the bath contributes $`(1+e^{-\beta/D})^K`$. The earlier hot and cold samplers therefore extend by independent bath bonds in their stated regimes. The physical output remains a zero-field system on a graph of fixed degree.

Computing any one of the stated shell decision readouts within its margin in uniform BQP would place SAT in BQP, hence would yield $P=NP$ under the external hypothesis $P=BQP$. A verified word can also be recovered from a uniform shell sample. Setting bath disagreements at a supplied old word gives a legal shell member but leaves the distribution of old words undetermined. [Exact binomial and shell controls](../experiments/a_linear_reservoir_at_one_public_energy.py)

## Centering on a specified inverse temperature

A second public choice aligns both readouts with the canonical calibration of the bath bond alone. Let $`r=T+\lfloor D\theta n\rfloor`$. Apply the binomial product estimate at $j=r,r+1$ with the same $q,p$. In the logarithm of each factor $`|j-pK|\le D\theta n+2`$. Once $`K\ge4(M+D\theta n+3)/\min(p,1-p)`$, the sum of absolute log errors is at most $`8(M+1)(M+D\theta n+3)/(Kp(1-p))`$. With $L$ enlarged by a fixed constant, the exponential bad-event and one-shell entropy proofs still hold verbatim using this bound. Now $`j/K=p+D\theta/L+O(1/K)`$. Thus $`u_r,u_{r+1}`$ both exceed $`p+\delta`$ on YES and lie below $`p-\delta`$ on NO, for the same choice of a sufficiently small fixed $`\delta>0`$. The adjacent count ratio crosses the physical calibration $`(1-p)/p=2^{1/D}`$ by a fixed gap. Both shells have public members.

The corresponding inverse-temperature identification problem has a constant margin too. Let $`\bar E(\beta)`$ be the canonical mean of the full grid energy $D H+w$ in the augmented graph. At inverse temperature $`\beta`$ its two summands are independent: arbitrary old words have exactly a common set of possible bath discrepancy vectors, so $w$ is binomial with $K$ trials and bias $`p(\beta)=1/(1+e^{\beta/D})`$. Consider the unique $`\beta_r\ge0`$ with $`\bar E(\beta_r)=r`$. Existence and uniqueness hold since $`\bar E`$ is continuous and strictly decreasing, its derivative is $`-\mathop{\mathrm{Var}}\nolimits_\beta(DH+w)/D`$, and it tends to zero at infinity. At zero it is at least $`K/2>r`$ after choosing $L$ so $`1/2-p>D\theta/L`$.

There is a fixed $`\rho>0`$ for which $`\beta_r<\ln2-\rho`$ on YES and $`\beta_r>\ln2+\rho`$ on NO. Indeed the [temperature robustness of the reporter energy](total-energy-at-the-selector-temperature.md#tolerance-to-temperature-and-variational-error) retains the exponentially small old-event tail on a fixed interval about $`\ln2`$. Choose $`\rho`$ inside that interval so $`|p(\beta)-p|\le Dd/(80L)`$ there, possible since $`|p'(\beta)|\le1/(4D)`$. The mean of $H/n$ remains below $`\theta-d/20`$ on YES or above $`\theta+d/20`$ on NO. Consequently $`\bar E(\beta)`$ is below $`r-\Omega(n)`$ on YES and above $`r+\Omega(n)`$ on NO throughout the smaller interval. This uses the concentration of the old energy on the interval and allows the old model to have large heat capacity elsewhere.

Moreover the canonical probability of the **specific shell** $r$ is exponentially small on both answers throughout this interval. With probability $`1-e^{-\Omega(m)}`$ the old energy lies on its proper side by $d n/10$ and the binomial bath count lies within $Dd n/80$ of $`Kp(\beta)`$, the latter by Hoeffding with $K=Ln$. Their sum then stays an extensive distance from $r$. Direct energy postselection at the calibrated inverse temperature has exponentially small success despite the supplied shell word. The sign of the temperature needed to match that energy already decides the encoded instance. The old total energy readout, the uniform shell itself and inference of its microcanonical entropy each require a different computational operation.
