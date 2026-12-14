# The absolute-error threshold for odds-calibrated cold SAT search

Absolute row-probability error $0.036$ is sufficient for a passing original word on the good folded YES distribution when the apparatus can retune the addressed row as well as the earlier pins. At most 19 positive rational retunings per independent basis bit suffice for the explicit algorithm. It uses one cold carrier, permits hard zeros in its hot prior and has the same private-frame guarantee as the single-read construction. The associated information threshold for an opaque binary source with exponentially rare bad words is $`0.03639129\ldots`$ at the retained SAT exponent. The converse covers marginal and verifier oracles whose hidden source is otherwise unavailable. [One-read construction, original word and assumptions](native-sat-witnesses-from-noisy-conditional-reads-on-one-cold-signed-carrier.md)

## Finding the odds with nineteen finite controls

Let $`p_s`$ be the addressed failure probability after applying every earlier soft pin. Multiplying the failure weight of this one row by $`t>0`$ gives
```math
 p_s(t)=\frac{t p_s}{1-p_s+t p_s}.
```
Implement $`wt>1`$ using the opposite available sign and reciprocal weight, and complement the returned bit. The common hot prior is fixed throughout. Every report differs from the probability of its actual tuned input by at most $`\epsilon=9/250`$. Put $`K=(1+2\epsilon)/(1-2\epsilon)=67/58`$.

If the report at $`2^{-24}`$ is at least $1/2$, choose one with certainty. If the report at $`2^{24}`$ is below $1/2$, choose zero with certainty. Otherwise the low and high endpoints have reports on opposite sides. Binary search their integer powers to find adjacent powers of two with this property. Bisect that rational interval arithmetically until its high and low endpoints $v,u$ satisfy $`v/u\le2049/2048`$. Keep the observed sides at every step. This needs at most two endpoint reads, six exponent comparisons and eleven rational bisections. Only the true odds curve has to be monotone. With soft odds $`o_s=p_s/(1-p_s)`$, the endpoint observations imply
```math
 \frac1{Kv}\le o_s\le \frac K u .
```
Use algorithmic odds $1/u$ for the next draw. The natural logarithm of the odds differs from the soft one by at most $`\log K+\log(2049/2048)`$.

At a prefix of length $j$, penalize each earlier disagreement by $`2^{-(26j+52)}`$. If each chosen child had hard probability at least $`2^{-26}`$, the soft probability differs from the hard $p$ by at most $`2^{-52}`$, by the prefix-mass argument. The bracket bounds put both soft child probabilities above $`2^{-25}`$ in the interior case. Thus both hard children have probability at least $`2^{-26}`$, and the hard log odds differs from the soft log odds by at most $`2^{-25}`$ by differentiation. In a deterministic-endpoint case the disfavored hard probability is at most $`K2^{-24}+2^{-52}<2^{-23}`$. These estimates close the induction without a minimum positive prior weight. The largest earlier physical exponent is $26(r-1)+60$ for rank $`r>0`$.

Let $q$ now denote the algorithmic Bernoulli probability. At an interior step the difference of the natural parameters of $q,p$ is at most
```math
 \theta=\log K+\log(2049/2048)+2^{-25}<0.144738 .
```
The log partition $`A(z)=\log(1+e^z)`$ has $`A''\le1/4`$. Its Taylor remainder gives $`D(\mathop{\mathrm{Bern}}\nolimits(q)\Vert\mathop{\mathrm{Bern}}\nolimits(p))\le\theta^2/8<0.002619`$. The random increment $`\log(q_b/p_b)`$ has range length at most $`\theta`$, exactly the absolute difference of log odds when both children are drawn. At a deterministic step its increment is below $`-\log(1-2^{-23})`$ and has range zero. These bounds hold after conditioning on the reported answers. A randomized reader may be viewed as fresh conditional report kernels shared by the ideal and sampled path, or fixed by its full random tape. Uniform per-input confidence can be amplified and coupled to an always-accurate kernel at the cost of the probability of the first erroneous call.

Along $`r\le N`$ adaptive bits let $Q$ be the rounded path law and $`\Pi`$ the true pinned trajectory of the same frozen prior and frame. On the joint path including the common report randomness the log likelihood is the sum of the increments. Conditional Hoeffding bounds yield
```math
 Q\{\log(dQ/d\Pi)>(0.002619+s)N\}
 \le \exp[-2s^2N/\theta^2].
```
For any bad-word event its $Q$-mass is bounded by this tail plus $`e^{(0.002619+s)N}`$ times its $`\Pi`$-mass. Apply the parent smoothing over one private uniform frame. Choose $`s=10^{-5}`$ and use $`R_g\ge e^{-10^{-5}N}`$ outside its exponentially small lower tail. The resulting charge $0.002639$ is below the native rate $`c=0.00265569279\ldots`$. The independent-frame probability of a bad profile on the good restriction tends to zero exponentially. Sublinear prior-selection information gives $o(1)$ by the same binary entropy argument. Any canonical Gaussian preimage of the output profile gives the original word on the complement. [Executable rational bracket](../experiments/centering_the_odds_of_one_pinned_signed_sat_row.py) · [Genuine thinning and native verifier](coherent-dispersed-error-preparation-on-the-sparse-signed-sat-lift.md#a-cold-distribution-that-does-transfer)

## The minimax cost of an address with uncertain odds

For any fixed $`\epsilon<1/2`$, put $`a=\log((1+2\epsilon)/(1-2\epsilon))`$. Finer rational bracketing gives a natural-parameter interval of length at most $`2a+\delta`$ for every interior hard conditional. The positive number $`\delta`$ may be any fixed constant. To see this, choose the endpoint powers large enough that a deterministic branch costs less than $`\delta`$, make the bracket log mesh smaller than $`\delta/3`$ and set the soft leakage small enough to contribute less than $`\delta/3`$ to each log odds at the finite cutoffs. Positive interior children then have a uniform lower bound $`\kappa(\epsilon,\delta)>0`$; penalties with $`O_{\epsilon,\delta}(j+1)`$ bits suffice at prefix length $j$. The query count is constant per bit for fixed $`\epsilon,\delta`$.

For two possible endpoints $`\alpha,\beta`$ of the natural parameter, $`\alpha<\beta`$, choose the Bernoulli mean
```math
 q_*=\frac{A(\beta)-A(\alpha)}{\beta-\alpha}.
```
It lies between the endpoint means. The two divergences $`D(q_*\Vert p_\alpha)`$ and $`D(q_*\Vert p_\beta)`$ agree. The divergence is convex in the candidate true parameter, so these endpoints are worst. This equalizer minimizes their maximum since moving $`q_*`$ toward one endpoint increases its divergence from the other. With $`p_{\alpha+s(\beta-\alpha)}=q_*`$, the common cost is the gap between the chord of $A$ and its value at fraction $s$. This is the binary exponential-family expression for Chernoff information. [Chernoff, *Annals of Mathematical Statistics* 23 (1952)](https://doi.org/10.1214/aoms/1177729330)

The largest such cost for interval length $`d=\beta-\alpha`$ is $`\log\cosh(d/4)`$. Here is a direct bound uniform over interval position. The chord gap is the integral of $`A''(\alpha+t)`$ on $`0\le t\le d`$ against the triangular weight $(1-s)t$ up to $sd$ and $s(d-t)$ thereafter. Its superlevel intervals at height $y$ have lengths $`(d-y/[s(1-s)])_+`$. Each length is largest at $s=1/2$. Since $A''$ is even and decreases with distance from zero, the integral of $A''$ on any such interval is maximized by centering it at zero. Integrating in $y$ therefore bounds every gap by the one for $`s=1/2,\alpha=-d/2`$. The centered gap is exactly $`\log\cosh(d/4)`$, attaining the bound. Length zero uses the unique supplied mean.

Consequently the limiting worst per-step KL cost is
```math
             C(\epsilon)=\log\cosh(a/2)
                       =-\tfrac12\log(1-4\epsilon^2).
```
For any strict slack above $`C(\epsilon)`$, the fixed endpoint cutoffs, mesh, leakage and accuracy for evaluating $`q_*`$ can be chosen to fit it. The endpoints and Bernoulli probabilities then stay in fixed compact intervals in the interior case. Logarithms and the equalizer can be evaluated with rational interval bounds there, also using $`q_*=\int_0^1 A'(\alpha+t(\beta-\alpha))\,dt`$ if the endpoints nearly coincide. The resulting log likelihood increments have bounded range. The same conditional concentration and native tail yield passage whenever $`rC(\epsilon)/N\lt c`$ with a fixed margin. At the worst rank the sufficient strict threshold is
```math
       \epsilon<\tfrac12\sqrt{1-e^{-2c}}=0.03639129399\ldots .
```

## Where the oracle bound is sharp

Consider an opaque $N$-bit product source. On a hidden bit word $b$, each coordinate agrees with $`b_i`$ independently with probability $`1/2+\epsilon`$. Allow arbitrary positive coordinate tilts, adaptive coordinate choices and coordinate pins of any feasible history. Untested signs are hidden; the oracle returns only single-coordinate probabilities within the promised absolute error. For means $`p_\pm=1/2\pm\epsilon`$, the curves $`p_\pm(t)`$ differ by at most $`2\epsilon`$ for every $`t>0`$, with equality at $t=1$. If the two odds are $b/a,a/b$ and $t=u/v$, this follows after clearing denominators from
```math
       (au+bv)(bu+av)-(a+b)^2uv=ab(u-v)^2\ge0 .
```
Their midpoint is a simultaneous valid response, independent of the hidden bit. All other tilts and pins preserve this indistinguishability by the product structure. Pinned coordinates can return their fixed values.

For any $`c\lt C(\epsilon)`$, choose a small fixed $`\delta>0`$ so $`D(1/2+\delta\Vert1/2+\epsilon)>c`$. Declare a word bad if it agrees with $b$ in at most $`(1/2+\delta)N`$ places. The honest source gives this set mass at most $`e^{-cN}`$ by the binomial tail. For uniform $b$, any fixed candidate passes the black-box verifier with probability at most $`e^{-2\delta^2N}`$. Even an adaptive algorithm with polynomially many verifier calls and the common midpoint reports follows the all-fail transcript until its first success. Averaging that transcript over its coins and $b$, a union bound gives exponentially small passage for some hidden $b$. Thus the strict threshold above is sharp for the exponent-only, opaque conditional information model. The genuine SAT input exposes its entire matrix, signing and verifier, which may reveal a way to acquire stronger answers. The lower bound makes no complexity separation.

Exact checks exercised 1,976 soft and hard endpoints, all 19 queries on interior cases and 1,521 rational indistinguishable tilts. At $`\epsilon=0.036`$ the worst KL in this finite bracket test was $0.00260660$, its proved explicit upper bound $0.00261863$, and the limiting minimax cost $0.00259874$. A thousand numerical interval equalizers checked both endpoint costs and the sharp chord bound. Lean 4.19.0 checks **tiltDenominator** under **--trust=0 -DwarningAsError=true**, with axioms **propext** and **Quot.sound**. The branch likelihood, minimax integral and native transfer are paper proofs. [Rational and numerical controls](../experiments/check_cold_odds_calibration_and_opaque_rare_events.py) · [Lean denominator inequality](../lean/OpaqueBernoulliTilts.lean)

On four independently shuffled frustrated prints, the 0.036-perturbed reader made 5, 6, 13 and 13 physical queries. Its direct named completions lost 1,066, 564, 1,630 and 1,526 clauses at the respective cutoffs 810, 810, 1,620 and 1,620. Alternating the physical signs within retained equal-scope classes exercised interior odds on the two four-bundle formats. The same three independent addresses then needed 56 and 55 retunings; the direct losses were 792 and 960 at cutoff 810. Each of the six separate profile-preserving constructive fills scored zero. The queries checked each selected pivot sign and sixty-site scope and used a single hot table with zeros. [Six complete printer runs](../experiments/check_tilted_odds_on_frustrated_native_sat_words.py)

The first prescribed basis row can already require exponentially many copies of an unknown one-qubit hot program on near-fit received matrices in a fixed frame. On a connected repeated-scope path a separate pair of frozen priors gives superpolynomial frame-averaged acquisition cost at the mandatory low tilt. The centered-word theorem grants normalized retuned responses and charges their implementation separately. [Independent acquisition test](the-first-calibrated-basis-row-of-a-private-sat-program.md)
