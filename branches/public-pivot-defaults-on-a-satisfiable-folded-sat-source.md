# Public pivot labels on a satisfiable folded SAT source

On one proper five-occurrence satisfiable source, two legal exterior words minimize the parity error against the public majority labels on the entire untrimmed list of one-exception left truth tables. Both have error below $`4.45\cdot10^{-16}`$ on their inherited rows after all the registered compact operations. The honest exterior completes to a perfect word. The constant canonical right exterior, even with every pivot and private bit chosen optimally, loses more than $0.0939023S$ ordinary clauses on the complete image. The strict verifier requires fewer than $3S/32=0.09375S$. Its opposite-bank comparison error exceeds $0.499998$, above the sufficient cutoff $0.4722545$. The positive noisy-label estimator uses an approximately honest sample from *uniform pivot addresses*. These public addresses are highly biased. [Noisy-label recovery](learning-the-compact-sat-exterior-from-noisy-pivot-labels.md) · [Ordinary and microscopic cutoffs](choosing-an-opposed-literal-in-every-row-of-the-compact-sat-image.md)

Here $S=30P$ counts the proper ordinary rows, in fifteen positive and fifteen negative slots per pivot. We use the nontrivial pure compact reduction with exact inner multiplicities, distinct scopes per tuple, coherent copies, two lifts, joins and role-disclosing pendants. Write $`\delta=\eta=2^{-25}`$. Choose its fixed repetition count $`u\ge128`$ also large enough for its earlier requirements. An outer variable question $U$ has $N=2^u$ labels. Conditional on a clause question $R$ in distinct tagged copies and its satisfying domain, $`g_1`$ is uniform. The right query flips at every satisfying label $y$ with $`f(y|_U)=0`$, and flips independently with probability $e$ at each remaining label. The original schedule has $`0\lt e\le\delta`$ and mean $`\bar e\le\delta^2/(1-\delta)`$. Each left entry of a uniform truth table $f$ is fair. Folding identifies a function and its complement with a sign. [Håstad, *Some Optimal Inapproximability Results*, JACM 48 (2001), §6](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=38) · [Literal convention and noise schedule](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md) · [Address and copy structure](choosing-compatible-local-words-on-the-complete-balanced-printer.md#thirty-distinct-right-questions)

## Freezing a diffuse public predictor

At each $U$ supply a folded Boolean response $`A_U(f)`$ in sign notation with $`A_U(-f)=-A_U(f)`$. Give every descendant of that old left name its response, respecting its received gauge. Allow arbitrary pivots on new stars. The full input and $U$ may determine the function $`A_U`$, but at evaluation it takes only the fresh $f$. Put
```math
                       t=\mathbb E_U\max_I|\widehat A_U(I)|.
```
At fixed $R,U,e$ the right word is one folded Boolean function $`B_R(g)`$. It may come from arbitrary shared raw names. Each Fourier set $`\beta`$ of right labels contributes its squared coefficient to the pair correlation, since $`g_1`$ is uniform. Put $`s_z=|\{y\in\beta:y|_U=z\}|`$, $q=1-2e$. Its conditional kernel on $f$ is a product over $z$, whose factor equals $`(-1)^{s_z}`$ at a forced entry and $`q^{s_z}`$ at an optional entry. The sum of absolute Fourier coefficients of a function on one bit is the larger absolute endpoint value. Here it is one. The product uses disjoint coordinates, so its Fourier coefficients also have absolute sum one. Taking the inner product with $`A_U`$ gives absolute value at most $`\|\widehat A_U\|_\infty`$. Parseval sums the nonnegative right weights to one. Hence the absolute signed three-literal bias is at most $t$ before trimming, on either promise.

Let $`r\le\eta`$ be the removed row mass, $`\beta_0\le\eta`$ the repeated-scope tuple mass, and $`K\ge60`$ the number of copy indices. For every received exterior, including incoherent ones, the final signed bias obeys
```math
 |P(h_A,x)|\ \le\space
 \frac{\dfrac{K+1}{K-1}\dfrac{t+r}{1-r}+\beta_0}{1-\beta_0}+23\eta
 \ =:\ B(t). \qquad (1)
```
After proper deletion and balancing a row changes a bounded score by at most its removed mass before renormalizing. Exact LCM weights retain each surviving token with the correct frequency. The signed pivot marker in this calculation is fixed across the injected copies. Consequently the marked quadratic form obeys the usual distinct-index identity $`[KQ(\bar x)-K^{-1}\sum_jQ(x^{(j)})]/(K-1)`$. Properness permits independent site rounding at $`\bar x`$. Filtering the tuples adds the indicated $`\beta_0`$ error. For a signed score the two full-star smoothing bounds cost $`4\eta`$ after rescaling to $`[0,1]`$. On the joins and pendants the absolute score is at most one, costing at most $`19\eta`$ in this *absolute upper bound*. This proves (1). [Injection identity and marked transfers](endpoint-votes-on-the-complete-complement-paired-printer.md#what-survives-both-lifts) · [Full-star error allowances](choosing-an-opposed-literal-in-every-row-of-the-compact-sat-image.md#the-joint-histogram-after-both-lifts)

At $`t\le1/32`$, (1) is below $0.04052$, the necessary cubic bias of an actual passing word. If $`h^*,x^*`$ are the coherent honest bits, at most $`\epsilon S`$ of their parities are even for $`\epsilon=16\eta`$. Therefore $`|\mathbb E_p h_A(p)h^*(p)|\le B(t)+2\epsilon`$ in sign notation. Indeed at all other rows the product with the honest pair equals the agreement sign at their pivot, and every pivot occurs equally often. Majority on $N-1$ bits, omitting one public coordinate to break ties on the folded table, has maximum Fourier coefficient
```math
                {N-2\choose (N-2)/2}/2^{N-2}.
```
For each nonempty coefficient, conditioning on any one coordinate of its set bounds its absolute value by that coordinate's pivotal probability. A singleton attains this probability. The mean vanishes. The bound is below $1/32$ for $`N\ge1024`$. At $`u\ge128`$, the elementary central-binomial bound $`{2j\choose j}/4^j\le1/\sqrt{j+1}`$ puts $`B(t)+32\eta<0.000002`$. Thus the complete uniform public majority cannot supply the conditional error guarantee $0.494$ of the learner. This frozen-word calculation leaves open the effect of other algorithms trained on those same complete labels.

## The exact one-exception training optimum

Grant the learner the old ancestry of each star. Keep left names for which one of $N$ truth values differs from the others, and predict their majority. In each of the two signs of the name the exceptional position is the same. Conditional on $U$, the pre-trim experiment averages that position uniformly, and averages the sign fairly. Any right dictator at a satisfying $R$-label has even error
```math
                        a=1/N+\bar e(1/2-1/N). \qquad (2)
```
Indeed the projected exceptional position is hit with probability $1/N$. Away from it, a false pivot forces an opposite pair and a true pivot's pair agrees except for the optional flip. Hitting it reverses the parity. This uses the same global right word for both signs and all left tables.

For every folded right word the optimal signed correlation on this full slice is exactly $1-2a$. To see this at a fixed $R,U,e$, an odd Fourier set of size $m$ with fiber counts $`s_z`$ has eigenvalue
```math
        \frac{1}{2N}\sum_z (-1)^{s_z}
                     \big(q^{s_z}+q^{m-s_z}\big). \qquad (3)
```
This follows by taking the majority value in each sign times the right-pair flip character, then averaging both signs and all exceptional locations. For $m=1$ it equals $(1+q)(N-2)/(2N)$. For odd $`m\ge3`$ at least one fiber is odd. Each positive summand is at most $1+q^m$ by convexity, and one negative summand is at most $`-2q^{m/2}`$ by the arithmetic-geometric mean inequality. The numerator is bounded by $(N-1)(1+z^2)-2z$ with $`0\le z=q^{m/2}\le q^{3/2}`$. This convex quadratic has its maximum at an endpoint. The endpoint zero gives a strict improvement over $N-1$ in the singleton numerator whenever $`(N-2)q>1`$. At the other endpoint, subtract the quadratic from $(N-2)(1+q)$ and use $`q^{3/2}\ge q^2`$. The difference is at least
```math
               (1-q)\big[(N-1)q^2+(N-3)q-1\big]\gt 0
```
for $`N\ge5`$, $`1/2\le q<1`$. The right Fourier weights form a probability distribution supported on odd sets. This proves optimality at each noise level and hence on the mixture.

The remarkably small *unconditional* mass of this slice prevents applying the global $`\eta`$ estimate to its conditional error. Instead fix the individual signed truth table. Both of its values occur. Each projected location has at least $3^u$ satisfying extensions, since a proper ternary clause has at least three completions for either value of a designated bit. A folded collision requires the two right queries to be equal or complementary. A forced flip forbids equality. Complementation requires all the optional entries to flip, so the collision probability is at most $`b=\delta^{3^u}`$ in **each bank**. Equalizing the two proper banks retains at least $1-b$ of each initial size. The exact pivot multiplicities are proportional to those retained sizes, hence the error at a uniformly chosen slot conditional on the retained class is at most $a/(1-b)$. Conditional on its old pivot and bank, each allowed outer scope has probability at most $(4/5)^u/(1-b)$. A union bound for the thirty independent slots prices the subsequent repeated-scope deletion. Injections preserve coherent values, each lift replicates each inherited truth vector equally often, and the ancestry restriction discards the added joins. The final inherited slice has error at most
```math
                       \frac{a}{1-b-435(4/5)^u}<4.45\cdot10^{-16}. \qquad (4)
```
Exact optimality in (3) concerns the pre-trim slice. Equation (4) is an additive guarantee against the post-trim optimum, for which zero is a lower bound.

## A satisfiable source separating training from native passage

Number 99 variables cyclically from 0 to 98. Take the 99 consecutive ternary supports, and for $d=0,1$ take the 33 supports $`\{2(i+d+j)\bmod99:j=0,1,2\}`$, $`i=0,3,\ldots,96`$. Each second family is a partition. These 165 distinct supports are connected by the consecutive triples and every site has degree five. Start with every sign negative and switch all occurrences of sites $0,1,2$. The resulting word equal to one just at these sites is perfect, and both an all-positive clause and an all-negative clause remain. Use the old site order within each tagged copy, with a larger site index the more significant truth-table position when comparing its satisfying labels. Repeating these copies yields arbitrary input sizes and the required disjoint outer questions. The compact compiler joins its received components.

Take the raw bit zero on every canonical right function name. The smaller of two complementary masks omits the largest satisfying $R$-label. Consequently the occurrence evaluates $g$ at precisely that label, up to a uniform sign convention. This word remains legal across shared names. Disjoint clauses make the maximum the concatenation of their maxima. The known plant supplies a second, consistent right dictator. For the first word put $`d_v=\#\{\text{incident clauses whose maximum sets }v=0\}`$. A mixed or positive clause admits all ones. An all-negative clause's maximum turns off just its least significant site. Enumeration of the displayed supports gives the following entire incidence count. [Earlier canonical right-word identity](which-questions-a-folded-pivot-tester-may-see.md)

| Source | $`d_v=0`$ | $1$ | $2$ | $3$ | $4$ | $5$ | $`\xi=\mathbb E_v[(d_v/5)^2+(1-d_v/5)^2]`$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Before switching | 2 | 33 | 62 | 1 | 0 | 1 | $97/165$ |
| Switched signing | 5 | 33 | 61 | 0 | 0 | 0 | $493/825$ |

Given the copy tags and $U$, its $u$ clause choices are independent and uniform over the five incident occurrences. Thus the law $`\mu_U`$ of the projected maximum is a product, and $`\mathbb E_U\|\mu_U\|_2^2=\xi^u`$. For the sign truth table let $`b_f=\sum_z\mu_U(z) f(z)`$, with $f(z)$ now $`\pm1`$. Independent entries give $`\mathbb E b_f^2=\xi^u`$, and hence $`\mathbb E|b_f|\le\xi^{u/2}`$. Passing to the unsigned folded name preserves both quantities involving an absolute value or square.

On the complete untrimmed star at this fixed exterior, the two rates of a doubly false pair are $`(1-\bar e)(1\pm b_f)/4`$, because $`g_1`$ is fair and equality occurs only at an optional coordinate. The 15+15 slot choices are independent at a fixed name. Coupling them to the common critical rate $1/4$ changes the normalized optimal OR loss by at most the mean of the thirty individual mismatch probabilities. Write $`h_{15}(p)=\mathbb E\min(X,Y)/30`$ for independent binomials of parameters $15,p$. The expected minimum remains at least $`h_{15}(1/4)-(\xi^{u/2}+\bar e)/4`$. Separately, double the two critical rates to get the pair-equality rates $`p_+,p_-`$. The opposite-bank disagreement is $`p_+p_-+(1-p_+)(1-p_-)`$. Averaging gives exactly
```math
                \frac{1+\bar e^2-(1-\bar e)^2\xi^u}{2}. \qquad (5)
```
For the honest right word the projection is fixed by $U$, giving (5) with $`\xi^u`$ replaced by one, hence disagreement $`\bar e`$.

Both statistics survive the compact operations on these two coherent words. Write $`\theta_v`$ for the retained fraction of the original list at old name $v$ in each sign. With initial weights $`\pi_v`$, the mass lost is $`r=\sum\pi_v(1-\theta_v)\le\eta`$. Reweighting to $`\pi_v\theta_v/(1-r)`$ costs at most $r$ in total variation. Coupling all thirty new selections to the original independent banks at their name costs at most $30r/(1-r)$ in expectation under these weights. Distinct indices have no effect on coherent assignments. Conditioning away repeated scopes costs at most $`\eta`$. Both lifts and the common replication preserve the inherited star values. Fresh stars cost at most $`19\eta`$ on tests valued in $`[0,1]`$. Thus $`55\eta`$ covers the full change in either statistic. It follows that the full optimal loss at the canonical exterior satisfies
```math
       \frac{\min_h V(h,x_{\rm can})}{S}
       \ \ge\ h_{15}(1/4)-\frac{(493/825)^{u/2}+\bar e}{4}-55\eta
       \ >\ 0.0939023 .
```
Its disagreement in (5) still exceeds $0.499998$. For the coherent honest word the corresponding disagreement is below $0.000002$ using the correct fresh-star completions. Its full ordinary and native losses are zero by perfect completeness. Every failed ordinary row at the canonical exterior charges at least one failed microscopic clause on both printers. An optimal private completion attains the ordinary loss. Both displayed exteriors are legal on every inherited sparse name in (2)–(4). The construction gives an incorrect highly accurate empirical minimizer before filtering and a highly accurate incorrect candidate afterwards. Identifying a passing candidate from public information alone remains open. [Exact microscopic transfer](local-degree-transfer-for-five-row-source-loss.md)

The checker evaluates all 256 odd four-entry left predictors on 256 channel profiles, 2,868 one-exception eigenvalues and 490,050 pairs of actual incident-clause choices. It also reveals the queried bits of genuine $u=128$ tables on disjoint tagged scopes. On the 1,920-row sparse trace both candidates made zero training errors. On three ordinary 2,880-row traces the canonical exterior's optimized scores were 270, 282 and 234, against a strict cutoff of 270. The middle trace gave comparison error $5413/10800$. On its shuffled and switched 54,720- and 72,000-row native prints, optimizing all pivots and all private variables gave 282 failures at the canonical boundary and zero at the honest one. Each restricted table extends to a proper query pair by keeping a forced flip and an optional nonflip at unused positions. These are finite support checks. Equations (4) and (5) and the optimized loss bound apply to the complete compiler. [Exact channel, source and native checks](../experiments/check_public_left_labels_on_the_genuine_folded_sat_image.py)
