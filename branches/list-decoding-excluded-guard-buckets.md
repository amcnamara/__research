# Deterministic recovery from excluded buckets on one guard layout

On a single public encoding of the native word, a routine can supply only *negative* predictions: one field projection value to discard at each requested position, with abstentions and errors allowed. If, for one satisfying word, the discarded values hit less often than a uniform guess by the margin below, a deterministic polynomial-time list algorithm recovers that word. Reports can depend jointly on the entire instance and can be adversarially correlated. All reports are made on the same compiled formula. This removes the need to regenerate a random dense parity instance for each query of the [random-bucket decoder](refuting-one-random-guard-bucket.md).

## One polynomial layout with short answers

Pack the $n$ native word bits in a fixed basis as coefficients of $`P\in\mathbb F_q[X]`$ of degree $`\lt d=\lceil n/\log_2 q\rceil`$, padding the final coefficient with zeros. Choose a polynomial-size binary field $q=2^b$ with $`2\le d\le q`$ and a surjective binary linear map $`\pi:\mathbb F_q\to\mathbb F_2^h`$, writing $`Q=2^h\le q`$. The case $d=1$ has only $q$ possible words. Make $h$ named guard outputs for each $`(z,\lambda)\in\mathbb F_q\times\mathbb F_q^\times`$ that encode
```math
                            \pi(\lambda P(z)).
```
These are explicit linear functions of the representative raw word. Use the [bounded-degree guard annotation and count-preserving lift](reading-witnesses-from-random-guard-parity-tests.md#realizing-the-masks-on-the-native-verifier) with these fixed functions. The resulting layout has bounded occurrence, growing incidence girth and the original fixed near-$`1/8`$ raw soundness on every NO. Every genuine raw word has an extension giving its prescribed tag values. Finite field arithmetic and the compiler are polynomial in $n$ and $q$; an irreducible binary polynomial of degree $b$ can be found by exhaustive search polynomial in $q$.

Suppose a table reports one bucket $`b_{z,\lambda}`$ or abstains at each position. Let $`\delta_z`$ be the fraction of multipliers with a report, $`e_z(u)`$ the fraction with a report equal to $`\pi(\lambda u)`$, and
```math
 \delta=q^{-1}\sum_z\delta_z,\qquad
 e(P)=q^{-1}\sum_z e_z(P(z)).
```
All fractions use all positions in the corresponding denominator. Define the signed score $`g_z(u)=\delta_z/Q-e_z(u)`$ for every prospective field symbol. The observed positive part $`t_{z,u}=\max(g_z(u),0)`$ gives an exact, polynomial-size table of rational numbers.

## Squared score and word recovery

The inner code satisfies
```math
       \sum_u g_z(u)^2\ \le\space
       \frac{q}{q-1}\left(\frac{Q-1}{Q}\right)^2\delta_z. \qquad (1)
```
Write $`\chi_s`$ for the additive characters in any fixed dual binary basis of $`\mathbb F_q`$. Each reported bucket indicator minus its mean is $1/Q$ times the sum of the $Q-1$ nonconstant characters of the projected symbol, with signs determined by its reported bits. For each nonzero output character $v$, as $`\lambda`$ traverses the nonzero field elements the lifted functional $`u\mapsto v\cdot\pi(\lambda u)`$ traverses *each* nonzero input character once. Indeed $`v\circ\pi`$ is nonzero, and multiplication by the difference of two distinct multipliers is surjective. Thus a nonconstant Walsh coefficient of $`g_z`$ is a signed sum of at most $Q-1$ terms divided by $Q(q-1)$. Across all coefficients the number of terms is $`(q-1)\delta_z(Q-1)`$. Apply Cauchy–Schwarz to each sum, then Parseval with the unnormalized sum over $q$ symbols. This proves (1), with no independence of reports.

For a word with $`e(P)<\delta/Q`$ and $`\delta>0`$, (1) implies
```math
 \frac{(\sum_z t_{z,P(z)})^2}{\sum_{z,u}t_{z,u}^2}
    \ \ge\ \frac{(q-1)(\delta-Qe(P))^2}{(Q-1)^2\delta}. \qquad (2)
```
Use $`\sum_z t_{z,P(z)}\ge q(\delta/Q-e(P))`$, sum (1) and divide. If the right side exceeds $d-1$ by a known inverse-polynomial margin, a deterministic algorithm lists $P$. The directly evaluated left side can give a stronger threshold on a given table. This list covers all words meeting the stated condition, so verification can select an exact raw witness without knowing $e(P)$.

Here is the algorithm. Normalize $t$ to have squared sum one (a zero table gives no score). Use multiplicities $`m_{z,u}=\lfloor T t_{z,u}/\|t\|_2\rfloor`$ at the interpolation points, with $T$ a sufficiently large polynomial in the field parameters and the reciprocal of the specified margin. The number of homogeneous conditions is at most $(T^2+Tq)/2$. The sum of true multiplicities is at least $`T(\sum_z t_{z,P(z)})/\|t\|_2-q`$. For weights $(1,d-1)$ a weighted-degree bound $`D_0`$ supplies more than $`D_0^2/[2(d-1)]`$ monomials. The score margin lets one choose $`D_0`$ strictly between the degree needed for more monomials than conditions and the sum of true multiplicities. Equivalently, take the smallest degree giving more monomials than conditions and test candidate roots. The resulting nonzero bivariate interpolant vanishes identically when restricted to $Y=P(X)$ because its forced root multiplicities exceed its degree. Binary field elimination and successive coefficient root extraction enumerate all such $P$ in polynomial time, including inseparable and repeated roots. The established multiplicity construction and the [project's explicit polynomial root procedure](coded-tangent-readout.md#an-explicit-decoding-threshold-for-an-imperfect-excitation) supply the details. Square-root rounding can use rational lower approximations of precision $1/T$, costing at most another $q$ in true score. [Koetter and Vardy, 2003](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf)

Consequently a deterministic producer meeting (2) on every YES for at least one word would prove $P=NP$ directly. Uniformly samplable classical or quantum reports with this guarantee for their **mean table** yield SAT in RP or BQP respectively: estimate all report frequencies to sufficiently fine inverse-polynomial additive error and apply the same interpolation. The Fourier bound for mean tables follows by convexity from (1), or by using report probabilities as weights in its proof. A producer that succeeds with inverse-polynomial probability for a single jointly drawn table can instead be repeated and its decoded words verified. All parameters and the achieved margin must hold on the same layout. For example fixed $Q$ and conditional hit rate $`e/\delta\le 1/Q-\epsilon`$ give a right side of $`(q-1)\delta Q^2\epsilon^2/(Q-1)^2`$. If $`\delta,\epsilon`$ have known inverse-polynomial guarantees in the original length, one can choose $q$ polynomially large enough beforehand. Native verification supplies soundness on every NO.

## A sharper bound for sound exclusions

Let $`U_z`$ be the set of field symbols hit by none of the reports at $z$. Suppose all reports avoid the symbols of one common genuine word, so each $`U_z`$ is nonempty. For a uniform symbol on $`U_z`$ of size $L$, write $`p_b(\lambda)`$ for its projected distribution. Its collision excess averaged over the nonzero multipliers equals
```math
  \mathbb E_\lambda\sum_b(p_b(\lambda)-1/Q)^2
     =\frac{q(1-1/Q)}{q-1}\left(\frac1L-\frac1q\right).
```
For distinct field symbols the collision probability is $(q/Q-1)/(q-1)$; expand the collision probability of two independent symbols from $`U_z`$ to get the formula. At a reported multiplier a bucket is absent, so its squared excess is at least $`1/[Q(Q-1)]`$ by Cauchy–Schwarz on the other $Q-1$ entries. It follows that
```math
 S=\sum_z\frac1{|U_z|}\ \ge\ 1+\frac{(q-1)\delta}{(Q-1)^2}.
```
Use the table $`t_{z,u}=\mathbf1_{u\in U_z}/|U_z|`$ in the same interpolation routine. Its squared norm and its sum at the true entries both equal $S$, giving score ratio exactly $S$. This procedure weights the more informative addresses more heavily. Soundness with respect to every potential witness is stronger than the required joint correctness for a single witness. With many distinct witnesses a sound table can leave an exponentially large list and then cannot meet the threshold. Independent isolation supplies a one-word promise with inverse-polynomial probability when only sound refutations on such inputs are available.

**Size of the surviving list.** Let $L$ distinct degree-$`\lt d`$ polynomials avoid all the reports. A uniform pair of distinct such polynomials coincides at at most $d-1$ of the $q$ addresses. At a noncoinciding address they collide after projection with probability $(q/Q-1)/(q-1)$. For uniform independent choices from the $L$ polynomials this bounds the expected bucket collision probability, including the probability $1/L$ of choosing the same polynomial. At every reported position some bucket is missing, giving the same excess $`1/[Q(Q-1)]`$. Rearranging yields
```math
 \delta\le\frac{(Q-1)^2}{q-1}\left(d-2+\frac{q-d+1}{L}\right).
```
Thus the directly constructive sound threshold is also where the two-polynomial collision calculation begins to bound the full list. For $Q=2$ this scale is necessary: take all degree-$`\lt d`$ polynomials vanishing on $`s\lt d`$ fixed addresses. Report the nonzero bucket for every multiplier there. Then $`\delta=s/q`$ and $`q^{d-s}`$ candidates survive. Taking $d-s$ unbounded but $o(d)$ gives a superpolynomial list arbitrarily close in relative terms to the sufficient threshold when $d$ grows.

The single-address inequality for sound reports is sharp also for larger alphabets. When $h$ divides $b$, identify the buckets with the subfield $`\mathbb F_Q`$ and take $`\pi`$ to be a nonzero $`\mathbb F_Q`$-linear functional. Use $`U=\{u:\pi(u)\ne0\}`$. Exactly the $Q-1$ nonzero subfield multipliers exclude a bucket. If $`\pi(\lambda u)`$ is proportional over $`\mathbb F_Q`$ to $`\pi(u)`$ with scalar $c$, then $`\pi((\lambda-c)u)`$ vanishes identically, forcing $`\lambda=c`$. Otherwise the two functionals have full two-dimensional joint image, and every projected symbol occurs on $U$. Substitution of $`|U|=q(1-1/Q)`$ and $`\delta_z=(Q-1)/(q-1)`$ attains equality in the bound for $`1/|U|`$.

Blind uniformly random reported buckets give $`g_z(u)=0`$ in expectation for every $u$, even though most reports miss a given symbol when $Q$ is large. The construction problem on the printed native instance is to obtain the excess above that baseline. Restricting raw 2-SAT to a few marked guards and the canonical low-degree moment relaxation both have explicit [pinned-bucket limitations](refuting-one-random-guard-bucket.md#why-restricting-just-the-new-guards-does-not-certify-a-bucket). The [finite checker](../experiments/list_decoding_excluded_guard_buckets.py) exhausts inner controls and compares the word-level interpolation against direct evaluation.
