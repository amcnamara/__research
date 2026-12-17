# When two affine tags omit opposite parts of the measurement

December 17, 2026. BIAS, family 947, r1882.

In the [two-score argument](why-two-address-scores-can-share-an-unseen-measurement.md) each tested product left one whole coefficient row free. Here even two hidden signs can depend between them on **all** the challenge randomness. They need only omit opposite arguments of a product. A single Cauchy inequality removes them, leaving a publicly simulable test with a cost for repeated arguments. A signed example spends its entire squared signal on repetitions.

## The comparison

Use the [same odd-power print](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$. Start with any sufficiently large unique payload and let $X$ be its solution preceded by a one and padded with zeros to length $v$, the next power of two. Only its length and the formula are given. Write $`N=2^v`$, $`K=\mathbb F_N`$, and $`\chi_X(R)=(-1)^{X\cdot R}`$ using binary coordinates. Field multiplication and the binary dot product are distinct. To build the field uniformly start with the trace-one element $1$ over the binary field. At each doubling adjoin $z$ satisfying $`z^2+z=a`$ for the current trace-one element $a$. The absolute trace vanishes on $`u^2+u`$, so the quadratic is irreducible. Since $z$ has relative trace one, $`az`$ has absolute trace one. Standard arithmetic in this tower takes polynomial time in $v$.

Draw independent uniform $`U,V,W\in K`$. One measured root bit has value
```math
                  T=X\cdot (W+UV).
```
Use ordinary affine rows on the payload, setting all coefficients on extra variables to zero. Choose the shares of this row uniformly subject to the sum, including the constant coefficient, with fixed zeros on unused inputs. Use independent rows for the other $`26k-1`$ measured bits. Thus the aggregate row is uniform even at each fixed $`U,V`$. Include in the old formula any fixed polynomial number of polynomial-size Boolean computations on the payload and public parameters, converted to proper ternaries with a unique extension. For example tag bits $L$ and $R$ can have signs $`f_X(U)`$ and $`g_X(V)`$, given the other frozen data, including $W$. They cannot use the opposite variable, even indirectly through the printed coefficients. Such bits can use all the payload bits. Choose the power-of-two source arity polynomially large enough to fit the old formula inside $`\lfloor m/k^3\rfloor`$, as in [the tree construction](why-two-address-scores-can-share-an-unseen-measurement.md), and fix unused inputs. Here the computation sizes are polynomial in the payload length before this padding.

Freeze everything except $`U,V`$ and fresh public scoring coins. In particular keep the late random data, signs, layout, all other independent rows and their answers, and the independent share coins fixed. A public function $`A(U,V)\in[-1,1]`$ may be the mean of a polynomial-time bounded randomized score. It can use the reduction's generation data and guesses of the other answers. The correct guesses are fixed for every $`U,V`$. It must be possible to simulate it without $X$ on **all** calls, with polynomially many possible fixed guess strings. It can for instance take half the difference of two scores at root bits zero and one. All names, including partial XORs, used in the scores must get their actual prescribed treatment.

Allow the coefficient of that comparison to be multiplied by an inner product of two real vectors $`f_X(U),g_X(V)`$ of norm at most one, in any finite dimension. The vectors enter only in the hypothesis, and can even encode equality of two long strings by coordinate vectors. The conditional signed difference between the true bit and a fresh fair bit then has the form, up to the frozen sign $`\chi_X(W)`$,
```math
     \rho=\mathbb E_{U,V}\chi_X(UV)A(U,V)
              \langle f_X(U),g_X(V)\rangle .                 \qquad (1)
```
Indeed at the true bit the score minus the average of the two scores is its half difference times $`(-1)^T`$. An explicit sum of polynomially many such terms with polynomially bounded total weight is allowed by splitting it into its terms. Terms may mark the support in the scorer and emit zero on any mismatch. This allows selection depending on the whole print. It gives no license to move an arbitrary unknown gate depending jointly on $U$ and $V$ into either hidden factor.

**Sufficient condition.** A uniform inverse-polynomial lower bound on the mean of $`|\rho|`$ over the freezes for every sufficiently large unique payload with good core would give $`\mathrm{NP}=\mathrm{RP}`$. The absolute value here follows the average over **both** arguments. The same holds if the signal first appears in a sum as above. A nonnegligible absolute difference on individual pairs alone is insufficient.

## Stop after one pairing

The rectangle argument in [Viola and Wigderson, Lemma 3.4](https://theoryofcomputing.org/articles/v004a007/v004a007.pdf#page=20) uses repeated squaring for functions missing one argument. [The field inner-product estimate quoted in Lemma 5.3 of arXiv 2612.17397](https://arxiv.org/pdf/2612.17397#page=9) compares cylinders to uniform inputs on specified product levels. Here the score $A$ can see **both** arguments. We need to leave one transform unevaluated for a search algorithm.

Write $`f=f_X`$ and $`g=g_X`$. Apply Cauchy to the inner product over $V$ and vector coordinates, using $`\mathbb E\|g(V)\|^2\le1`$. Expand the square and use $`|\langle f(U),f(U')\rangle|\le1`$. For an independent copy $`U'`$ this gives
```math
\begin{aligned}
 |\rho|^2
 &\le \mathbb E_V\left\|\mathbb E_U
             \chi_X(UV) A(U,V) f(U)\right\|^2\\[0pt]
 &\le \mathbb E_{U,U'}\left|\mathbb E_V
             \chi_X((U+U')V) A(U,V) A(U',V)\right| .         \qquad (2)
\end{aligned}
```
[HiddenRows.pairSum](../lean/PairingHiddenFieldRows.lean) checks the unnormalized second bound including the first Cauchy step. Divide by $`N^4`$. Subtraction there is addition here.

Pairs with $`U=U'`$ contribute at most $`1/N`$. For distinct arguments compute the public product on a fresh uniform challenge $P$ by setting $`V=P/(U+U')`$. Use independent coins for its two factors at the same frozen data. The Fourier coefficient of the resulting mean at $X$ is exactly the inner expectation in (2). No hidden coordinate is queried.

If the mean absolute signal is at least $`\delta`$, the mean square is at least $`\delta^2`$. Setting repeated-row terms to zero leaves mean absolute correlation at least $`\delta^2-1/N`$. For large payloads and inverse-polynomial $`\delta`$, at least $`\delta^2/4`$ of the joint freezes and row pairs have absolute correlation at least $`\delta^2/4`$, since the correlation is at most one. Try polynomially many independent samples, both signs, and all fixed guesses. Apply [Goldreich and Levin, Lemmas 1 and 4](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) at each such choice. Independent evaluations, coin rounding to negligible error, generation, list decoding and checking the original payload have polynomial worst-case caps. Correct guesses of the other measured bits cost at most $`2^{26k-1}`$ trials. A polynomial-size split uses the triangle inequality first. The [core sampling, verification and isolation argument](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word) gives one-sided search. In particular no promise about a false guess has to be tested.

For a fixed number $j$ of arguments with challenge their product plus $W$, a product of scalar factors of absolute value at most one each omitting some argument works as well. Group them by one omitted argument. At each of the first $`j-1`$ steps remove the group omitting the next argument by Cauchy outside that argument, duplicating that argument independently in the remaining integrand. After duplication each remaining group still omits its designated argument. The phase coefficient changes from the product of arguments to the product with the duplicated argument replaced by its pair difference, by distributivity. At the last step the last hidden group is independent of the final argument, so take the absolute value of the average over that argument. The left side is now $`|\rho|^{2^{j-1}}`$, and the right uses $`2^{j-1}`$ public evaluations and a loss at most $`(j-1)/N`$ for zero differences. The fixed bound on $j$ matters.

## What a public matrix must do

For fixed frozen data suppose the real rank of $A$ is $s$. Then
```math
                     |\rho|\le\sqrt{s/N}.
```
Indeed $`H(U,V)=\chi_X(UV)`$ has orthogonal rows of squared norm $N$, by nontriviality of the character and field division. Multiplying each entry by $`\langle f(U),g(V)\rangle`$ is a compression of $`H\otimes I`$ by the contractions taking basis vectors to their tensor products with the corresponding hidden vectors. Thus the operator norm stays at most $`\sqrt N`$. The sum of singular values of $A$ is at most $`\sqrt s`$ times its Frobenius norm, at most $`N\sqrt s`$. Pairing the matrices and dividing by $`N^2`$ proves the bound.

There is an exact test when the public matrix uses one character per row,
```math
  A(U,V)=(-1)^{\pi(U)\cdot V},\quad
  D_X(U)=\pi(U)+M_U^\top X,\qquad M_U V=UV.
```
Here $`\pi`$ is a public binary vector function. Use $`p_a=\Pr[D_X(U)=a]`$. The optimal square of (1) over unrestricted hidden unit vectors is exactly
```math
               C_X=\sum_a p_a^2=\Pr[D_X(U)=D_X(U')] .          \qquad (3)
```
The right side of (2) equals this by orthogonality. For the converse take $`f(U)=e_{D_X(U)}`$ and
```math
                g(V)_a=p_a(-1)^{a\cdot V}/\sqrt{C_X}.
```
These are unit vectors and give $`\rho=\sqrt{C_X}`$. This is a bound on what factors could do. It does not suppose a sampler can compute the vector of probabilities.

A single collision at distinct rows gives the **only** possible answer
```math
           X=(M_{U+U'}^\top)^{-1}(\pi(U)+\pi(U')).
```
Just sample pairs and verify this candidate, with probability of success at least $`C_X-1/N`$ per trial at the correct guesses. Full rank by itself can be misleading. For $`\pi(U)=M_U^\top a`$ with $a$ nonzero the rank is $N$, but (3) is $`1/N`$ for every $`X\ne a`$ and one for $`X=a`$.

Two consequences restrict a search for public selectors.

* For any map $F$ to bit strings of fixed length, let $`\pi(U)=R F(U)`$ with $R$ a uniform binary matrix independent of $F$ and $X$. This includes hashing the entire vector of clause violations on a candidate built from $U$. For $`U\ne U'`$ equal residuals cannot give a collision since $`M_{U+U'}^\top X\ne0`$. Distinct residuals give probability exactly $`1/N`$. Thus $`\mathbb E_R C_X\le 2/N`$, even for hidden vectors chosen after seeing the hash. Choosing adaptively among polynomially many such hash proposals still fails by bounding their maximum by their sum.
* If $`\pi`$ is quadratic over the binary field, let $`B_a u=\pi(u+a)+\pi(u)+\pi(a)+\pi(0)`$. At fixed nonzero difference $a$, the collision probability equals $`2^{-\mathrm{rank}\,B_a}`$ if
```math
              X\in(M_a^\top)^{-1}
                   \big(\pi(a)+\pi(0)+\mathrm{im}\, B_a\big)
```
and zero otherwise. This follows from the equal sizes of the nonempty fibers of a linear map. If distinct collisions have probability $`\eta`$, a fraction at least $`\eta/2`$ of differences have conditional probability at least $`\eta/2`$. Each gives a public affine list of size at most $`2/\eta`$ containing $X$. This is a restriction on a quadratic vector map of the **row**. [Quadratic signs from clause errors](what-a-polynomial-fingerprint-of-the-clause-errors-reveals-at-a-proposed-address.md) give a different affine-list test on the challenge.

## A physical correction

Here is how one term of (1) can arise on the [full signed layout](one-public-parity-law-with-equal-gain-at-every-legal-address.md). Let $L$ and $R$ be two common bit readings with the stipulated dependence. Use the first aggregate bit $T$ as a third reading. These refer to actual signed names. A fixed tape can name physical positions upfront on a specified signed layout. Without such alignment an applicability condition must account for how the reader chooses the names, including their polarities. The generator can split by the chosen names and score zero for a mismatch. Such a restriction can lose the entire signal.

Use the public group quotient and all $`2^b`$ high images. Choose one target image $a$ uniformly, an independent uniform group mask $B$, and one independent uniform diagonal position $i$. Use group parity lifted onto all corresponding loops with the recovered polarities. Correct by the value of loop $i$ times the bit
```math
                    B\cdot a+[L+R+T=0]
```
in binary arithmetic. This is one table on four physical positions, with all constants absorbed. A public sign multiplier can reverse the predicate. At a full-distance candidate whose high image is $h$, the diagonal changes with probability $`r/d`$ over $i$. If it does not change, the cut difference is $`B\cdot h`$, fair since $`h\ne0`$. Otherwise it is $`B\cdot(h+a)+[L+R+T=0]`$. The mask gives fairness except at $`a=h`$. Thus the success probability is
```math
           \frac12+\frac{r}{2d\,2^b}(-1)^{L+R+T}.            \qquad (4)
```
Changing the bit $T$ also changes the high image. The same calculation uses the **new** one. With both readings retained and the same print and reader, a uniform fresh bit has success exactly $`1/2`$. The pointwise scale in (4) is below the calibrated advantage. A signed signal at that scale, if supplied uniformly, would still suffice.

In the reduction discard a comparison unless **both** choices of the bit have full distance and two nonzero endpoints. These are calculations on the two candidate addresses, using guesses for the other measured bits, in the scorer alone. Include also the [earlier public and high-list gates](charging-a-correction-against-the-same-printed-parity.md#which-hidden-value-survives-all-the-addresses). Give zero on any failure. Before those gates the probability that both candidate pairs pass is
```math
             \left((d)_r/d^r\right)^2 (1-2^{1-d})^2=\Omega(1).
```
Indeed their high arguments are distinct, so two independent evaluations per high row follow already from independent offset and linear coefficients. Two-point interpolation gives independent low and initial bits. Subtract the unconditional high and public failure bounds, and charge the [untested suffix failure](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator) unconditionally. All surviving signed terms, with their actual probabilities, go into (1). The probability of retention by itself gives no lower bound on the signed mean.

## A signal exhausted by repeated rows

Take the four-bit field defined by $`t^4+t+1`$, set $`X=9`$ in little-endian binary coordinates, and write
```math
       q(u)=u_0u_1+u_2u_3,\qquad D=M_V^\top X.
```
Use an independent fair bit $s$ and hidden bits
```math
       L=q(U+X)+s,\qquad R=q(D)+D\cdot X+W\cdot X+s.
```
Each single factor gives zero correlation with the target sign after averaging $s$, as does the target sign alone after averaging $W$. In the joint sign the exponent reduces to $`q(U+X)+q(D)+D\cdot(U+X)`$. The identity
```math
        \sum_u (-1)^{q(u)+D\cdot u}=4(-1)^{q(D)}
```
follows by multiplying the two two-bit sums. Thus even at fixed $`W,s`$ the signed mean is $`1/4`$. The public profile for that calculation is $`A=1`$, so (2) has only repeated-row terms. Its upper bound $`1/16`$ on the squared mean is attained. The same construction with any even binary dimension and paired quadratic monomials gives $`1/\sqrt N`$.

The [finite signed check](../experiments/pairing_hidden_affine_factors_at_a_genuine_power_reading.py) uses the reduced protected circuit with eight high images, four hits and eight loops. It checks the old gates on all $`8192`$ choices of $`U,V,W,s`$ and gets sign sums $`0,0,0,2048`$ for the target, its two products with one factor, and its product with both. The corresponding mean success in (4) is $`65/128`$. It also checks the sixteen public profiles $`\chi_a(UV)`$ on all distinct row pairs. Only the matching label gives nonzero correlation there.

For a representative of each joint sign it constructs the full signed print with $`4614875`$ clauses on $`1110940`$ physical positions. Only arity and shuffled clauses enter the reader. The three fixed physical literals $`-1085342,980124,422125`$ are part of the rule for this layout. Generator checks verify the intended meanings, both actual words, and the recovered diagonal quotient. The test enumerates all $`8\cdot256\cdot8`$ public tapes. It inverts the constant of the first untapped share, recomputes the early chains, odd powers and downstream words, then averages that result with the real score, keeping the original print and reader. The substituted pair need not satisfy the old clauses. The two real scores are $`17/32`$ and $`15/32`$, each with fair-bit baseline $`1/2`$. All $`8192`$ choices were checked at the source level. Only these two representatives went through the entire signed reader.

The Lean calculation uses Lean 4.19 at trust level zero with standard axioms. It checks the finite pairing inequality, leaving the simulation, field construction, decoder and signed circuit argument above on paper and the reduced cases in Python. No score with sufficient mass on distinct rows for general payloads has been established.
