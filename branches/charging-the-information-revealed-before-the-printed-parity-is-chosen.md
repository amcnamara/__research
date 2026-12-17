# Charging the information revealed before the printed parity is chosen

December 17, 2026. BIAS, family 947, r1875.

Consider any proper old formula with a unique solution. Flip the old variables independently in the old clauses alone. In the [full generator at parameter one](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) the resulting old solution $X$ is uniform on $n$ bits, with $`n=\lfloor m/k^3\rfloor`$, $`m=2^k`$. Denote all independent exterior data by $D$. This includes the measurement coefficients and the late tapes. Use a good contradiction core. Fix order and signing independently of the draws. The two parties have the old clauses and the exterior respectively. For a fixed base formula the old input is a function of $X$. Neither the receiver nor a printed algorithm is given a solution.

Allow private randomness, public coins $C$, arbitrary messages and at most $`m^b`$ turns in either direction combined, for fixed $b$. All alphabets may be finite of arbitrary size. Count every timing or control signal observable across the split. The receiver chooses a parity and a correction on at most $h$ physical positions, for fixed $h$. Its report $R$ may depend on its private coins. Use a fixed valid replacement for malformed outputs. Let $`\Pi`$ comprise all messages, with turn boundaries, up to the local choice of $R$. Include the report in the communication if it is sent across the split. Set
```math
 I=I(X,D;\Pi\mid C),\qquad J=I(X;R\mid D,C).
```
Information is in bits. No private coins are in the conditioning. The first cost measures the entire conversation, including disclosure in the direction of the old clauses. The second counts only what the finished mask and correction reveal about the old word to an observer of the exterior. It applies even to a joint algorithm with no prescribed split.

Let $S$ be the actual signed score with the distinct-hit indicator, and $A$ the mean signed score of the same report substituting a fresh uniform address by the protected reservation. Use
```math
    p_*=(d)_{2k}/d^{2k},\qquad \sigma=\sqrt k/m,
    \qquad \Delta=\mathbb E(A-S),\qquad
    L_0=\mathbb E_D\Lambda(D).
```
Here $`\Lambda(D)`$ is the [best negative pure mean](a-polynomial-choice-at-the-best-fresh-address-score.md). It is $`\Theta(\sigma)`$ on typical exteriors and can be approached from the signed clauses in uniform polynomial time. Unconditioned signs are used throughout.

## Three prices

For every fixed positive integer $a$, with constants allowed to depend on $`a,b,h`$, put $`\lambda=\min(1,I/n)`$. The following bounds hold:
```math
 \begin{aligned}
 |\Delta|&\le 2p_*\lambda+O(k\lambda/n)+O(m^{-a}),                      \qquad(1)\\[0pt]
 -\mathbb E S &\le L_0+p_*\lambda+O_h(\sigma/k)+O(k\lambda/n),            \qquad(2)\\[0pt]
 |\Delta|&\le \sqrt{2p_*(\ln 2)J}+O(J)+O_a(m^{-a})\quad(J\to0).         \qquad(3)
 \end{aligned}
```
In (2) we can use any fixed large $a$. The conversation prices are attained to leading order by the same rule, including at $`\lambda=\Theta(\sigma)`$. The report price is attained separately for vanishing inverse-polynomial $J$. The attaining readers can be implemented on the signed family where binary equations recover the old solution. On general unique old inputs those implementations would still need to produce the old reply. The inequalities give necessary costs, with **no** upper bound on the information available to arbitrary polynomial algorithms.

For example at the order of the calibrated advantage, a comparable real versus fresh contrast can require order $`n\sigma=\Theta(k^{-5/2})`$ bits of communication information while the reported mask alone may disclose just order $`\sigma^2`$ bits. A constant additive error in an information lower bound would obscure even the first cost.

[Cai and Zhu, version 1, Theorem 5.1 and Section 6](https://arxiv.org/pdf/2611.02684v1#page=16) bound prediction of a finite-field inner product by the sum of two divergences and give the information cost up to a universal additive constant. Here the prediction target can use all the downstream gates and a few unknown early taps, only valid hits count, and the desired information can vanish. We use a first crossing of two likelihood maxima. Merely controlling the error at leaves with small final likelihood would lose the factor $`p_*`$ on the other leaves.

## A bounded rectangle

Expectations in this step are under the original independent $`X,D`$. For nonnegative factors $`f(X),g(D)`$ of means at most one, bounded respectively by $`2^u,2^v`$, and any rule depending only on the exterior once fixed, we have
```math
       |\mathbb E f(X)g(D)(A-S)|
                \le m^{c_h} 2^{(u+v-n)/2}.                            \qquad (4)
```
The same estimate holds for the difference of distinct-hit indicators and for the product $`A(A-S)`$. An exterior-dependent randomizer independent of the old input given $D$ is allowed by averaging. The constant exponent is independent of the rule.

Here is the dependence check. Sum separately over the reported supports, at cost $`m^{O_h(1)}`$. For each one, reserve one raw measurement chain per address bit by wiring alone, avoiding every tapped internal name, terminal reading and copy of such a reading. Change those answers one at a time as in the [one-row hybrid](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word). At the changed chain leave its full independent affine row $P$ free. Fix all other generator coins and all already substituted answers. For each old word, the two proposed scores at that step are determined by the exterior and at most $`O_h(k)`$ bits independent of $P$. Use the other aggregate bits, the partial sum excluding this chain in its own bit, and the inspected early values with that summand removed wherever present. The marker is fixed on the real branch. No ordinary common coordinate survives in the parity difference. In particular the exterior can still choose an arbitrary mask after seeing $P$. For the extra factor $A$, the full substitute uses no reserved readings, so the same convention with the other taps suffices. These are analytic classes of old words. Their values are not supplied.

On one such class $U$, the hybrid difference is the character $`(-1)^{P\cdot (1,X)}`$ times a bounded coefficient of $P$ with the rest of the data fixed. Include the indicator of reporting this support in that coefficient. For fixed $P$ average the old variable first. The squared norm of this character sum over uniform $P$ is exactly
```math
  \mathbb E_P\left(\mathbb E_X f(X){\bf1}_U(X)(-1)^{P\cdot(1,X)}\right)^2
       = 2^{-n}\mathbb E_X f(X)^2{\bf1}_U(X)\le 2^{u-n}.
```
Use Cauchy–Schwarz including the other generator data and $`\mathbb E g^2\le 2^v`$. Sum over the guesses and hybrid steps. This proves (4), including for a hidden correction chosen after observing the entire exterior. No correctness or validity condition was imposed on the transcript.

## Charge the first crossing

Fix public coins. Conditional on a reachable prefix $t$, the two inputs are independent. Write their densities relative to the original inputs as $`f_t(X),g_t(D)`$. Indeed each side's private tape must realize exactly its replies to the other side's fixed messages. The probability of these two conditions is a product. The same factorization leaves the receiver's private state independent of $X$ given the prefix and $D$. Only the speaker's density changes on the next message.

On a path let $`u_t(x)`$ be the smallest nonnegative integer with $`f_{t'}(x)\le 2^{u_t(x)}`$ at **every prefix** $`t'`$ up to $t$. Define $`v_t(d')`$ similarly on the exterior input $`d'`$. These maxima are over times and are evaluated at the actual inputs. They are not maxima over possible inputs. For instance, as pointed out in review, let the sender privately transmit $X$ with probability $`\epsilon=2^{-k}`$ and an independent uniform word otherwise. At every transcript the largest old density over possible inputs is $`1-\epsilon+\epsilon 2^n`$, but the information is at most $`\epsilon n`$ by revealing the private choice. The high density applies at the true input only when the transmitted word equals it.

Take a large fixed integer $B$ and put $`T=n-Bk`$. Let $H$ be the event that $`u_t(X)+v_t(D)\ge T`$ at some time. This is an event in the proof. Neither side has to detect it. Denote its probability by $`\eta`$.

First compare to a null distribution with the same public tape and conditional transcript law, and independent original inputs drawn separately from the whole transcript. Given a null path, crossing requires some pair of prefixes $`i,j`$ with $`f_i(X)g_j(D)\ge2^{T-2}`$. Each product has null expectation one on that path. The null probability is therefore at most
```math
                        q=(m^b+1)^2 2^{2-T}.
```
The divergence of the true joint law from this null law is $`I\ln 2`$. For any positive $w$, the tangent inequality for the logarithm, with test $`w{\bf1}_H`$, gives
```math
                     w\eta\le I\ln2+(e^w-1)q .
```
Use $`w=(T-(a+2b+6)k)\ln2`$, increasing $B$ below as needed. We get
```math
             \eta\le \min\left(1,\frac{I+O(m^{-a-2})}{n-O_{a,b,h}(k)}\right).
                                                                         \qquad (5)
```
This also works when the final input likelihood has decreased again. [The finite comparison](../lean/TwoPosteriorMaximaOnTheSignedConversation.lean) checks the union of prefix pairs and the divergence charge, with zero true masses allowed.

At a terminal transcript, restrict to paths that have not crossed. Given this transcript they are a union of at most $`(n+1)^2`$ input rectangles according to the values of the two levels, with sum below $T$. Restrict each posterior factor to its level. These factors still have means at most one. Apply (4) on each rectangle to the receiver's conditional rule. Multiply by the transcript probability and add. Taking $B$ large gives
```math
                    |\mathbb E{\bf1}_{H^c}(A-S)|=O(m^{-a-1}).            \qquad (6)
```

The first crossing itself also permits (4) for the distinct-hit test. At its **parent** prefix take the same pair of levels with sum below $T$. Fix the levels and integrate the next message. The conditional probability that the new level reaches the threshold depends only on the speaking side's input. In particular a private randomization on this side is integrated rather than conditioned away. Multiply this factor into the corresponding restricted density. It is at most one. Thus the same level bounds still apply. No later message or later correction choice enters this test. The sum of the prefix probabilities is at most $`m^b+1`$. The total error on either calculation is bounded by
```math
                 (m^b+1)(n+1)^2 m^{c_h}2^{-Bk/2}.
```
Choose $B$ to make this $`O(m^{-a-2})`$. Writing $`e(D)`$ for the fraction of uniformly substituted addresses with distinct hits, the crossing calculation gives
```math
                     \Pr(E\cap H)=\mathbb E[{\bf1}_H e(D)]+O(m^{-a-1}).
                                                                         \qquad (7)
```
The uniform address marginal is independent of which supports are later chosen, since each aggregate has one fresh summand. Formula (7) would be unjustified for a selected subset of high final-density leaves taken alone.

For any desired fixed power the event $`|e(D)-p_*|\gt C_a\sigma`$ has smaller probability with a suitable constant $`C_a`$. For a fixed measured suffix, the distinctness indicators over the $`m^2`$ roots have independence through an even order proportional to $k$. Use the moment bound for bounded independent averages at that order and then the triangle inequality in the same norm for averaging the suffixes. Markov gives the stated tail. Hence both sides of (7) are $`p_*\eta+O_a(\sigma\eta+m^{-a-1})`$. We never treated $H$ as independent of the hits.

On $H$, use $`|S|\le{\bf1}_E`$ and $`|A|\le e(D)`$. Equations (5) through (7) prove (1), since $`\sigma=O(k/n)`$. For (2) use just the price of $`{\bf1}_E`$ there. On the complement, (6) allows replacing the true score by the fresh score. Simultaneously all corrected choices have $`-A\le\Lambda(D)+O_h(\sigma/k)`$ outside the $`O_h(m^{-4})`$ exceptional event by [the diagonal comparison](a-polynomial-choice-at-the-best-fresh-address-score.md#actual-selection). Since $`\Lambda(D)\ge0`$, averaging proves (2).

## Charge just the report

For (3) take the comparison law that keeps $`(D,C,R)`$ jointly and resamples only $X$ independently. This is possible as an analytic test on **any** joint reader. The divergence to this law is $`J\ln 2`$, with no charge for the local private tapes in that quantity. Write $`G=A-S`$ and use a bar for expectations under this comparison. Now (4) with unit weights applies twice:
```math
 |\overline{\mathbb E}G|+
 |\overline{\mathbb E} AG|\le m^{O_h(1)}2^{-n/2}.
```
For the second use the same reported support in the two factors. Thus
```math
         \overline{\mathbb E}G^2
                  =p_*-\overline{\mathbb E}A^2+
                      O_h(m^{c_h}2^{-n/2})\le p_*+O_h(m^{c_h}2^{-n/2}).
```
In particular replacing the mean substitute by a second independently sampled sign in this variance calculation could lose the constant.

For $`0\lt t\le1`$, apply the exponential form of the same divergence inequality to $`\pm tG`$. One obtains it from the tangent bound by subtracting the log of the comparison exponential moment. Taylor's bound using $`|G|\le2`$ gives
```math
 |\Delta|\le \frac{J\ln2}{t}+\tfrac12 p_* t
                    +O(t^2)+O_h(m^{c_h}2^{-n/2}).
```
Take $`t=\sqrt{2J\ln2/p_*}`$ for $J$ small and positive, or the limit for zero. This proves (3).

## Actual readers and the two different constants

For attainability, use proper old formulas that can be solved, for instance disjoint connected components of size at most five. For each size from three to five one can enforce a unique assignment by forbidding every wrong local triple on every triple of the component. Thus there are such examples at every sufficiently large old size. Complementations preserve the family. The old side finds the word directly by enumerating at most 32 assignments per component. For larger components decline or take a stated separate clock. In the signed implementation use the old-name recovery, erasure, diagonal and table verification of the [public optimizer](a-polynomial-choice-at-the-best-fresh-address-score.md#actual-selection). On the successful early event these split the old input from the exterior without any dependence of the recovered name set on the old polarities. The information charges refer to the protocol on the split inputs. A reader on the joint print can implement its actions, with the small recovery errors below. No payload or key is supplied to that reader.

For the conversation, take a public coin of probability $`\rho`$ and send all $n$ recovered bits exactly on that event. Then $`I=\rho n`$ on the split, including the public coin in the conditioning. Inactive calls use the best fresh diagonal choice above, obtained from the exterior. Its real minus fresh **signed** difference averages to $`m^{O(1)}2^{-n/2}`$ in magnitude by (4) with the absolute value outside the expectation. Under this inactive rule $`-\mathbb E S=L_0+O(m^{-4}+k^2 2^{-13k})`$. We may fix the rule on the split to read the true erased data, so it is independent of $X$ given the exterior. On the joint print old-name recovery failure alone costs $`2^{-\Omega(k\log k)}`$.

On the active branch use the reply to find the true change. On $E$ take any changed diagonal bit. On a detected true miss take the empty parity. On a malformed table decline fairly. The negative actual expectation is $`p_*+O(m^{-4})`$. For each diagonal bit the fraction of fresh addresses both distinct and hitting it is $`p_* r/d+O(\sigma)`$, simultaneously except with probability $`O(m^{-4})`$. Here $`r=2k`$. This is the same moment estimate as for $`e(D)`$, applied to the joint indicator and summed over $d$ positions. Thus on that branch the chosen position has fresh sign at least $`p_*-O(1/k)`$ **when it was selected on a true hit**, whereas on a true miss our fair fallback has fresh sign zero. If we only sent the bits and used this fallback on every true miss, this would give contrast $`p_*+p_*^2+o(1)`$. The **empty parity** on each detected true miss has actual score zero by definition and fresh mean $`e(D)`$. The table tests true distinctness from the diagonal weight, even on repeated hits. Failure of table recovery or other checks costs $`O(m^{-4})`$. This yields
```math
 \begin{aligned}
  \Delta &\ge (2p_*-O(1/k))\rho-2^{-\Omega(k\log k)},\\[0pt]
  -\mathbb E S&=L_0+p_*\rho+O(\rho\sigma+m^{-4}).
 \end{aligned}
```
The active branch pays for its failures only when called. It matters here that the comparison includes the distinct-hit indicator **separately** at each evaluation. For an inverse-polynomial contrast the leading constant in (1) is attained. At the original advantage scale (2) has additive error $`o(\sigma)`$.

For the report bound permit the joint reader to solve the old components. Take private randomness only. When the true distinct change is a known nonzero vector $w$, tilt the uniform law on all physical parity masks $`a'`$ to
```math
               2^{-N_{\rm ph}}\big(1-\epsilon(-1)^{a'\cdot w}\big),
```
where $`N_{\rm ph}`$ is the number of physical names. Use pure parity and fixed empty correction. Draw a uniform mask and with probability $`\epsilon`$ set one of its positions in the support of $w$ so as to separate. On a miss or a decline use the uniform law. These rules take bounded fair coins for dyadic probabilities. Always validate a nonzero proposed change before using the tilt. Even if an extraction check errs the report is still either obtained by the same tilt on some nonzero vector or is uniform.

By Walsh orthogonality the actual separation sign has mean $`-\epsilon`$ on success. A distinct fresh entry can receive that same mean only with **the identical change**. Different roots have different group sums, except on the original negligible failure event. A uniform substitute address has the same root with probability $`m^{-2}`$. The divergence of each tilted law to uniform in bits is
```math
     \frac{(1+\epsilon)\ln(1+\epsilon)+(1-\epsilon)\ln(1-\epsilon)}
                    {2\ln2}
           =\frac{\epsilon^2}{2\ln2}+O(\epsilon^4).
```
Averaging this divergence bounds the conditional information from above, since the true marginal minimizes it at each exterior. The report includes no flag or private coin. Hence for vanishing inverse-polynomial $`\epsilon`$,
```math
      \Delta=(p_*+o(1))\epsilon,\qquad
      J\le(p_*+o(1))\epsilon^2/(2\ln2).
```
The matching lower bound on $J$ follows from (3). This uses public gates to sample a law on the **actual** names. A larger analysis cost for identifying the old word in arbitrary instances is not covered by this comparison.

All turns, public table operations, mask enumeration and verification admit the stated polynomial caps for the indicated old components, with default outputs on arbitrary inputs. Dyadic probabilities of the required scales can use $`O(k)`$ bits with arbitrarily small fixed inverse-polynomial rounding error. The remaining masks use linearly many fresh bits in the printed arity. On arbitrary old unique instances, bounded-turn information alone controls neither the local work of obtaining the reply nor which data a joint polynomial algorithm inspects.

## Verification

The [private conversation and signed control](../experiments/stopping_a_dialogue_before_the_address_changes_its_hit_rate.py) and the [two finite inequalities](../lean/TwoPosteriorMaximaOnTheSignedConversation.lean) passed on a clean archive of `e3b7ac883`. Lean 4.19 with trust zero reported the standard axioms only. The reductions from the generator and the transcript are handwritten.

* Two sides with 16 inputs each sent six alternating adaptive private-coin replies. All 16,384 input and reply combinations were checked by both direct likelihood multiplication and the posterior product. At threshold four, the two running levels crossed with mass $`24829/32768`$. Checking whether the current levels ever crossed would give $`2975/4096`$. Their final values alone give $`21903/32768`$. The independent null path crossed with mass $`1703/16384`$.
* For an inner-product-one test on those inputs, integrating the speaker's last coin at each parent gave joint crossing and hit probability $`94073/262144`$, equal to the terminal enumeration. The product of the two probabilities is $`372435/1048576`$. This checks the conditioning distinction in (7), without claiming a small asymptotic error at four bits.
* On the shuffled 5,118,749-clause control, the old half solves its 222 odd-literal parity equations. The receiver recovers the projection table. Check all 32 keys by independent representatives and verify both actual words of the starting print. Every key has four distinct hits. An active choice of a least frequent changed diagonal has substitute separation $`12/32`$ on 20 keys, $`8/32`$ on eight and $`16/32`$ on four.
* With a private transmission branch of probability $`1/16`$ and the conditional parity draw on the eight diagonals, the transcript discloses $`37/16`$ bits on all uniform old flips. Its report alone discloses approximately 0.0024673 bits. The latter uses the exact sampled probabilities and numerical logs. Every key has actual separation $`17/32`$ and fresh separation $`129/256`$. This control uses the private coin for the branch, so its value is absent from the report conditioning.

```sh
python3.13 -B experiments/stopping_a_dialogue_before_the_address_changes_its_hit_rate.py --signed
D="$PWD"
(cd ../math && ~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/TwoPosteriorMaximaOnTheSignedConversation.lean")
```
