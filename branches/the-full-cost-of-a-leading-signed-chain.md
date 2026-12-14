# The full cost of sampling the leading signed chain

On a connected unsigned 24-copy path let the two opposed matchings have $n$ free cycles of six physical parities each. The signed rewards read from the first spacer coefficient form an open chain on all $n$ orientations. Give a proposal the true selector-phase probabilities, its exact normalized leading signed-chain law in each phase, and the true microscopic completion conditional on both phase and orientations. At sufficiently strong fixed original strengths its full relative second moment satisfies
```math
                              \log C=\Theta_a(n\theta^4),
                  \qquad \theta=3/(1024^{k_s+1}-1).
```
The bound holds for every signing of the chain, including a mix of both signs. Six-site cycles at these same fixed strengths admit an exact expected-polynomial sampler for the full target, with $C=1$. [Full sampler for short cycles](sampling-short-neutral-opposition-cycles.md) · [Second-order physical field and actual transfer](a-physical-field-in-the-second-spacer-coefficient.md)

Here $`C=\sum_\omega P(\omega)^2/Q(\omega)`$ on complete physical states. The rate is uniform when $a$ is fixed and $`J=k_s`$ ranges over all sufficiently large multiples of five, up to an additive $`O_a(n4^{-N})`$ in $`\log C`$ for $N$ selectors. Consequently, even the grant of the correct phase and microscopic conditionals gives polynomial second moment on these growing-strength chains precisely when $`n\theta^4=O(\log n)`$. Bounded moment requires and suffices that $`n\theta^4=O(1)`$. The first threshold corresponds to $`40k_s\ge\log_2 n-\log_2\log n-O(1)`$. Adding the two computed quadratic terms gives another two-state chain. At $`J=k_s=(\log_2 n)/50+O(1)`$ its full $C$ tends to one, while the first-order proposal costs $`\exp(\Theta_a(n^{1/5}))`$. The changing-strength statements concern importance weights under the same phase and completion grants.

## Printing the chain

Give cycle $i$ ordered physical parities $`(x_i,1-x_i,x_i,1-x_i,x_i,1-x_i)`$. In the first round require opposition on the three consecutive pairs. In the second round offset those pairs by one around that cycle. The full support is the $2^n$ independent orientations with weight $3n$. Reserve the first positive rail of every cycle for a spaced repetition. The next pair of rails serves its left link and the final pair serves its right link. For a signed link $`x_i\oplus x_{i+1}=t_i`$, cross the corresponding right and left rails so that equal physical parity on the two paired sites rewards the signed agreement. Cross their two mates as well. All incidence slots lie on different physical sites. Denote the number of satisfied signed links by $S(x)$.

On each physical pair, cross all $504^2$ ordered pairs of distinct native controls, using one round. A paired block is $c,f,1,1,1,1$. A marked control block is $c,1,c,1,1,1$, using the first two repeats of that native control on the first positive rail. All remaining work letters use two true equality buffers apiece, and the surplus buffer tail isolates the probe and demand. These are true equality controls in each homogeneous phase. The physical calculation includes their possible failures in the actual minority ensemble. The total allocation is two equality letters per work letter plus at least five for the tail. In the original large-$`J`$ inventory the equality count is $2aJ(4s^2-4s)$ at selector side $s$, and exceeds this allocation. Both the control-coupled and spaced arrangements are permutations of exactly the same labels as the fully separated reference. [Original labeled control index](../experiments/crossed_control_rows_on_the_xor_path.py) · [Chain printer, probe and both matching lists](../experiments/leading_cut_chain.py)

## The first two coefficients after summing the work

Use the homogeneous phase $b$, and write $`V_e`$ for the number of false distinct native copy controls of physical site $e$ before repetition. Conditional on the complete parity word, the entire collection of $`V_e`$'s is independent, with one law for each parity value, also independent of the work outside the copies. To verify this stronger form of parent independence, introduce a dummy variable $t$. For fixed neighboring parents, let $`D_{b,z}(\lambda)=C_b(\lambda)^{24}G_b(z;\lambda)`$ be the closed polynomial conditioned on physical parity $z$. Complementing the preferred active outputs on all 24 copies leaves $z$ unchanged. Thus the probability generating function of $`V_e`$ at supplied parents equals $`D_{b,z}(\lambda t)/D_{b,z}(\lambda)`$ for every parent assignment. The work factors over the physical sites conditional on the parents. Their loss laws are independent of the conditioning values, which proves the claim after averaging. Write $`\mu_u=\mathbb E[V\mid z=u]`$, $`s_u^2=\mathop{\mathrm{Var}}\nolimits(V\mid z=u)`$, $`m_u=\mathbb E[V^2\mid z=u]`$, and $`\gamma_b=\mu_1-\mu_0\in(1/2,2)`$. [Closed native tables](signed-pair-interactions-from-physical-row-order.md#two-distinct-controls)

In the reference order with work letters separated by two true buffers, the singleton sum is
$`A=A_*+a h_*\sum_e V_e`$, where $`h_*=h(0,1)+h(1,0)-2h(1,1)`$. The random term $`A_*`$ only uses work outside the copies and is independent of all $`V_e`$. The additive second coefficient at fixed work words also depends on the copy work only through its total false count. Indeed each triple of consecutive letters contains at most one work letter, and any ordinary false letter changes the same set of adjacent terms. Both this baseline expectation and its work variance are constant on the common-weight slice. The isolated probe gives a fixed contribution in its phase.

For a crossed physical pair $e,f$ the change in $A$ is $`dV_eV_f`$ and the change in the fixed-work additive second coefficient is $`d_2 V_eV_f`$, with $`d=2/21325,\ d_2=581064/90951125`$. A spaced marked site contributes $`gV_e`$ to the second coefficient only, $g=12/533125$. Two true buffers isolate each block's color coefficients. The work variance of $A$ also changes for the crossed pairs. The products $`V_eV_f`$ at different crossed pairs have disjoint physical sites and are independent at every complete orientation, including when their sites belong to a common logical cycle. Thus the extra quadratic term per crossed physical pair of parity $u,v$ is exactly
```math
 T_b(u,v)=d_2\mu_u\mu_v
       +a h_*d(s_u^2\mu_v+\mu_u s_v^2)
       +\tfrac12 d^2(m_u m_v-\mu_u^2\mu_v^2).
```
The middle term is the covariance of the new singleton sum with its baseline. The end terms are the expected additive color coefficient and half the extra singleton variance. Summing the two complementary pairs on each logical edge makes its nonconstant quadratic coefficient
```math
                    j_b=T_b(0,0)+T_b(1,1)-T_b(0,1)-T_b(1,0)
```
times the signed agreement indicator. This quantity is independent of the edge and its sign. It may be large relative to $g$. The sign test below cancels it exactly. [Native second-order table](a-physical-field-in-the-second-spacer-coefficient.md#two-consecutive-open-spacers)

Let $`P_b(x)`$ be the actual canonical chart probability of the complete orientation. For an additive chart constant $`c_b`$ we have
```math
 \log P_b(x)=c_b+\theta d\gamma_b^2S(x)
             +\theta^2\!\left(j_bS(x)+g\gamma_b\sum_i x_i\right)+E_b(x).
```
Flipping one logical bit changes six physical parities. The local estimate gives
```math
                 |\Delta_i E_b|\le6e_2+4\,2^{-N},\qquad
                 e_2=512\xi+128(120\xi+1008a\theta)\zeta^2.
```
At fixed admissible $a$, choose all sufficiently large $`J=k_s`$ divisible by five so that $`6e_2\le g\theta^2/8`$. The constants below can be chosen uniformly throughout this range. [Local error in an actual chart](a-physical-field-in-the-second-spacer-coefficient.md#a-quadratic-approximation-localized-to-changed-parities)

## Relative entropy at a center with opposite neighbor preferences

The leading proposal is $`Q_b(x)\propto\exp(\theta d\gamma_b^2 S(x))`$. Consider centers with disjoint triples of consecutive vertices, for example $`i=2,5,8,\ldots`$ in one-based indexing. There are $`\lfloor n/3\rfloor`$ of them. Reveal every noncenter bit. A center is tied when $`x_{i-1}\oplus t_{i-1}\ne x_{i+1}\oplus t_i`$, so either center value satisfies one link. Under $`Q_b`$, the centers are independent conditional on the revealed bits and every tied center is fair. This stays true with any common pair coefficient on the signed chain.

Under $`P_b`$, conditional on all other bits, a tied center has log odds for one at least $`g\gamma_b\theta^2-6e_2-4\,2^{-N}`$. First suppose $`4\,2^{-N}\le g\theta^2/8`$. The log odds are then at least $`g\theta^2/4`$, giving one-probability at least $`1/2+\beta`$ with $`\beta=g\theta^2/32`$. This lower probability survives conditioning only on the noncenters and any initial list of earlier centers by the tower property. The unconditional probability that a chosen center is tied is at least $1/3$. In fact, after fixing its left neighbor one needs one prescribed value of its right neighbor. The absolute single-cycle log odds at arbitrary exterior are at most $`6\delta/(1-4\zeta)+4\,2^{-N}<\log2`$ for these strengths and all sufficiently large $n$. [All-exterior odds bound](sampling-short-neutral-opposition-cycles.md#a-conditional-error-floor)

Use the chain rule for relative entropy by revealing the noncenters first, then the centers in order. At each tied center the Bernoulli relative entropy is at least $`2\beta^2`$, by the elementary binary Pinsker bound. Every other term is nonnegative, so
```math
          \log C(P_b,Q_b)\ \ge\ D(P_b\Vert Q_b)
                    \ \ge\ (2\beta^2/3)\lfloor n/3\rfloor .
```
The first inequality is Jensen's inequality for the density ratio under $`P_b`$. Thus a fixed positive second-order shift forces exponential full cost even if the chain's common coupling is refitted exactly. If $`4\,2^{-N}>g\theta^2/8`$, then $`\theta^4\le (32/g)^2\,4^{-N}`$, so the trivial lower bound $`\log C\ge0`$ gives the stated lower estimate with the additive finite-size error.

## A matching upper bound

Put $`F_b(x)=\log P_b(x)-\log Q_b(x)`$. Its oscillation when changing one orientation is at most
```math
 d_*=\theta^2(2|j_b|+g\gamma_b)+6e_2+4\,2^{-N}
                          \le L_a\theta^2+4\,2^{-N}.
```
The coefficient $`j_b`$ depends only on $a$ and the native work law. Under $`Q_b`$ the first orientation is fair. Each signed agreement along the path is an independent Bernoulli with odds $`\exp(\theta d\gamma_b^2)`$. The total variation change of the next spin under opposite current spins is $`\tau_b=\tanh(\theta d\gamma_b^2/2)\le1/2`$, for either edge sign.

Reveal the path from left to right. Couple future spins after two different current values using common randomness so that disagreements survive each step with probability $`\tau_b`$ and remain absent after coalescence. The expected number of spin differences including the present one is at most $`1/(1-\tau_b)`$. Thus each martingale increment of $`F_b`$ has conditional range at most $`d_* /(1-\tau_b)`$. Hoeffding's bounded-range lemma applied conditionally gives
```math
 \log C(P_b,Q_b)=\log\mathbb E_{Q_b}e^{2F_b}-2\log\mathbb E_{Q_b}e^{F_b}
        \le\frac{n d_*^2}{2(1-\tau_b)^2}
        =O_a\big(n\theta^4+n4^{-N}\big).
```
The lower and upper estimates hold for both majority phases. With their true probabilities $`p_b`$ and the exact true microscopic filling in each fiber, the full second moment equals $`\sum_b p_b C(P_b,Q_b)`$, since the phase is determined by the physical selectors. Other microscopic fillings can only increase the cost at a fixed joint phase and orientation law. This proves the claimed asymptotic orders and the thresholds.

## Pricing the quadratic correction

Use the same signed chain with edge log bonus $`v_b=\theta d\gamma_b^2+\theta^2j_b`$ and a one-site log bonus $`g\gamma_b\theta^2`$ for every one. A two-state transfer normalizes its orientation law and draws the bits successively. For any positive ratio $u$ of the two weighted suffix masses at the next site, the absolute difference between its two transition probabilities after opposite current spins is
```math
      \left|\frac{u e^{v_b}}{1+u e^{v_b}}-\frac{u}{u+e^{v_b}}\right|
         \le \tanh(|v_b|/2).
```
The maximum occurs at $u=1$, and reversing the signed preference exchanges the two probabilities. At sufficiently strong fixed choices this upper bound is at most $1/2$. The same martingale argument therefore applies with per-site oscillation $`6e_2+4\,2^{-N}`$, since both displayed orders are now in the proposal. Its full second moment satisfies
```math
                 \log C_2=O_a(nJ^4\theta^6+n4^{-N}).
```
Indeed $`\zeta=O_a(J\theta)`$ and $`\xi=O_a(\theta^3)`$ at $`J=k_s`$, from $`\lambda\le2^{-96}`$. Taking $`J=5\lceil(\log_2 n)/250\rceil`$ gives $`\log C_2=O_a(n^{-1/5}\log^4 n)`$, while $`n\theta^4=\Theta(n^{1/5})`$. This provides an explicit correction that removes the growing first-order cost on the same instances. At fixed strength the upper bound for the quadratic proposal still grows with $n$.

## Checks

The indexed original instance uses 1,348,822,000,001 private rows. The checker tests all 508,032 distinct control pairs on both rails of its first link and queries every marked native control. It also checks 28,560 small indexed positions for genuine permutations, 2,112 coefficients of literal 24-copy loss histograms across both phases and all parent values, and 128 explicit two-site work sums for the signed quadratic coefficient. The exact rational chain controls contain 248 partition sums and 25,488 tied-neighbor conditional odds. At increased illustrative coupling and field, their log moments per spin reach 0.01189 at length 256. The proof uses the much smaller original-strength field. [Reproducible chain checks](../experiments/check_leading_cut_chain.py) · [All-parent, all-selector miniature and local gas error checks](../experiments/check_second_order_spacer_fields.py)

    python3 -Bu experiments/check_leading_cut_chain.py
