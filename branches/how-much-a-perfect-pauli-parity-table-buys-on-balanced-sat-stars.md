# The optimal Boolean score can approach the fair-bit value on Pauli-perfect balanced SAT stars

Let every pivot have fifteen positive and fifteen negative proper ternary rows on sixty distinct exterior names. Even with an exact Pauli representation of every signed full parity, the supremum of the best Boolean loss fraction is
```math
 \mu=\frac{1}{30}\mathbb E\min\{\mathop{\mathrm{Bin}}\nolimits(15,1/4),\mathop{\mathrm{Bin}}\nolimits'(15,1/4)\}
 =\frac{27065987806868645}{288230376151711744}.
```
The binomials are independent. This is about $0.093904009$, above the original $3/32$ cutoff. A twelve-qubit example already has minimum loss above $0.093752$. Its full parity equations require all twelve qubits. The construction with $q$ qubits has minimum Pauli width exactly $q$ for every $`q\ge2`$. Its exterior-pair graph is connected and bipartite. [Sharp five-qubit guarantee on all proper triples](five-pauli-qubits-suffice-for-the-original-ternary-sat-cutoff.md) · [Original balanced cutoff and exact fair law](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md)

There are also growing full-parity-feasible examples at the original exterior degree $`D=3{,}571{,}320`$, with both signs equally frequent, logarithmic ordinary girth and optimal native loss above $3s/32$. Here $s$ is the old clause count and either numbered microscopic layout has the same optimal loss. Thirty-five qubits suffice for the construction. These are balanced-star comparison inputs. The support-preserving SAT reduction itself has a full-target obstruction on its checked nonfallback outputs. [Full-target obstruction on the SAT reduction](full-clause-parities-in-the-nilpotent-quotients-of-the-signed-sat-lift.md)

## Proper balanced stars with prescribed Pauli products

Put $d=2^q$. Use the canonical Hermitian Paulis $`P_a`$ indexed by $`a\in\mathbb F_2^{2q}`$, including $`P_0=I`$. For $`[a,b]=0`$ write $`P_aP_b=(-1)^{k(a,b)}P_{a+b}`$. Use two disjoint shores of exterior names $`L_{a,i},R_{a,j}`$ with indices from $`[K]`$, $`K\ge30`$. Each fresh pivot represents one uniform axis $Q$. Independently on each of its thirty rows choose $a$ uniformly in $`Q^\perp`$, set $b=a+Q$, and take $`L_{a,i},R_{b,j}`$. Choose the thirty left indices without replacement and do the same independently on the right. The signed formula enumerates all these tuples with their exact distribution, including one fresh pivot per repetition. The powers of two from the different sizes of $`Q^\perp`$ are absorbed by integer multiplicities.

In a row with pivot negation $`\sigma`$, choose the left negation $`\ell`$ uniformly and the right negation $`r=1+\sigma+\ell+k(a,b)\pmod2`$. Choose the signs independently across rows. The required full raw parity is exactly $k(a,b)$, and $`P_Q,P_a,P_b`$ commute and have this signed product. The external graph is connected because both shores contain the zero axis and it is orthogonal to every other axis. Every desired pair of left and right indices can occur.

Conversely take any exact realization. At a fixed $Q$, the operator $`(-1)^{k(a,b)}L_{a,i}R_{b,j}`$ equals the pivot operator in every tuple containing that edge. Two allowed edges with distinct indices on their respective shores coexist in a tuple. For edges sharing indices, a third edge with fresh indices compares to both. Thus all these products equal a common $`Y_Q`$. Taking $b=0$ or $a=0$ shows that every copy of an axis on each shore has the same operator. Write these as $`L_a,R_a`$. We have $`L_aR_0=L_0R_a=Y_a`$. The cross pairs with zero commute. Hermiticity of $`R_a=L_0L_aR_0`$ now gives $`[L_0,L_a]=0`$ in the group commutator convention. Similarly $`R_0`$ commutes with every $`R_a`$. The Hermitian involutions $`A_a=L_0L_a=R_0R_a`$ obey $`A_0=I`$ and
```math
 A_aA_b=(-1)^{k(a,b)}A_{a+b}\qquad ([a,b]=0).
```
Indeed the local cross-shore commutations and the fixed products transfer to the $`A`$'s after removing $`L_0R_0`$.

The symplectic coordinate pairs $`X_i,Z_i`$ on different coordinates commute in this system. For $`i\ne j`$ the two canonical products $`(X_iX_j)(Z_iZ_j)`$ and $`(X_iZ_j)(Z_iX_j)`$ refer to the same direction with opposite signs. Each parenthesized pair commutes, as do its two resulting factors. Substituting the required products and cancelling the $i$ factors forces $`X_jZ_j=-Z_jX_j`$ in the realized operators. This holds for every $j$. The physical Pauli labels therefore contain a symplectic subspace of binary dimension $2q$, proving the minimum width. More generally the commuting $`Z_j`$ have $2^q$ equal-dimensional joint eigenspaces since products of $`X_j`$ permute them transitively. Every nonzero finite-dimensional realization has dimension divisible by $2^q$.

## Boolean loss on the actual signed pairs

For any scalar word let $`l_a,r_a\in[-1,1]`$ be the averages of its bit signs on the two copies-of-an-axis populations. Temporarily sample the indices with replacement. Conditional on $Q$, each signed exterior pair has fair individual bits and correlation $`(-1)^{1+\sigma}t_Q`$, where
```math
 m_Q=|Q^\perp|,\qquad t_Q=m_Q^{-1}\sum_{a\in Q^\perp}(-1)^{k(a,a+Q)}l_ar_{a+Q}.
```
The thirty pair draws are independent at fixed $Q$. In opposite banks the probabilities of a doubly false pair are $`(1-t_Q)/4`$ and $`(1+t_Q)/4`$. Each pivot can be chosen after the word is seen, so its exact normalized loss in expectation is
```math
 g(t_Q)=\frac1{30}\mathbb E\min\{\mathop{\mathrm{Bin}}\nolimits(15,(1+t_Q)/4),\mathop{\mathrm{Bin}}\nolimits'(15,(1-t_Q)/4)\}.
```
Conditioning on distinct indices costs at most $`\epsilon_K=2\binom{30}{2}/K`$ in total variation by coupling. A single normalized score lies in $`[0,1/2]`$.

The pair biases obey $`\mathbb E_Q t_Q^2\le4/d`$ for every pair of real sign tables, including all the displayed fractional tables. To see it, put $`S=\sum l_aP_a`$, $`T=\sum r_aP_a`$ and $H=(ST+TS)/2$. The coefficient of $`P_Q`$ in $H$ is exactly $`\nu_Q=m_Qt_Q`$, since the two orders cancel all anticommuting products. Pauli orthogonality gives $`\sum_Q\nu_Q^2=\mathop{\mathrm{Tr}}\nolimits(H^2)/d`$. The Hilbert–Schmidt triangle and product inequalities give $`\mathop{\mathrm{Tr}}\nolimits(H^2)\le\mathop{\mathrm{Tr}}\nolimits(S^2)\mathop{\mathrm{Tr}}\nolimits(T^2)\le d^6`$. Use the $d^2$ equally likely $`Q`$'s and $`m_Q\ge d^2/2`$.

The sharp uniform secant coefficient in $`g(t)\ge\mu-Ct^2`$ is $`C=-g''(0)/2=0.1554799555\ldots`$. There is a short rational certificate. The binomial sum defining $g$ is even of degree at most thirty. Interpolate $`G(y)=g(\sqrt y)`$ at $y=(j/15)^2$, $`0\le j\le15`$. For a power polynomial $`\sum_{j=0}^{14}b_jy^j`$, its Bernstein coefficients are $`\sum_{j\le i}\binom ij b_j/\binom{14}j`$. Apply this to $`(\mu-G(y))/y`$. All fifteen coefficients are positive and their maximum is the constant term, below $15548/100000$. A Bernstein polynomial takes values in the convex hull of its coefficients on $`[0,1]`$. The constant term is attained at $y=0$. All evaluations in the certificate are exact. [Score and Bernstein coefficients](../experiments/pauli_pair_scores_on_balanced_stars.py) · [Reproducer](../experiments/check_wide_pauli_pair_scores_on_balanced_stars.py)

Every word therefore loses at least $`(\mu-4C/d-\epsilon_K/2)s`$, which exceeds $`(3/32+2\cdot10^{-6})s`$ at $q=12$, $`K=2^{40}`$. On **every** balanced-star input with sixty distinct exteriors per star, independent fair exterior bits followed by the cheaper pivot give expectation $`\mu s`$. Conditional expectations give a deterministic polynomial-time word at or below that loss. Given any prefix of the bits, the pairs at each star still depend on disjoint remaining bits, so two fifteen-step Bernoulli convolutions compute its exact conditional mean. Summing these means is valid when stars overlap. Letting $K$ and $q$ increase proves the supremum claim.

## The original fixed degree and true sign quotas

For the fixed-degree statement, keep the joint tilt $z,u$ of the original regular reduction, with $z=0.994972537353826466283963$ and $u=1.001150902242120987965758$. At one star let $F$ be the smaller critical count and $B$ the number of false exterior bits. Define $`H(t)=\mathbb E[z^F u^{B-30}\mid t]`$. If a pair is doubly false with probability $p$, the probabilities of one false and zero false are $1-2p$ and $p$. A bank with $i$ critical rows thus has weight
```math
 T_i(p)=\binom{15}{i}(pu^2)^i[p+(1-2p)u]^{15-i}.
```
Consequently $`H(t)=u^{-30}\sum_{i,j}z^{\min(i,j)}T_i((1+t)/4)T_j((1-t)/4)`$. This also is even of degree at most thirty. The same fifteen Bernstein coefficients for $`(H(\sqrt y)-H(0))/y`$ are positive with maximum at zero equal to $`C_H=0.02323490017\ldots<23235/10^6`$. Without-replacement sampling changes this tilted mean by at most $`u^{30}\epsilon_K`$. [Rational tilt checks and parent constants](../experiments/check_wide_pauli_pair_scores_on_balanced_stars.py)

Repeat each base star $L$ times, taking $L$ a multiple of $D$. Every exterior type has equal counts at both signs because the row orientation coin is fair. At each type introduce the original number of clones of degree $D$, each with $D/2$ sockets per sign, and match corresponding pools uniformly. For a fixed clone word the independent-slot comparison has the same type marginal on both signs. Averaging the single-star tilted mean over the complete base gives the preceding bound with $`l_a,r_a`$ the averaged clone marginals. The arithmetic–geometric mean inequality bounds the product over the stars. Conditioning each signed pool at its integer mode prices at most $`(1+60P)^{G_0}`$ where $P$ is the lifted pivot count and $`G_0`$ is the number of nonempty signed pools before replication. Exactly $30P$ slots are false in every matching. The uniform union over all $`2^{60P/D}`$ clone words, at pre-repair loss fraction $`b=3/32+10^{-12}`$, therefore has per-star exponential rate at least
```math
 30b\log z-\log[H(0)+4C_H/d+u^{30}\epsilon_K]-60\log(2)/D.
```
At $q=35$, $`K=2^{60}`$ the certified rate exceeds $`2.2\cdot10^{-12}`$. The checker uses rational outward bounds for the logarithms. Taking $L$ large enough absorbs the mode prices. The established same-signed-type switches remove short cycles and join components with a final loss change of at most $`2^{-48}s/15`$. They preserve each original coherent Pauli operator on its clones. This gives the fixed-degree and girth conclusion on successful lifts. The rate bound at $q=34$ is negative for these selected parameters. The twelve- and thirty-five-qubit numbers are sufficient dimensions. [Signed matching, entropy and switch costs](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md) · [Girth and joins](a-regular-exterior-shore-in-the-randomized-balanced-gap-reduction.md)

The tests compared 2,496 literal Hermitian matrix coefficients with the signed pair sums, including nonintegral clone averages. They enumerated 32,000 signed pair observations across 1,664 one-row-per-bank controls and evaluated both full bank polynomials at 154 additional rational inputs. The large negative inputs are specified by complete finite enumerations and proved tails. The tests compute their score bounds without instantiating those enumerations.
