# Query caps on the native private faces

At the registered penalty $`t=2^{-256}`$, the optimal reverse second moment for a complete two-row draw at one coherent signed-row query is in $(1.53404999825689160536,1.53404999825689160537)$ for the bare printer and $(1.61979633765869272695,1.61979633765869272696)$ for the decorated printer. The certificates use an exact finite formula for targets uniform on each private raw face and a positive reserve for every other thermal atom. At strictly zero penalty the same formula gives the whole critical window, including bounded cost at the rounded mean query count. [Finite optimal query program](finite-query-optima-for-complete-private-field-outputs.md) · [Printed microscopic law](whole-row-queries-for-the-complete-five-row-output.md)

## Exact finite face cost

Take a fixed private word $z$ and a target that is uniform on $`S=S_1\times\cdots\times S_n`$ in its raw fiber. Write $`a_i=|S_i|/q`$, where $q=8$. Let
```math
 A_z(T)=\Pr\left[\sum_{i=1}^n V_i\le T\right],\qquad
 V_i\text{ independent with }\Pr[V_i=1]=1-a_i.
```
The optimal conditional cost is exactly $`1/A_z(T)`$. To prove this, compress the cap projection $K$ to $S$. On each local face the constant-frequency projector compresses to $`a_i|s_i\rangle\langle s_i|`$, with $`s_i`$ the normalized uniform face vector. The occupied-frequency projector compresses to its complement in that face. The two operators commute. Expand $K$ as the sum over sets of at most $T$ occupied coordinates. On the tensor of all the $`s_i`$ the eigenvalue is $`A_z(T)`$. A perpendicular direction at a slot replaces $`V_i`$ by a certain one and can only decrease the return probability. Thus $`A_z(T)`$ is the maximum probability of hitting $S$ using any cap-supported square, including mixtures. A normalized projection $`K|s_1\otimes\cdots\otimes s_n\rangle/\sqrt{A_z(T)}`$ attains it, with its output on $S$ uniform. Cauchy–Schwarz on $S$ gives the reverse-moment equality.

For arbitrary private masses $`P_Z`$, the complete optimum on these faces is
```math
             C_T(P)=\left(\sum_z P_Z(z)A_z(T)^{-1/2}\right)^2. \qquad (1)
```
Choose the private-word proposal proportional to its summand. This formula includes any one uniform $k$-element face repeated on all rows, giving $`1/\Pr[\mathop{\mathrm{Bin}}\nolimits(n,1-k/q)\le T]`$. As checks on the proposed strict-fraction variational test, the endpoint is zero for uniform raw and $1-1/q$ for a point target. For a single $k$-face at general $`s>0`$, normalize the transfer norm and average a diagonal test over permutations of the face. The norm is convex in that diagonal because it is $`\|D B_s^{1/2}\|^2`$, and only face entries contribute to the objective. Setting entries off the face to zero cannot increase the norm. The optimal log ratio divided by $s$ becomes $`-\log(e^{-s}+(1-e^{-s})k/q)/s`$. Its supremum is $1-k/q$ by convexity of the log generating function and its derivative at zero.

More generally (1) computes a subprobability supported uniformly within the faces if $`P_Z(z)`$ is replaced by the mass $`m_z`$ on each face and the cost is defined homogeneously. Put $`L=\sum_z m_z/\sqrt{A_z(T)}`$ and $`m=\sum_z m_z`$. Let $`A_{\rm atom}=\Pr[\mathop{\mathrm{Bin}}\nolimits(n,1-1/q)\le T]`$. For any remaining mass, on arbitrary raw and private atoms,
```math
                  L\ \le\ \sqrt{C_T(P)}\ \le\ L+(1-m)/\sqrt{A_{\rm atom}}. \qquad (2)
```
The lower bound uses positivity of the finite dual. For the upper bound its objective is linear in target weights, so its optimum is subadditive. Alternatively mix a projected proposal for the uniform faces with projected proposals for individual residual atoms, choosing the mixture probabilities proportional to their masses times the square roots of their costs. Even the worst unit point mass costs exactly $`1/A_{\rm atom}`$. A known target law specifies the preparation in this query model.

For a native private field vector $d$, take all raw triples whose bits with $`d_j>0`$ are true. The odds table shows the weight is constant on this face. Compute the one-row *joint* masses $`B_k`$ on the faces of size $k$ by summing their literal thermal weights and dividing by the full partition. For each count type of sizes the corresponding mass in (2) is the multinomial coefficient times the product of the $`B_k`$ to those counts. The probability $`A_z`$ is the coefficient sum through degree $T$ of $`\prod_i[k_i+(8-k_i)x]/8^n`$. All these operations are rational. Directed integer square roots give the brackets in the opening paragraph on both actual printers. Before decimal rounding both enclosures have width less than $`2\cdot10^{-75}`$. At $n=2,T=1$, $`A_z=1-(1-k_1/8)(1-k_2/8)`$.

## The critical window at zero penalty

With $t=0$ only faces of size $4,2,1$ occur. Their relative ground-atom counts are $(432,144,28)$ and $(864,288,152)$ for the two printers respectively. Thus for independent private labels the occupancy parameters $`p_i=1-a_i`$ are iid on $`\{1/2,3/4,7/8\}`$. Their means are $`\mu=697/1208`$ and $781/1304$. For any sequence of integer caps,
```math
 \begin{aligned}
       C_T=O(1)&\quad\Longleftrightarrow\quad(n\mu-T)_+=O(\sqrt n),\\[0pt]
       C_T=n^{O(1)}&\quad\Longleftrightarrow\quad(n\mu-T)_+=O(\sqrt{n\log n}).
 \end{aligned} \qquad (3)
```
In particular $`T=\lfloor n\mu\rfloor`$ gives bounded cost. This statement concerns the ground-state laws.

For necessity, average the conditional CDF in (1) over the iid labels. Unconditionally the occupancy count is binomial with parameters $`n,\mu`$. Jensen's inequality gives $`C_T\ge1/\Pr[\mathop{\mathrm{Bin}}\nolimits(n,\mu)\le T]`$, at least $`\exp[2(n\mu-T)_+^2/n]`$ by the binomial tail bound.

For sufficiency it suffices to take $`T\ge0.49n`$ for large $n$. Conditional on the labels let $`H=\sum p_i`$, $`B=(H-T)_+`$ and $`m=\min(H,T)-2\sqrt n`$. Tilt the Bernoulli odds by a factor $`e^{-s}`$ until their mean is $m$. Here $`0\le s\le\log 8`$ for all sufficiently large $n$: at the upper tilt even the largest initial probability is reduced to $7/15$, and $`m>7n/15`$. Throughout the tilt every variance is at least $1/12$, since the probabilities lie between $1/9$ and $7/8$. Consequently $`s\le12(H-m)/n`$. The relative entropy of the tilted law against the original is at most $6(H-m)^2/n$: the log moment generating function at $-s$ is bounded below by $-sH+ns^2/24$, and maximizing $s(H-m)-ns^2/24$ gives the bound.

The tilted sum lies within $`\sqrt n`$ of $m$ with probability at least $3/4$ by its variance bound $n/4$. Throughout that interval it is below the cap, and the likelihood ratio of the original to the tilted law is at least the exponential of minus the relative entropy minus $`s\sqrt n`$. With $`x=B/\sqrt n`$ this gives
```math
 A_z^{-1/2}\le\sqrt{4/3}\exp[3(x+2)^2+6(x+2)]\le c_0\exp(4x^2)
```
for an absolute constant $`c_0`$. Put $`X=(H-n\mu)_+/\sqrt n`$ and $`v=(n\mu-T)_+/\sqrt n`$. Then $`x\le X+v`$. Bounded differences on the iid labels gives $`\Pr[X>u]\le\exp[-128u^2/9]`$ because the range of $`p_i`$ is $3/8$. In particular $`\mathbb E e^{8X^2}`$ is bounded uniformly in $n$. Integrating the displayed estimate in (1) gives $`C_T\le C_0e^{16v^2}`$, proving (3). This estimate pays for all rare private label strings in the inverse moment.

At 64 clauses and $`T=\lfloor64\mu\rfloor`$, the ground-state optimal costs are $2.29313379$ bare at $T=36$ and $2.03595721$ decorated at $T=38$. The registered positive temperature is used for the two-clause enclosures. At growing $n$, the positive-temperature reserve in (2) can grow exponentially. A translated-face construction gives a different upper bound there. The checker compares literal projected face atoms, sums both native field tables at the actual penalty and prices all size types at five ground-state caps. [Directed finite-cost calculation](../experiments/finite_cost_of_private_raw_faces.py)

## A pointwise guarantee at positive temperature

Let $`p_z`$ be the actual one-row private field marginal at the registered positive penalty, $`a_z=2^{-\#\{j:z_j>0\}}`$ and $`\mu_F=\sum_z p_z(1-a_z)`$. For every finite cap there is a complete-output proposal with
```math
           \pi_w(x)\le D_T Q_w(x)\quad\text{on every atom and switch},
           \qquad D_T=\mathbb E_{z^n} A_z(T)^{-1}.
```
The expectation is over the true product distribution of fields. This factor is bounded if $`(n\mu_F-T)_+=O(\sqrt n)`$ and polynomial if it is $`O(\sqrt{n\log n})`$. It also bounds the reverse second moment. Here $`\mu_F`$ is the mean occupancy of the supporting faces. Equality with the sharp positive-temperature reverse-moment threshold is unproved.

To construct the proposal, select the private word with probabilities $`P_Z(z)/(A_z D_T)`$. For each positive-field bit independently choose its preferred or reversed orientation using the exact conditional false-to-true odds $`t^{d_j}`$. The raw target given the fields is exactly the resulting mixture of uniform translates of their face. This decomposition was also used by the strict-fraction researcher to bound diagonal tests. Generate the normalized projected uniform vector for the selected product face at the requested cap and discard the auxiliary orientation. On its own face its measurement law is exactly $`A_z`$ times the uniform law. Summing this positive contribution over orientations gives at least $`A_z P(y\mid z)`$ conditional on each selected field word. Restore all other names by the exact conditional kernel. For targets genuinely uniform on one face per field word, $`D_T`$ is also optimal for pointwise domination, since conditional face-hit probability is at most $`A_z`$ under every cap-supported law. Summing the necessary proposal masses $`P_Z(z)/(A_z D_T)`$ proves the lower bound.

The construction is uniform and has polynomial gate work in the stated query model. Group field words by their four possible face-size counts. There are polynomially many types, and their exact rational weights divided by $`A_z`$ have polynomial bit length. Sample a type, its uniform assignment of size labels to sites, and the field at each site conditional on its size. The Fourier coefficients of each uniform face are known. Prepare their product with the occupied-row count truncated to $T$ by the suffix recurrence used for complete private-field outputs. Orientations contribute known phases. The only signed access is the cap-limited batch. Fixed-gate approximations preserve the bound up to a factor two with polynomial precision. Indeed $`A_z\ge 8^{-n}`$ and hence $`D_T\le 8^n`$. A total output error smaller than half $`(\min_{y,z}p_{zy}/8)^n`$ preserves half the pointwise lower bound on every raw/field atom, followed by exact conditional restoration. [Complete query-state preparation](whole-row-queries-for-the-complete-five-row-output.md)

For the moment estimate, if all occupancies are in $`\{1/2,3/4,7/8\}`$, the preceding tilted-sum bound gives $`A_z^{-1}\le C\exp(7x^2)`$ by absorbing the linear term into $x^2$ and a constant. Since $`(X+v)^2\le(3/2)X^2+3v^2`$ and $`21/2<128/9`$, integration now gives $`\mathbb E A_z^{-1}\le C'\exp(21v^2)`$ whenever the cap is at least $0.49n$.

At positive temperature the fourth face size has occupancy zero. Its private probability $`\epsilon`$ is at most $`2^{16}t<1/1000`$. A zero field requires no path change in the three packets, paying the closing row, and the one-row partition has at least one unpenalized atom. There are at most $`2^{16}`$ named raw/private words at a fixed anchor. Condition on the number $m$ of positive occupancies, binomial with mean $`(1-\epsilon)n`$. Given $m$, their mean per site is $`\mu_+=\mu_F/(1-\epsilon)`$ and they have the three positive values above. For the stated deficits, $`T\ge0.49n`$ eventually. If $`T\ge m`$ the cost is one. Otherwise $`m>0.49n`$ and the conditional estimate gives
```math
 \mathbb E[A_z^{-1}\mid m]\le C'\exp[21(m\mu_+-T)_+^2/m]
 \le C'\exp[86(v_F^2+U^2)],
```
where $`v_F=(n\mu_F-T)_+/\sqrt n`$ and $`U=(m-(1-\epsilon)n)_+/\sqrt n`$. The multiplicative lower-tail bound on the missing-site count $n-m$ gives $`\Pr[U>u]\le e^{-u^2/(2\epsilon)}`$. Its exponent exceeds 86, proving the claimed bounds after averaging. The argument gives an explicit attainable budget at positive temperature. The rounded critical sequence for the optimal positive-temperature cost remains open.
