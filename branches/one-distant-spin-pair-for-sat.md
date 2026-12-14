# One distant spin pair with opposite correlations on SAT and UNSAT

Fix any rational physical violation weight $`0\le b<1`$. There is a deterministic polynomial-time construction from SAT of a single graph with two named vertices. All edges have the same antiferromagnetic coupling, all degrees are bounded by a constant depending only on the fixed reduction parameters, and the vertices are at distance at least a constant times the logarithm of the graph size whenever connected. The correlation of the two spins is at most $-3/4$ on YES and at least $3/4$ on NO.

Equivalently print a single positive NAE triple per edge with one private leaf. Every assignment to all graph vertices has a satisfying extension, and the construction provides one immediately. Weight each full word by $b$ per failed triple. At $b=0$ use the **uniform law on perfect words**. The same two vertices give the same correlation gap. Their individual marginals are fair on every input. A single draw from the correct pair law decides SAT with error at most $1/8$. Producing this pair law uniformly to total variation $1/8$ in quantum polynomial time would put SAT in BQP. Under the external premise $P=BQP$ this would give $P=NP$. The construction is a reduction, and the needed pair sampler remains open.

## Two-terminal composition and a centered list

A zero-field two-terminal spin network with correlation $x$ has its terminal partition table proportional to $1+xst$. Two such networks in series multiply correlations, by summing the common spin. Two in parallel with distinct interiors have correlation $(x+y)/(1+xy)$ by multiplying their two tables. All graphs here have strictly positive effective edge weights, including at $b=0$. Distinct terminals and fresh copies are used even for disconnected networks of correlation zero.

As in the [positive-triple prefix construction](distant-correlations-on-extendible-monotone-triples.md), write $c=(1+b)/2$ and $`\theta=(1-c)/(1+c)`$. A physical graph edge has weight $c$ on equality and one otherwise, hence correlation $`-\theta`$. The path and perturbation proofs apply at $b=0$ as well since $`c=1/2>0`$. Start with the explicit list of $N=3m$ unsigned pair networks and public signs $`e_i`$ of the prefix reduction. Their signed mean $`C=N^{-1}\sum_i e_i x_i`$ is at most $u=(g-1)/3$ on YES and at least $v=(7g/2-1)/3$ on NO. Take the gap constant $`g\le1/16`$. For this single-pair construction the triple source may alternatively be made dense simply by a fixed number of copies of each clause. The terminal separation proved below comes from the combining graph itself.

Write $`\theta=p/q`$ in lowest terms. For a positive list term make $p$ copies of the network and $q-p$ zero networks. For a negative term make $q$ copies with one physical edge in series. Their total correlation is $`p e_i x_i`$ for either sign. Put $`H=(u+v)/2<0`$ and add the nearest integer to $`-pNH/\theta^2`$ copies of a two-edge path, each of correlation $`\theta^2`$. The rounding error in the total is at most $`\theta^2/2`$. Repeat the initial list a constant number of times if needed so this error is at most $pN(v-u)/4$. Pad with zero networks to a power of two $L$. Since $L=O(N)$, the resulting unweighted mean $M$ satisfies $`M\le-d_0`$ on YES and $`M\ge d_0`$ on NO for an explicit constant $`d_0>0`$. For example use $pN(v-u)/(4L)$ as a computable lower bound and its uniform constant lower estimate from $`L\le2(qN+pN|H|/\theta^2+1)`$.

## Accumulating weak signals with bounded degree

Reduce every leaf correlation by the same fixed factor $`\delta=\theta^{2j}`$ using an even path in series. Place the networks at the leaves of a complete binary tree. At an internal node introduce two fresh terminals. Connect each to the corresponding terminal of each child by a physical edge. With $`t=\theta^2<1/2`$, the parent correlation is
```math
              F_t(x,y)=\frac{t(x+y)}{1+t^2xy}.
```
The two edges in series with each child preserve its sign. Write $`\lambda=2t<1`$. After $`h=\log_2 L`$ levels the linearized value is $`\lambda^h\delta M`$. The total error obeys
```math
 \left|C_{\rm weak}/\lambda^h-\delta M\right|
   \le \frac{t^2\delta^3}{(1-t^2\delta^2)(1-\lambda^2)} .
```
Indeed $`F_t`$ is increasing in both arguments on $`[-1,1]^2`$. If both magnitudes are at most $B$, its magnitude is at most $`2tB/(1+t^2B^2)\le\lambda B`$. At level $k$ the inputs are therefore bounded by $`B_k=\lambda^k\delta`$. Replacing one gate by its linear formula incurs at most $`\lambda t^2 B_k^3/(1-t^2\delta^2)`$. Propagate the exact difference from the ideal linear recursion using the linear map of norm $`\lambda`$ plus this residual. Dividing by $`\lambda^h`$ and summing $`\lambda^{2k}`$ gives the estimate. Choose the constant $j$ so the right side is below $`\delta d_0/2`$. The root now has the required sign with magnitude at least $`\lambda^h\delta d_0/2`$, inverse polynomial in $L$. The bound permits adversarial signs and correlations at every leaf.

## Turning the sign into a fixed gap

For each new level take **two disjoint copies** of the current network. Link their terminals to fresh parent terminals as above, using as each connector a fixed number $s$ of parallel, internally disjoint two-edge paths. Its positive correlation is $`r=\tanh(s\mathop{\mathrm{arctanh}}\nolimits(\theta^2))`$. Choose constant $s$ with $`T=r^2\ge9/10`$. The two copies have the same correlation $x$, so the new value is
```math
                        F_T(x,x)=\frac{2Tx}{1+T^2 x^2}.
```
It preserves sign and is increasing. While $`0<|x|\le3/4`$, the magnitude grows by at least $`(1.8)/(1+9/16)>1.1`$. Once past $3/4$ it remains past that value at every later level. A predetermined $`O(\log L)`$ levels therefore suffice using the preceding inverse-polynomial bound. Copying doubles the size at each level, giving polynomial total size. Each terminal gets a constant number of incident connector edges at its construction and at its one use as a child. Connector interiors are private, so the maximum degree is constant. Every terminal-to-terminal path at the root crosses at least one branch at every weak level, adding two physical edges per level. The resulting distance is $`\Omega(\log L)=\Omega(\log |G|)`$, since each initial prefix network has polynomial size in $L$ and the amplification increases size only polynomially. Private NAE leaves preserve this primal-graph distance.

Thus the outstanding inference can be restricted to two bits on an always satisfiable, explicitly extendible instance. Efficient construction of a perfect word on this derived instance is elementary. The informative operation is sampling the *specified law* on the two bits. Conversely, for this SAT procedure the rest of the thermal sample is unnecessary. [Exact composition and fixed-gap checks](../experiments/one_distant_spin_pair_for_sat.py)
