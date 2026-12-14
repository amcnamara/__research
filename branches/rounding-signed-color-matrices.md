# Completing right-side correlations one Gram matrix at a time

The [annotated parity source](prescribed-exceptions-in-near-parity-sat.md) has $M$ blocks. Block $e$ has left color $i$, distinct right sites $j,k$ and preferred raw sign product $`s_e`$. On NO the absolute parity correlation of every word is at most $`16\alpha`$. On YES there is a word of correlation at least $`1-8\alpha`$. Fix one proposed unit-diagonal positive semidefinite matrix $H$ on right sites. A polynomial semidefinite program computes a score $F(H)$ and obtains the other right Gram needed for rounding. If
```math
             \frac{F(H)}{4\pi\log(4/F(H))}>16\alpha
```
with computational slack, Gaussian projections and conditional expectations produce a verifiable word with parity correlation above the NO threshold with inverse-polynomial probability. Here and below $`\log`$ is natural. The guarantee pays for the concentration of the signed relations *within individual left colors*. It permits arbitrarily large global Gram rank.

## A computable score

Let $`J_i`$ be symmetric with zero diagonal. For each block of color $i$ add $`s_e/(2M)`$ to its $(j,k)$ and $(k,j)$ entries. Then $`\sum_i\sum_{jk}|J_{i,jk}|\le1`$. If $`G=VV^\top`$ and $`H=WW^\top`$ have unit diagonal, put
```math
 A_i=V^\top J_i W,\qquad
 \Lambda(G,H)=\sum_i\|A_i\|_F
       =\sum_i\sqrt{\mathop{\mathrm{tr}}\nolimits(G J_i H J_i^\top)}\le1.
```
The last bound follows by the triangle inequality on the unit-vector outer products. Only right Gram entries between endpoints occurring in the same color are used. With $H$ fixed, $`F(H)=\max_G\Lambda(G,H)`$ is the optimum of an explicit semidefinite program. Maximize $`\sum_i t_i`$ over unit-diagonal $`G\succeq0`$ and the additional two-by-two constraints
```math
       \begin{pmatrix}\langle J_i HJ_i^\top,G\rangle&t_i\\ t_i&1\end{pmatrix}\succeq0.
```
Zero coefficient matrices may be deleted. For rational input of polynomial bit length, $G=I$ and $`t_i=0`$ give a strictly feasible point on the remaining blocks. The entries are bounded and nonzero traces at this point have polynomial bit length. Standard weak SDP optimization gives the score and Gram to inverse-polynomial additive slack. The program requires no left-word proposal. An analogous calculation optimizes $H$ with $G$ held fixed.

## Constructing the raw word

Take independent standard Gaussian vectors $g,h$ in the two frame spaces. Conditional on $g$, the mean of $`|g^\top A_i h|`$ is $`\sqrt{2/\pi}\|A_i^\top g\|`$. If the squared singular values divided by their sum are $`p_b`$, Jensen's inequality gives $`\sqrt{\sum p_b z_b^2}\ge\sum p_b|z_b|`$ pointwise. Rotation invariance yields
```math
              \mathbb E\sum_i |g^\top A_i h|\ge(2/\pi)\Lambda(G,H).
```
Zero matrices have no contribution. Choose a certified lower bound $`0<\lambda\le\Lambda(G,H)`$ and $`R^2=2\log(4/\lambda)`$. Clip each $`\langle g,v_j\rangle`$ and $`\langle h,w_k\rangle`$ to $`[-R,R]`$, then divide by $R$ to give bounded vectors $x,z$. Before rescaling, the expected error in any one product is at most $`(4/\pi)e^{-R^2/2}`$. Indeed the two projections are independent standard normals $X,Y$, and $`\mathbb E(|X|-R)_+\le\sqrt{2/\pi}\,e^{-R^2/2}`$. Replacing each factor in turn gives the claim. The total absolute coefficient mass bounds the error even after choosing each color sign. Therefore
```math
            \mathbb E\sum_i |x^\top J_i z|
                \ge\frac{(2/\pi)(\lambda-2e^{-R^2/2})}{R^2}
                =\frac{\lambda}{\pi R^2}.
```
Set $`a_i=\mathop{\mathrm{sign}}\nolimits(x^\top J_i z)`$ and $`J=\sum_i a_i J_i`$. Put $u=(x+z)/2$ and $v=(x-z)/2$. Symmetry gives $`u^\top Ju-v^\top Jv=x^\top Jz`$. Select the larger of $`u^\top Ju`$ and $`-v^\top Jv`$, switching all left signs in the second case. Independent signs with means equal to the selected vector reproduce that quadratic in expectation because the diagonal vanishes. Successive conditional expectations yield one integral right word at least as good. The resulting native correlation has expectation at least $`\lambda/(4\pi\log(4/\lambda))`$. If this exceeds $`16\alpha`$ by $`\delta>0`$, boundedness above by one gives probability at least $`\delta`$ of crossing $`16\alpha`$. The native correlation and raw loss are checked exactly. At inverse-polynomial slack one may truncate the underlying independent normals beyond a polynomial bound and discretize their coordinates at inverse-polynomial mesh. The clipped products and their sums of absolute values are bounded and Lipschitz with polynomial constants in the input dimension, so this changes their expected score by less than the reserved slack. The final conditional-expectation calculation can use rational bounded means.

The Gaussian calculation uses elementary moments. Clipping and polarization are established SDP rounding tools. The new operation here is optimizing a second Gram for a *specified* first one and using the sum of the signed Frobenius norms to select actual left switches and a common right word. [Charikar and Wirth, quadratic-program rounding](https://doi.org/10.1109/FOCS.2004.39) · [Previous one-side word test](predicting-one-side-of-hard-parities.md)

## Investment and stopping tests

For a satisfying right word $y$, the rank-one matrix $`H=yy^\top`$ achieves $`F(H)\ge1-8\alpha`$ by also taking $`G=yy^\top`$ and optimizing the color signs. More generally the Gram can be evaluated from a proposed input-dependent vector construction, including [right-site propagation](rounding-right-grams-for-not-two.md). A uniform method supplying an explicit Gram above the threshold on every YES gives a randomized polynomial-time SAT test if the construction is classical. A uniform quantum method returning such a Gram with inverse-polynomial probability on every YES places SAT in BQP and hence gives $P=NP$ under the external premise $P=BQP$. With verified native scoring, neither method requires a correctness promise for its proposed matrices on NO beyond checking Gram feasibility. Finding the successful first Gram remains open.

There is a directly measurable sufficient condition on a [feasible right transport Gram](rounding-right-grams-for-not-two.md). Draw a block uniformly and orient its edge uniformly. Write $`p_i=\Pr[i(e)=i]`$, $`\Sigma_i=\mathbb E[v_jv_j^\top\mid i]`$, and let $`S_i`$ be the orthogonal reflection for color $i$. Define $`\xi=\mathbb E\|S_i v_j-s_e v_k\|^2`$. Then
```math
       F(G)\ \ge\ \Lambda(G,G)\ \ge\ \sum_i p_i\|\Sigma_i\|_F-\sqrt{\xi}.
```
Indeed $`A_i=p_i\mathbb E[v_j(s_e v_k)^\top\mid i]`$. Replacing $`s_e v_k`$ by $`S_i v_j`$ gives $`p_i\Sigma_i S_i^\top`$, of norm $`p_i\|\Sigma_i\|_F`$. The Frobenius norm of each rank-one replacement error equals the edge residual norm because the first factor is unit. Apply the triangle inequality, then Cauchy–Schwarz over all edges. The covariance norm squared is the average squared Gram entry between two independently drawn first endpoints of this color, so the test can be evaluated directly from right-site data. It permits disjoint colors to concentrate in unrelated directions. For the automatically feasible construction with one orthogonal axis per basic group of right sites, the squared norm is exactly $`\sum_R\Pr[R\mid i]^2`$, over its axis groups $R$. When those group probabilities are diffuse the bound can be small on both sides. The observed score $F(G)$ is a further test in that case. The verifier's previously proved residual estimate supplies $`\xi\le8\beta+20\varepsilon`$ for exact feasibility at reset parameter $`\beta`$ and printing error $`\varepsilon`$.

There is an exact stopping test on the linear block image. Every color is a matching of $`d_i`$ proper right edges, so $`J_i I J_i^\top`$ is diagonal, with $`2d_i`$ entries of size $1/(4M^2)$. Hence
```math
          \Lambda(G,I)=F(I)=\frac1M\sum_i\sqrt{d_i/2}
```
for **every** unit-diagonal $G$, independently of all signs. Merely optimizing the companion to an orthogonal-site frame gives exactly this degree statistic. An input-dependent first correlation or a subsequent choice among ties must bring the missing information.

For a contrasting calibration take $`n\ge3`$ colors and $n$ orthogonal axes cyclically. For each color $i$ give $d$ disjoint positive edges both endpoint vectors on axis $i$, and $d$ disjoint negative edges both vectors on axis $i+1$. Fresh endpoints suffice for each edge, so the preferred products are jointly satisfiable. With the same frame on both sides $`A_i=(e_ie_i^\top-e_{i+1}e_{i+1}^\top)/(2n)`$. Each trace vanishes, the global covariance is $I/n$, yet $`\Lambda=1/\sqrt2`$. Using independent projections retains information discarded by the traces, the global top fixed-rank mass, and the degree statistic as $d$ grows. This constructed family tests the extraction and has an easy solution. It supplies no evidence of high $F(H)$ for the hard YES image.

The [finite control](../experiments/rounding_signed_color_matrices.py) checks the Gram formulas, bounded polarization, verified raw words, and both calibration cases.
