# Bounding decoded clause loss by quantum dimension across product boxes

In the [masked multiplication construction](masked-clause-cut-laws.md), a box has two loop transports $`H_i,V_i`$ with $`H_iV_i=(-1)^{e_i}V_iH_i`$ after conditioning on all central share bits. The scalar $`e_i`$ is its decoded product error. A false original clause requires an error in at least one of its two boxes. This follows by multiplying the local torus equations. [Loop identity and exact two-qubit realizations](masked-torus-holonomies.md)

Suppose the horizontal loop unitaries $`H_i`$ commute jointly. The vertical loops can be arbitrary across boxes. In each classical seed and joint share sector $s$ use normalized trace in dimension $`d_s`$ and weight the sector by its probability. Let
```math
 Q=\mathbb E_s\log_2 d_s,\qquad
 E=\tfrac12\sum_{i\ne j}\|V_iH_j-H_jV_i\|_2 ,
```
where each squared norm uses the overall tracial ensemble. Classical randomness does not contribute to $Q$. For every $`0\lt t\le1`$ the expected number $b$ of erroneous boxes, and therefore the expected number of failed old clauses, satisfy
```math
                             b\le Q/t+tE .
```
In particular if different boxes' horizontal and vertical loops commute then $`b\le Q`$. Joint commutation of the vertical loops is unnecessary. A sublinear number of qubits per sector can support a linear number of product errors only with a quantitative amount of cross-box noncommutation.

## An entropy bound in one sector

Fix a subset $J$ of bad boxes in a sector. Simultaneously diagonalize their commuting $`H_j`$. Cut each unit circle at an independent uniformly rotated diameter and let $`Y_j`$ be the half containing the eigenvalue of $`H_j`$. Taking a uniformly random joint eigenbasis index gives a word distribution $P$. For each fixed choice of diameters its entropy in bits is at most $`\log_2 d_s`$.

For $`i\in J`$, take the uniform original eigenbasis index $a$, apply $`V_i`$, and take index $a'$ by measuring in the same basis. The transition probabilities are $`|(V_i)_{a'a}|^2`$, and the new index is uniform as well. Let $Y'$ be the new half-circle word. The eigenvalue of $`H_i`$ changes sign on every possible transition, because the box is bad. Thus $`Y'_i=1-Y_i`$ almost surely in the choice of diameter. If no other coordinate changes, the new word is exactly $Y$ with bit $i$ flipped. Total variation between $P$ and its one-bit flip $`P^{(i)}`$ is at most the sum of the other coordinates' change probabilities by this coupling.

For any binary distribution, $`H(Y_i\mid Y_{J\setminus i})\ge1-\mathop{\mathrm{TV}}\nolimits(P,P^{(i)})`$. Condition on all other coordinates and use $`h_2(u)\ge1-|1-2u|`$ for a Bernoulli parameter $u$, which follows from concavity on each half of the unit interval. The sum of these conditional entropies is at most the joint entropy by the chain rule and conditioning. For fixed diameters this gives
```math
 |J|\le \log_2 d_s+\sum_{i\ne j\in J}\Pr[Y_j\text{ changes after applying }V_i] .
```
Two unit complex numbers at angular distance $`a\in[0,\pi]`$ fall on opposite sides of a random diameter with probability $`a/\pi\le |z-z'|/2`$. After averaging over diameters and the doubly stochastic transitions, Cauchy–Schwarz bounds the $i,j$ change probability by $`\|V_iH_j-H_jV_i\|_{2,s}/2`$. Indeed its squared chord average is exactly the normalized squared Hilbert–Schmidt commutator in this eigenbasis.

Now keep each bad box of the sector independently with probability $t$ to form $J$. Its expected size is $t$ times the number of bad boxes, while each ordered pair enters with probability $t^2$. Average over sectors and use Cauchy–Schwarz on the conditional norms. Extending the resulting sum to all ordered distinct pairs proves the displayed bound. This use of subsets is important when many small pair errors accumulate.

## Search criterion and a calibration on actual boxes

When $`E\ge Q>0`$, taking $`t=\sqrt{Q/E}`$ gives $`b\le2\sqrt{QE}`$. For $`E\lt Q`$, taking $t=1$ gives $`b\le Q+E`$. In particular let $m$ be the number of old clauses in a perfect-completeness gap image, with at least $`\gamma m`$ failures on NO. For $`0<\delta<\gamma`$, if $`0\lt Q\le(\gamma-\delta)m/2`$ and $`E\le(\gamma-\delta)^2m^2/(4Q)`$, the expected loss is at most $`(\gamma-\delta)m`$. If $Q=0$ then all sectors are scalar and every product is correct. With uniform efficient preparation of the stated tracial ensemble, including its classical weights, uniform efficient central-share measurements, and a uniformly constructible model meeting these assumptions on every YES, direct measurement beats the NO threshold with probability at least $`\delta/\gamma`$. Inverse-polynomial slack suffices. Such a constructor would give SAT in BQP and hence P=NP under the external premise P=BQP. This condition bounds interference *between different boxes* and the dimension available in a sector. It makes no smallness assumption on each box's own loop commutator. Exact local equations and central shares remain hypotheses. The uniform constructor is open.

The dependence on dimension and on the cross terms can be tested using the actual contextual model. Fix a raw word with $b$ false clauses, choose its true first products, and put its $b$ odd boxes as evenly as possible into $r$ reusable two-qubit registers ($`1\le r\le b`$). Use the routed magic-square model with classical circulation masks. In each bad box its two loop transports are Pauli strings up to phases and anticommute. By a unitary change of basis on that box's four-dimensional register one can make them phase multiples of $`Z\otimes I`$ and $`X\otimes I`$. Indeed after removing phases each is a Hermitian involution; the second pairs opposite eigenspaces of the first, giving the displayed basis. Conjugate every edge observable of that box by the same change. In even boxes use only scalar edges. Independent twirls still give the prescribed pair table, including between boxes that reuse a register; each star projector averages to a scalar conditional on the shares. All horizontal loops commute. The conditional dimension is $4^r$, and pairs of distinct bad boxes have commutator norm two precisely when they use the same register. If $`u_a`$ are the bucket loads then $`E=\sum_a u_a(u_a-1)< b^2/r`$ for balanced loads. When $`b>2Q`$ the general theorem requires $`E\ge b^2/(4Q)`$. Thus at fixed available qubit count these contextual examples have the same order of growth as the general lower bound. The tests constrain the cost of realizing erroneous words, while the word itself can still be solved by other means.

The [exact and numerical controls](../experiments/masked_loop_dimension.py) checked the conditional entropy bound on 6,560 discrete laws, the diameter estimate on 188 cyclic transitions, and the tradeoff on 4,950 balanced allocations of defective boxes to Pauli registers.
