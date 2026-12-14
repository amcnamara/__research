# The exact cost of one pairwise law on a product of triples

Let $`P=\bigotimes_{i=1}^r p_i`$ on disjoint binary triples, with every atom positive. Write $`C(P,Q)=\sum_xP(x)^2/Q(x)`$. Even when the proposal $Q$ has arbitrary pair potentials between different triples, its unique minimizing law is a product. The minimum is
```math
                       \min_Q C(P,Q)=\prod_i Z_i^2 .
```
Each $`Z_i`$ comes from one strictly monotone scalar equation on eight atoms. More generally, a factor on any number of sites can affect this optimum only on triples it contains in full, provided all internal pairs are allowed. This gives a necessary condition on higher-order proposals for the existing protected-triple physical layout. The known mixture obstruction uses a separate four-sample argument. [Physical layout](a-three-body-obstruction-to-dense-pairwise-source-laws.md) · [Mixture theorem](four-coupled-words-for-dense-pairwise-mixtures.md)

## The eight-atom calculation

For one triple let $`\sigma_x=(-1)^{|x|}`$, $`p_x=p(x)`$, and $`D=\sum_x\sigma_x\log p_x`$. There is a unique real $u$ solving
```math
                   D+\sum_x\mathop{\mathrm{asinh}}\nolimits(u/p_x)=0 .
```
The left side is continuous, strictly increasing and unbounded in both directions. Set
```math
 Z=\sum_x\sqrt{p_x^2+u^2},\qquad
 q_x=\frac{\sqrt{p_x^2+u^2}+\sigma_x u}{Z},\qquad
 w_x=\frac{\sqrt{p_x^2+u^2}-\sigma_x u}{Z}.
```
Both laws are positive and normalized because the signs sum to zero. Their product is $`q_xw_x=p_x^2/Z^2`$, so $C(p,q)=Z^2$. The expansion of $`\log q_x`$ in binary characters has vanishing cubic coefficient. Indeed,
```math
 \sum_x\sigma_x\log q_x
   =D+\sum_x\mathop{\mathrm{asinh}}\nolimits(u/p_x)=0 .
```
The remaining characters depend on at most two sites, so $q$ is pairwise. The difference $`q_x-w_x=2\sigma_x u/Z`$ sums to zero on every proper marginal. In particular $q,w$ agree on each two-site table. If $D=0$ then $q=w=p$ and $Z=1$.

## Optimality on the full graph and on higher-order scopes

For the complete pairwise model put $`Q_*=\bigotimes_i q_i`$, $`W_*=\bigotimes_i w_i`$, and $`C_*=\prod_i Z_i^2`$. The first law belongs to the model, and $`W_*=P^2/(C_*Q_*)`$ entrywise. The two laws have identical marginal tables on every allowed scope. Within a triple this follows from parity cancellation. Across triples it follows by independence.

For any positive proposal $Q$ in the model write $`W_Q=P^2/[C(P,Q)Q]`$. The log ratio $`\log(Q_*/Q)`$ is a sum of functions of allowed scopes, so it has the same expectation under $`W_*`$ and $`Q_*`$. Direct substitution in the two relative entropies gives the exact identity
```math
       \log\frac{C(P,Q)}{C_*}
            =D_{\rm KL}(Q_*\Vert Q)+D_{\rm KL}(W_*\Vert W_Q).
```
This proves the minimum and uniqueness as a probability law. A zero in $Q$ incurs infinite cost since $P$ is positive. As a calibration, take $`p_x=1/32`$ on even words and $7/32$ on odd words. Then $u=3/40$, the optimal $q$ is uniform, and the minimum on $r$ copies is exactly $(25/16)^r$.

Now allow arbitrary factor scopes in addition to all internal pairs. Call a triple covered if one allowed scope contains all three of its sites. On covered triples set $`q_i=w_i=p_i`$, $`Z_i=1`$. These local factors can be placed in a covering scope by ignoring its other arguments. On each remaining triple any allowed scope sees only a proper marginal, on which $`q_i,w_i`$ agree. Taking products gives identical tables on the entire scope even if it meets all $r$ triples. The same identity proves that the minimum is exactly the product of the scalar costs on the uncovered triples. For a model missing some internal pairs this is still a lower bound by enlarging its allowed factors. [Exact scalar, moment and dense perturbation checks](../experiments/optimal_pairwise_moment_on_triple_products.py)

## A physical cost for missing full triples

Suppose $`p_i(x)\ge s>0`$ and $`|D_i|\ge d`$, with $`d\le1`$. Write $`a_x=|\mathop{\mathrm{asinh}}\nolimits(u/p_i(x))|`$. The scalar equation gives $`\sum a_x=|D_i|`$. Thus
```math
 Z_i-1=\sum_x p_i(x)(\cosh a_x-1)
        \ge \frac{s}{2}\sum_x a_x^2
        \ge \frac{s d^2}{16}=4g,\qquad g=sd^2/64 .
```
On the original joined-expander layout take $`s=s_0,d=\Delta`$. At an exterior record $O$ with $r$ eligible triples the active-majority conditional law dominates $`e^{-gr/8}\bigotimes_i p_i`$ pointwise. A raw proposal specified by one product of positive factors restricts to a product of the same factors with the exterior fixed. If $h$ of the $r$ triples are uncovered on this fiber, its conditional moment is therefore at least
```math
             e^{-gr/4}\prod_{i\ {\rm uncovered}} Z_i^2
                  \ \ge\ \exp\{2h\log(1+4g)-gr/4\}.
```
The estimate also applies to a proposal that selects its scopes from the exposed record, provided its conditional density on the full remaining cube has the stated factorization. A latent variable summed out of that density can change its scopes.

For example, assume $`h\ge r/16`$ on every record with $`r\ge r_0=bm/2`$, using the layout's $`m=\lfloor c_1 n\rfloor`$ tested triples. Since $`s\le1/8`$, $`g\le1/512`$ and $`2\log(1+4g)\ge 8g/(1+4g)>7g`$. The conditional exponent is at least $3gr/16$. The active-majority law gives these records mass at least $`1-e^{-bm/8}`$. Sum their conditional costs using Cauchy–Schwarz on the record probabilities, restore the active-majority weight, and project any physical completion onto its raw marginal. The full bound is
```math
              C(\pi,Q)\ge (31/32)^2(1-e^{-bm/8})^2 e^{3gr_0/16}.
```
It applies to factors of unbounded arity under the stated coverage condition. It gives no upper bound for proposals covering every triple, since the physical exterior and its distribution still enter their cost. [Uniform domination and eligibility constants](a-three-body-obstruction-to-dense-pairwise-source-laws.md#from-the-product-of-wired-triples-to-a-complete-pairwise-graph)
