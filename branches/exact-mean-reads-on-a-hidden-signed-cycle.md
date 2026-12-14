# Exact sampling with the fewest expected sign reads on a cycle

Consider a cycle of $`n\ge3`$ equalities with arbitrary hidden sign vector $h$. A sampler can query individual signs, pay for each read, stop adaptively and use private random coins. It must produce the exact homogeneous active spin law on **every** signing, including both parities. If $x$ is the output spin word, let $`y_i=x_i\oplus x_{i+1}`$ be its edge differences and $`e=h\oplus y`$ its thermal errors. The differences have even parity. At error probability $`0\lt p<1/2`$ the target errors are independent Bernoulli($p$) conditioned on having the parity of $h$, and the two spin lifts are equally likely. [Cycle model and fixed read caps](thermal-queries-on-a-signed-equality-cycle.md)

Put $u=1-2p$. The minimum worst-signing expected number of signs read is exactly
```math
             \boxed{\displaystyle n\,\frac{u-u^{2n-1}}{1-u^{2n}}.}
```
The same algorithm attains this cost on every signing. It copies every sign it reads and always leaves at least one sign unread. The optimal expected number unread is $`2pn(1+u^{2n-1})/(1-u^{2n})`$, improving the previous $2p(1-p)n+o(n)$ construction. The at-least-one guarantee is also sharp among exact samplers with a deterministic cap. [Fixed-cap boundary and prior construction](thermal-queries-on-a-signed-equality-cycle.md#exact-sampling-with-one-sign-always-unread)

## An adaptive lower bound and a matching positive expansion

Draw the hidden signs independently and fairly for the lower bound. Fix the sampler's coins and its complete stopping transcript. Every unread sign is still independent and fair, while the output on that transcript is fixed. If $L$ signs remain unread and $H$ errors lie among the read sites, then $`\mathbb E(|e|\mid{\rm transcript,coins})=H+L/2`$. This also holds when the sampler reads all signs or none. Repeated reads can be cached. Thus any exact sampler leaves at most $`2\mathbb E|e|`$ signs unread on average over the uniform signing, and its worst-signing expected read cost is at least $`n-2\mathbb E|e|`$.

The target under this prior draws each input parity with probability $1/2$. With $A(z)=1-p+pz$ its error-count generating polynomial is
```math
      q^*(z)=\frac{A(z)^n-u^nA(-z)^n}{1-u^{2n}},\qquad
      (q^*)'(1)=\frac{np(1+u^{2n-1})}{1-u^{2n}} .
```
Substituting $z=2b-1$ gives a probability distribution for the number of unread signs,
```math
 q^*(2b-1)=\frac{(u+2pb)^n-u^n(1-2pb)^n}{1-u^{2n}}
          =\sum_{\ell=1}^n w_\ell b^\ell,\qquad
 w_\ell=\binom n\ell (2p)^\ell u^{n-\ell}\frac{1-(-u)^\ell}{1-u^{2n}}.
```
They sum to one and the constant coefficient vanishes. Choose $L$ with these masses, leave a uniform $L$-subset unread, and copy the read signs into the output differences. Fill the unread differences uniformly among completions with even total parity, then choose a fair root spin and propagate the differences around the cycle. The initial subset does not depend on the signing. If its unread errors were unconstrained fair bits, their count polynomial would be $`\sum_\ell w_\ell((1+z)/2)^\ell=q^*(z)`$. Each nonempty subset gives exactly half of its mass to each parity; filling the even differences therefore multiplies the appropriate error-parity layer by two. For each fixed signing the resulting error positions are uniform conditional on their count. This reproduces the full target, and $H=0$ on every run. Differentiating the expansion gives $`\mathbb E L=2(q^*)'(1)`$.

One implementation flags edges independently with probability $2p$, then accepts the flags with probability $(1-(-u)^L)/2$. The acceptance probability is $`(1-u^{2n})/2`$. Rejected flags require no sign reads. At fixed rational $p$ all these draws admit exact rational sampling in expected polynomial time.

## The finite linear program

Average an adaptive sampler over independent fair hidden signs. For each leaf the full count polynomial is $z^H((1+z)/2)^L$ by the stopping-transcript observation. Hence a relaxation of the exact problem maximizes $`\sum_{\ell,h}\ell a_{\ell,h}`$ over nonnegative $`a_{\ell,h}`$ with
```math
    \sum_{\ell=0}^n\sum_{h=0}^{n-\ell} a_{\ell,h}
       [z^j]\, z^h((1+z)/2)^\ell=[z^j]q^*(z),\qquad 0\le j\le n .
```
This includes the all-read columns with $`\ell=0`$. The constraint at polynomial argument one gives total mass one. The dual weights $2j$ price column $`(\ell,h)`$ at $`\ell+2h`$, so they are feasible. Placing the $`w_\ell`$ on $`(\ell,0)`$ gives a feasible optimum, realized by the actual sampler. Complementary slackness explains why queried signs can be copied without adding any error. The checker solves this LP by rational simplex pivots from the all-read basis independently of the expansion.

## Unequal edge probabilities and read costs

Let edge $i$ have known rational error probability $`p_i\in(0,1/2)`$ and positive read cost $`c_i`$. Put $`u_i=1-2p_i`$ and $`d=\prod_i u_i`$. One sampler simultaneously attains the minimum for **every** such cost vector. Its expected cost on each signing is
```math
                      \sum_{i=1}^n c_i\,\frac{u_i-d^2/u_i}{1-d^2}.
```
For the proof use the multivariate balanced-parity polynomial
```math
 Q^*(\mathbf z)=
 \frac{\prod_i(1-p_i+p_i z_i)-d\prod_i(1-p_i-p_i z_i)}{1-d^2}.
```
Its coefficients are the exact product error law conditioned on each parity and averaged with equal weights. Set $`z_i=2b_i-1`$. The coefficient of $`\prod_{i\in U} b_i`$ is
```math
 w_U=\prod_{i\in U}(2p_i)\prod_{i\notin U}u_i\,
          \frac{1-\prod_{i\in U}(-u_i)}{1-d^2}.
```
The empty-set weight is zero and the other weights are positive. Skip $U$ drawn with these weights, copy every remaining sign and fill the even differences uniformly as above. A fair completion on a nonempty $U$ contributes exactly its multivariate polynomial $`\prod_{i\in U}(1+z_i)/2^{|U|}`$, before conditioning its parity. This verifies every individual error atom on every signing. The chance of skipping $i$ is $`2\partial_iQ^*(\mathbf1)=2p_i(1+d^2/u_i)/(1-d^2)`$. Under the fair input prior the stopping-transcript lower bound applies separately to edge $i$, because an unread error there has conditional mean $1/2$. Multiplying by $`c_i`$ and summing gives optimality for all the stated costs.

Run the finite controls from the repository root.

    python3 -B experiments/signed_cycle_exact_mean_reads.py

The checker solves 24 rational count LPs for $`3\le n\le10`$ in 156 simplex pivots. It checks 10,880 exact difference-word probabilities over all signings of small cycles with equal and unequal odds and confirms the conditional error identity on 3,024 variable-stopping input traces. [Reproducer](../experiments/signed_cycle_exact_mean_reads.py)
