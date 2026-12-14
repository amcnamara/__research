# A SAT decision from one thermal pair in a random clause prefix

Fix a rational clause weight $`0\lt a<1`$, for example $a=1/2$. SAT has a deterministic reduction to an ordered list of proper signed NAE triples on which it suffices to estimate the **average signed two-spin correlation** for a uniformly chosen pair of the next triple under the Gibbs law of the preceding triples. Any ordering of the printed list works. There are no external fields, each spin is fair, the maximum degree is constant, and the queried sites are either disconnected or at distance growing with the input. The temperature and accuracy are fixed independently of input size.

## A gap for the next prediction

Let $m$ be the number of triples and $n$ the number of sites. Let $`V_t(x)`$ count failures among the first $t$ triples and $`Z_t=\sum_x a^{V_t(x)}`$. Under the word law with weights $`a^{V_{t-1}(x)}`$, let $`f_t`$ be the failure probability of triple $t$. Adding it multiplies the partition function by $`1-(1-a)f_t`$. Thus
```math
 (1-a)\sum_t f_t\ \le\ n\log 2-\log Z_m\ \le\ \log(1/a)\sum_t f_t .
```
The scalar middle term telescopes from $`Z_0=2^n`$. The lower bound is the tangent inequality for the negative logarithm; the upper bound is its chord between $f=0$ and $f=1$. A perfect word gives $`Z_m\ge1`$. If every word has at least $g m$ failures then $`Z_m\le 2^n a^{gm}`$. Consequently
```math
 \text{YES: }\quad \bar f\le\frac{n\log2}{m(1-a)},\qquad
 \text{NO: }\quad \bar f\ge g .
```
The argument is valid for every ordering, including orders chosen after inspecting all signs. It is an exponential-weights prediction bound with a converse on the actual gap instance. No sampling or mixing claim is used to obtain it.

Start with the bounded-occurrence perfect-completeness signed NAE triple reduction, with a fixed positive failure gap. Duplicate each occurrence a sufficiently large constant number of times and apply the deterministic equal-size permutation lift to the bounded-degree input, using one tag/batch per occurrence. For each base triple the two forbidden NAE corners are two boxes. The discrepancy changes their total probability by at most twice the prescribed box error. Independent rounding of a uniform clone per original variable retains the old soundness lower bound in expectation; constant clone words preserve completeness. Choose the error first to retain a fixed gap $`g>0`$. Equal batch sizes and the free duplication constant ensure $`n\log2/[m(1-a)]\le g/4`$. The lift keeps degree bounded and gives block-variable incidence girth $`G=\Omega(\log\log(m+2))`$. The constants may depend on $a,g$. In particular taking $a$ close to one increases the density and can increase the degree. [Bounded-degree signed NAE source](two-plane-projection-choice.md) · [Density, batch sizes and deterministic growing girth](high-girth-near-parity-gap.md#growing-girth)

## A zero-field pair observable

Write $`s_i\in\{-1,1\}`$ for a variable spin and $`\epsilon_i`$ for its literal sign in the held-out triple. Its failure indicator is
```math
          (1+\epsilon_i\epsilon_j s_i s_j+
               \epsilon_i\epsilon_k s_i s_k+
               \epsilon_j\epsilon_k s_j s_k)/4.
```
The prefix is a zero-field Ising model: each earlier NAE factor is $`a^{1/4}`$ times the product on its three pairs of $`\exp[(\log a)\epsilon_i\epsilon_j s_i s_j/4]`$. Spin-flip symmetry holds on each connected component. Pick $t$ uniformly and a uniformly random unordered pair in triple $t$. Write $C$ for the expectation of the signed product, including both choices and the thermal law. Exactly $`C=(4\bar f-1)/3`$. On YES it is at most $(g-1)/3$ and on NO it is at least $(4g-1)/3$. Estimation to error strictly below $g/2$ distinguishes the two.

If a queried pair is connected in the prefix, a shortest path in its pair graph can be chosen to use any given earlier triangle at most once, by its clique edges. Lift that path to the incidence graph and close it through the held-out triple. This gives a cycle and proves pair distance at least $G/2-1$. Disconnected pairs have zero correlation. For instance on YES the fraction of random pairs with signed correlation $`\le -(1-g)/6`$ is at least $(1-g)/(5+g)$: use the YES mean and the range $`[-1,1]`$. These are distant *connected* pairs. Any predictor uniformly tending to zero with distance misses a constant average on this satisfiable image.

Only the average matters. A procedure returning bounded numbers or signs with absolute error below $g/2$ in **overall mean**, including its internal randomness and both random choices, can be repeated a constant number of times (for fixed slack) and thresholded. It may be inaccurate on specific prefixes or pairs. A deterministic polynomial computation of the mean gives $P=NP$. A uniform bounded-error quantum procedure with the stated guarantee on both outcomes gives SAT in BQP and, under the external premise $P=BQP$, gives $P=NP$. Existence of that procedure is open. The threshold is for the signed product in the prefix, with the signs of the *held-out* clause applied in the scoring.

These are also stages of the ten-symbol Gibbs construction. Represent each NAE by the two complementary OR clauses, grouping their ports on the same three sites. Exactly one of the pair fails on a monochromatic literal triple. If duplicated clauses are required, their common bias is chosen so their product has weight $a$. Adding the entire group realizes the displayed prefix weight. The distances above refer to the triangle interaction graph of the common word. [Local binary section conversion](biased-binary-sections-of-the-ten-symbol-verifier.md) · [Exact prefix checks](../experiments/held_out_pair_correlations_on_signed_nae.py)
