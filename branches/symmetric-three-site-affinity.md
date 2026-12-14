# A three-quarter affinity bound for a repeated XOR bit

Let a component have weight equal to a product of nonnegative site activities on the twisted nonsingular principal minors of a symmetric binary matrix. Sum ordinary weights over all hidden sites, fix any further sites to specified bits of joint positive probability, and retain three distinct sites. For their resulting probability law $q$, the squared Hellinger affinity with a bit written three times uniformly is at most $3/4$. The matrix, activities, twist, number of hidden sites and visible/hidden cut rank are unrestricted. The argument combines the two bit orientations of the [local cubic inequality](sampler-counterexamples.md#a-three-site-probability-inequality).

Write $a=q(000)$, $b=q(111)$, and let $A,B$ be the total probabilities of words of Hamming weight one and two. Put $S=a+b$ and $L=A+B$, so $S+L=1$. The cubic inequality gives

```math
  3a^{2/3}b^{1/3}\le 3A+2\sqrt{3aB}.
```

Flipping the three retained bits is another twist after interchanging their two activities. Applying the same inequality after this flip interchanges $a,b$ and $A,B$. Adding, taking the arithmetic-geometric mean bound on the left and Cauchy–Schwarz on the right gives

```math
  6\sqrt{ab} \le 3L+2\sqrt{3SL}.
```

When $`L\ge S/3`$, the squared affinity $`H^2=(S+2\sqrt{ab})/2`$ is at most $`S\le 3(S+L)/4`$. When $`L\le S/3`$, the product
$`(\sqrt S-\sqrt{3L})(\sqrt S-\sqrt{L/3})`$ is nonnegative. Expanding yields $`(4/\sqrt3)\sqrt{SL}\le S+L`$, hence

```math
    4\sqrt{ab}\le 2L+(4/\sqrt3)\sqrt{SL}\le S+3L.
```

Substituting into $H^2$ gives $`H^2\le3(S+L)/4=3/4`$ in this case as well. An endpoint of zero mass gives $`H^2\le1/2`$ directly. A real self-dual cubic attains this bound exactly. For actual binary terminal marginals the binary exchanges and a common visible tilt give $`H^2\le12/17`$. [Attainment and strict binary gap](binary-three-site-exchange-gap.md)

On the connected XOR path with 24 copies of each of $k$ independent differences, retain three copies per difference. Hard pinning after any reachable clean prefix leaves each component in the stated class. Under the clean target $P$ the next triple is a fresh fair repeated bit, so conditioning successively gives affinity at most $`(3/4)^{k/2}`$ per component. For a mixture with weights $`w_j`$, square-root subadditivity multiplies this bound by $`\sum_j\sqrt{w_j}`$. The observed physical target dominates the clean marginal pointwise by $`1/[4(1+u)^{1656k}]`$, where $`0\le u\le2^{-95}`$ at the fixed compiler strengths. Fiberwise Cauchy–Schwarz and $`C(P,Q) H(P,Q)^2\ge1`$ then give the following lower bound on the full relative second moment $`C(\pi,Q)=\sum_\omega \pi(\omega)^2/Q(\omega)`$ for *any* completion of the other physical sites. [Conditional transfer and clean mass](sampler-counterexamples.md#independent-check-of-the-conditional-triple-transfer)

```math
 C(\pi,Q) \ \ge
 \frac{[(4/3)/(1+u)^{3312}]^k}{16(\sum_j\sqrt{w_j})^2}
 \ \ge\ \frac{2^{2k/5}}{16(\sum_j\sqrt{w_j})^2}.
```

For the last step, put $`m=5\cdot3312`$. The integer inequality $`256m<13\cdot2^{95}`$ gives $`(1+u)^m\le(1-mu)^{-1}<256/243=(4/3)^5/4`$. The first inequality follows by bounding the binomial coefficients by powers of $m$. For $R$ components, $`(\sum_j\sqrt{w_j})^2\le R`$, so polynomial physical second moment requires $`R\ge 2^{2k/5}/\mathop{\mathrm{poly}}\nolimits(k)`$.

The prohibition is on product site activities within each projected component. A general joint hidden weighting can write a shared bit directly. The XOR difference constraints themselves can be sampled exactly on the clean path, and a decision procedure for arbitrary SAT still needs to recover consistent choices from its clauses. The [exact finite check](../experiments/symmetric_three_site_affinity.py) enumerates endpoint masses by principal minors and verifies the physical exponent with integer arithmetic.
