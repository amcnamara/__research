# Unate source bits in the full five-row law

At the original penalty $`t=2^{-256}`$, take either connected five-row printing of a proper signed 3-CNF. Choose $m$ unpinned source bits that are **unate**: each selected bit has a single polarity in all of its source clauses. Suppose each occurs in at least three clauses, counting multiplicity. The other bits and clauses are arbitrary. If a proposal draws from a square of raw Fourier degree at most $m/5$ over fair truth bits, its full native reverse importance moment satisfies
```math
 C(\pi,Q)\ \ge\ \frac{(36/35)^m}{T\,9^k}.
```
Here the procedure can report any one of at most $T$ adaptive trials, each of the stated degree conditionally on its history, then change up to $k$ selected truth bits with knowledge of the whole instance. It may fill or replace every other bit arbitrarily. Mixtures are allowed. The cost is exponential in $m$ even with $`k\le m/100`$ and polynomially many trials in $m$. One may fix arbitrary positive-probability evidence on exterior *source* bits before generating the trials and target the conditional law. The trial degree assumption then applies under that evidence. The reporting procedure returns one output per run.

On the positive sliding-triple cycle all $n$ source bits qualify for $`n\ge 4`$. Its strict-verifier threshold is below $0.00152536n$ in the fixed-fraction sense. Thus a raw polynomial at degree $0.002n$ can pass with probability tending exponentially to one, while every proposal up to degree $n/5$ pays the displayed cost on the full law. For comparison the full source marginal on the cycle is exactly sampleable by a four-state transfer: consecutive pairs $ab,bc$ have transition weight $`H_{a+b+c}`$, so the trace of the $n$-fold transfer sums all cyclic weights. Restrict the appended bit at a pinned position to compute either child prefix mass, choose the next bit in proportion, then draw the common anchor fairly. Conditional on that anchor and the source, draw each clause block independently, keeping the joint law of its three retained differences. All weights are fixed rationals of polynomial total bit length; exact draws take expected polynomial bit time. [Cycle passage theorem](the-critical-raw-degree-on-the-sliding-triple-cycle.md) · [Literal packet weights and conditional fibers](sat-loss-at-five-row-private-junctions.md)

## From local odds to a full importance bound

Let $`Y_i`$ equal one when selected bit $i$ makes its literal true, and write $`W=\sum_iY_i`$. After summing the native auxiliaries, the weight of a source word is proportional to the product over clauses of $`H_j`$, with $j$ the number of true literals in that clause. On both printers the three literal rational ratios satisfy $`H_{j+1}/H_j>15/7`$ for $`0\le j<3`$. The checker below verifies all six inequalities from the native rational tables.

When all other source bits are fixed, the odds of $`Y_i=1`$ thus exceed $(15/7)^r$ for a bit in $r$ clauses. Averaging conditional *probabilities* over the still-free bits preserves the lower bound $u=3375/3718$ for $`r\ge3`$. Exposing selected sites one at a time using uniform randomness consequently couples $Y$ above $m$ independent Bernoulli-$`u`$ bits. This proof allows arbitrary signs and overlaps in the rest of the formula and arbitrary raw evidence depending only on that exterior. In particular
```math
 \mathbb E_\pi 3^W \ge (1+2u)^m.
```

For one trial, fix its exterior raw word. On every slice of nonzero probability, the squared law of the remaining bits has a normalized amplitude $v$ of degree at most $d$. Restriction and complementing raw signs preserve the degree bound. In the two-point Euclidean word basis put $D=(I-X)/2$ for the bit flip $X$. Then $`K=\sum_iD_i`$ counts raw Fourier degree. With $z=(4/5)^5$ and $`B=\mathop{\mathrm{diag}}\nolimits(1,3)`$ one has
```math
 \mathbb E_v 9^W=\|B^{\otimes m}v\|^2
 \le \lambda_{\max}(M)^m z^{-d},\qquad M=B(I-D+zD)B .
```
Indeed, insert $`z^{K/2}z^{-K/2}`$ before $v$. The degree restriction bounds the squared norm of the latter factor on $v$ by $`z^{-d}`$; the squared operator norm of the first product is $`\lambda_{\max}(M)^m`$. This upper bound is uniform in the exterior word. It also holds after averaging over trial histories and mixtures. Reporting a word among $T$ trials bounds its positive $9^W$ moment by the sum of the trial moments. Each edit can multiply $9^W$ by at most nine.

Set $a=(1+z)/2$, $b=(1-z)/2$, and $L=(4/5)(1+2u)^2(35/36)$. The entries of $M$ are $a,3b,3b,9a$. Both $L-a$ and $(L-a)(L-9a)-9b^2$ are strictly positive by rational substitution. Thus $`\lambda_{\max}(M)\lt L`$. Finally Cauchy–Schwarz gives $`C(\pi,Q)\ge(\mathbb E_\pi 3^W)^2/\mathbb E_Q 9^W`$, with the usual infinite value for missing target support. Since $`z^{-d}\le(5/4)^m`$ the stated lower bound follows. The estimate uses only the marginal on the selected sites, even when the full conditional on all remaining variables is granted. With $`k/m\le1/100`$ the exponent stays positive since $`(36/35)^{100}>9`$.

The result concerns the cost of recovering the native thermal law. Unate bits can always be set to their preferred values in satisfiability search, and this cycle has an explicit all-one witness. The estimate gives no obstruction to verified-word search on this family. [Rational odds, evidence and operator checks](../experiments/check_unate_sites_in_the_full_native_law.py)
