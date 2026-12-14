# One entropy budget for a paired row with many short lifts

The [public short shift](one-row-of-a-paired-prism-address-with-a-public-short-lift.md) at 56538e61 gives the claimed gap at one specified ternary row. Here is a direct argument for the marginal using just **one** bias parameter, even when many short lifts of the same address give different displacements. The two natural weightings have different finite frequencies. They obey closely related entropy estimates.

## Fix the bias using the minimum displacement

Use the full $N$ columns and nullity $b$ of the printed matrix $M$. Let $t=N/8$, $I$ be the reached addresses paired by translation by $`\sigma`$, and $D$ the least weight of any vector of syndrome $`\sigma`$. The construction gives $`0\lt D\le t`$. Put

```math
 u=\frac{t-D/2}{N-D},\qquad
 C=D+(N-D)h_2(u),\qquad
 \kappa=-1-\tfrac12\log_2(u(1-u)).
```

Here $`h_2`$ is binary entropy in bits. We have $`0\lt u\le1/8`$ and $`\kappa>1/2`$.

For a uniform **distinct address** $S$ in $I$, choose arbitrary short lifts $X,Y$ of $`S,S+\sigma`$. The choice can depend on the entire pair. Define $V=X+Y$ with binary addition, and $`j=|V|`$. The [intersection count](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#exponential-rate-with-finite-errors) on one minimum shift gives at least $2^C/(N+1)^3$ first representatives. Dividing by at most $2^b$ preimages gives a lower bound on $`|I|`$. Since $X$ determines $S$ and $V$ has at most $2^b$ possible values,

```math
 H(X\mid V)\ge \log_2 |I|-b\ge C-A,\qquad A=2b+3\log_2(N+1).
```

For **uniform ordered short word pairs**, $(X,V)$ determines $(X,Y)$ and conversely. The same minimum shift already supplies $2^C/(N+1)^3$ pairs, so the displayed bound holds with $`A=b+3\log_2(N+1)`$. These counts retain the duplicate helper columns, alternate lifts and every kernel choice.

For each value $v$ let $`\mu_v`$ assign fair bits on its support and independent bits with common probability $u$ elsewhere. Every first lift compatible with $v$ has at most $t-j/2$ ones off this support by adding the two weight bounds. Its surprise under $`\mu_v`$ is at most

```math
 j-(t-j/2)\log_2 u-(N-t-j/2)\log_2(1-u)
 = C-\kappa(j-D).
```

The right side is affine in $j$ because the bias was fixed at $D$. Taking expectations and subtracting conditional entropy proves

```math
 \mathbb E_V D_{\rm KL}^{(2)}(P_{X\mid V}\parallel\mu_V)
   +\kappa\,\mathbb E(j-D)\le A. \qquad (1)
```

The divergence uses base-two logs. This bound pays simultaneously for a displaced mode and for nonuniformity of the chosen preimages inside that mode.

## A single original test

Let $m$ be the number of added disjoint within-layer checks. Let $`p_i(v)`$ be the actual conditional mean of check $i$ on the first lift. In mode one, the added triple of $v$ is $110$, giving reference mean $r(v)=1/2$. In mode zero the triple is $000$ and $`r(v)=(1-(1-2u)^3)/2\le37/128`$. The reference outputs are mutually independent under $`\mu_v`$ by disjointness. The actual outputs can be arbitrarily dependent.

Passing to these outputs decreases divergence, by the log-sum inequality within each output fiber. Against a product reference the output divergence dominates the sum of its one-bit divergences by subadditivity of entropy. Each one-bit divergence in bits is at least twice the squared bias difference, since its second derivative in the actual mean is at least four and it vanishes with zero slope at the reference mean. Thus (1) gives

```math
 \sum_{i=1}^m \mathbb E(p_i(V)-r(V))^2\le A/2.
```

Use the [row involution](../lean/PairedPrismRowSymmetry.lean) at 56645964. The three-site exchange fixes the kernel and public shift pointwise on the registered construction, and permutes the paired addresses. On ordered short word pairs apply the same exchange to both words. Under either weighting all $m$ unconditional row expectations coincide. The arbitrary lift choices for each address need not respect the permutation since the observed bits are functions of the address. Averaging and applying Cauchy–Schwarz yields, for the designated row,

```math
 \left|\Pr[S_1=1]-\mathbb E\,r(V)\right|\le\sqrt{A/(2m)}.
```

Here $`S_1`$ denotes the first designated check, with zero-based row index zero in the finite script. On NO the [protected absent label](one-row-of-a-paired-prism-address-with-a-public-short-lift.md#two-modes-in-one-regular-matrix) forces mode one at every displacement of weight at most $2t$. On YES the minimum is at most $(e+o(1))N$ with $`e=(1024/1027)(649/2^{20})`$. A mode-one lift costs at least $2kw=(2/1027+o(1))N$. Put $`\Delta=2kw-D`$, positive on sufficiently large YES inputs. Equation (1) bounds the probability of this mode by $`A/(\kappa\Delta)`$. It follows that

```math
 \Pr[S_1=1]\le 37/128 + \sqrt{A/(2m)}+2A/\Delta
 \quad\text{on YES},\qquad
 \Pr[S_1=1]\ge 1/2-\sqrt{A/(2m)}
 \quad\text{on NO}.
```

With $b=o(N)$ and $`m/N\to1/1027`$ both errors vanish. For example $`A/m\le2^{-17}`$ and on YES $`A/\Delta\le2^{-10}`$ suffice for the $1/256$ tolerance. After another $1/10$ in variation the gap on each side of $101/256$ is at least $1/640$. This proof uses the original distance estimates. It covers the marginal, leaving the parent's exponentially small decoder failure analysis and its sampler construction as separate steps.

## Forty-column test by cosets

The [checker](../experiments/check_the_fixed_paired_row_by_kernel_cosets.py) at 89b8e278 takes only the generated incidence triples and the public shift word. Greedily choose a basis of printed columns. Each dependent column gives a distinct null generator with a private dependent site. A representative with all dependent sites zero runs once over each address. Group its remaining sites by their bits in every kernel vector, the public word and the four observed rows. A choice of $j$ ones among $a$ sites in a group has multiplicity $`\binom aj`$. All lifts have the same respective weights throughout this class, so one representative suffices per occupancy vector.

For each representative count the short translates in its own coset and in the shifted coset. If both counts $l,r$ are positive, give the class multiplicity once to the address law and $lr$ times to the short-pair law. The inferred nullities were two without and three with the alternative, and the protected minimum was twelve on both. There are 760,099 words in the original ball but only 667,928 and 661,792 distinct addresses respectively.

| Alternative | Mark | First-row ones / paired addresses | First-row ones / word pairs | Addresses admitting both modes | Word pairs over those addresses |
|---|---:|---:|---:|---:|---:|
| No | 0 | 30,038 / 48,176 | 40,214 / 65,234 | 0 | 0 |
| No | 1 | 7,158 / 12,272 | 8,948 / 15,404 | 0 | 0 |
| Yes | 0 | 63,552 / 198,032 | 98,074 / 301,828 | 8,414 | 39,852 |
| Yes | 1 | 13,890 / 53,696 | 21,902 / 80,638 | 5,888 | 16,940 |

Swapping the sites of rows zero and one fixes the shift word and all null vectors. The two observed means agree under either law. A different exchange, between zero-based rows 4 and 20, fixes the public word and both rows still have zero shift. But the kernel generator supported on 20 and 21 leaves the kernel. On the first input in the table these two rows contain respectively **10,326 versus 7,292** distinct paired ones and **12,954 versus 18,522** word-pair ones. This reversal holds on all four inputs. Merely fixing the short shift does not justify the row exchange.

The first-row test uses the finite threshold $9/20$ on these four examples. In particular with the alternative and mark zero, the distinct-address frequency plus $1/10$ exceeds $101/256$. The latter threshold has the proved large-size margin. Run the Python checker with NumPy and the experiments directory available. A clean archive passed. This comparison grants the public construction and performs no new large print.
