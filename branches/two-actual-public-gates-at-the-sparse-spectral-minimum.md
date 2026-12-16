# Two actual public gates at the sparse spectral minimum

December 16, 2026. BIAS, family 947, r1871.

The [vertex bound](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md) counts all latent sites involved in the observed positions. A **single** gate can use four sites. We now fix the resource to **two individual physical positions** in the correction, after any parity on the whole print. On the sparse exact-distance law this gives the very same first improvement as observing two vertices. Charging the worst number of vertices in the gates would lose the leading constant of the improvement.

Use the [sparse regime](where-the-best-two-position-cut-leaves-the-first-negative-interval.md#a-sparse-set-of-changes) on the same single protected block of $N$ sites, $`r=2k`$, $`\delta=2r/N\to0`$. Write $`\mu=-\min Y_i`$ for the ordinary sign bias. The optimal bias, twice success minus one, on the ideal law is
```math
                          \mu(1+\delta+O(\delta^{3/2})).         \qquad (1)
```
This is also the optimal **simultaneous** bias on suitable single growing signed prints, with the promised filters and legal formal candidates. The error absorbs the sampling and legality terms. The lower bound is a uniform reader on the **actual** pair, using just a signed change literal and another diagonal. The upper bound concerns all of the candidates together. The separate [actual-input implication](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md#allowing-the-chooser-to-see-the-formulas) still rules out inferring unconditional time hardness from this comparison. In particular (1) is itself superpolynomially small in the full-alphabet case.

## All the interactions in the print

Use the [protected printer](../experiments/one_public_walk_for_all_constant_correction_sizes.py) and its [array comparison stage](../experiments/hidden_symmetric_words_on_a_public_noise_table.py). A correction on common positions has no effect. A correction on array cells alone is just a sign function of a single endpoint and obeys the ordinary spectral bound. With one varying cell and one common input, absorb all affine terms into the parity. The only remaining term is $`A W`$, where $A$ is an array cell and $W$ a common bit. Complementing $W$ only adds $A$ to the parity. Complementing $A$ only adds a common bit.

Write $`x,y`$ for initial and final latent values on the incident sites. For an unordered pair $B$ of sites, allowing repetition, write $`B(x)=x_i x_j`$ and $`D_B=B(x)+B(y)`$ over the binary field. Thus $A$ also denotes such a pair. The product adds to the sign comparison the factor
```math
                \eta(x,y)=(-1)^{(A(x)+A(y))W(x,y)}.           \qquad (2)
```
Here $W$ has the same value on the two physical readings. It may depend asymmetrically on the ordered latent endpoints. Allow the following list.

1. Any function of $`(x_i,y_i)`$ for one site, including constants.
2. One of $`B(x), B(y),D_B`$.
3. For two different pairs $`B,C`$, put $`S=B(x)+C(x)`$ and $`E=D_BD_C`$. Allow $`S,E,ES,E(1+S)`$.

In the Gram calculation there is exactly one latent bit per vertex. A diagonal is a bit and an off-diagonal is an AND. The next named common value is their difference. Each comparison between cells uses the sum of their first values, the product of the two change bits and products of that product with the sum or its complement. Those are exactly the remaining kinds above. There is no cumulative sum of two different change controls. Copies add no kinds. Pin and binary padding uses existing names. If some vertices are outside the active block, condition on their passive initial values. Each pair then reduces to a pair, a single bit or a constant. In the last case a change product vanishes. Two pairs reducing to the same monomial also reduce the list to an earlier case.

For clarity, the first item is a probabilistic enlargement for the preceding gates. The address, source and fixed selector can be treated as fixed at an address. The protected step calculation involves no initial latent bits. By the [one-address inspection argument](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md#information-available-in-an-actual-printed-gate), a single intermediate inspection of an index or its products, final equality or flip sum can be simulated given at most the hit record at one vertex. For distinct indices, conditional on a hit there, its step is uniform and independent of all the other changed sites. Reverse the quantification carefully here. The location of this one wire is fixed for the moment calculation. An inspected internal polynomial value is frozen in that calculation. A secret lane still unobserved keeps the low index uniform. This yields either a constant, a random response to the one hit or a local function of the initial bit and hit. In averaging a stochastic local response, draw a truth table with its prescribed marginals independently of all input values, then read its entry. These choices are for the bound alone.

There is one conditioning issue if $W$ is inside the field polynomial for the initial bit $`x_i`$. Freeze that polynomial only. All other initial bits and the walk are independent of it. At that address take the worse of the two fixed values of $W$ in the conditional mean given $`x_i`$. The result depends on that bit alone. On averaging over $`x_i`$, choosing the worse value separately for its two states is a deterministic unary function, covered by item one. This prevents an illicit independence assertion between an intermediate and the final letter of its own polynomial.

## Local matrices

There are $`q\le6`$ incident active sites including those of $A$. We may ignore a constant $A$. Fix the passive bits in the following computation. At each outside Fourier character of weight $w$, let $g$ be the vector of Fourier coefficients of the ordinary endpoint sign indexed by the visible initial string. Set
```math
 (T_j)_{xy}=\mathbf 1_{\{|x+y|=j\}}\frac{\eta(x,y)+\eta(y,x)}{2}.
```
The contribution at this character, with a uniform visible string, is $`2^{-q}g^{\mathsf T}M(w)g`$ where
```math
             M(w)=C_0(w)I+\sum_{j=1}^q C_j(w)T_j .
```
Indeed a displacement exchanges visible strings, and a real quadratic form only uses the symmetric part. Here $`C_j(w)=K_{r-j}^{N-q}(w)/\binom Nr`$. The same $`T_j`$ apply at **all** outside characters. Across those characters, at each visible string the squared coefficients sum to one. Thus to each $`M(w)`$ one may add a common diagonal of trace zero at no cost. This freedom matters.

The following finite test is independent of $r$ and $N$. For each listed interaction there is a diagonal matrix $D$ with trace zero such that
```math
  (q+t^2+4-\mathrm{dist}(q+t,2\mathbb Z)^2)I+
             2tT_1+2T_2+D \succeq 0\qquad(t\in\mathbb R).    \qquad (3)
```
Use $`T_2=0`$ if $`q=1`$.

* For $`|t|\le q+1`$ it suffices to check $`t=1-q,3-q,\ldots,q+1`$. The matrix is affine on each interval between consecutive odd values of $`q+t`$. The omitted negative endpoint is obtained by conjugating the positive endpoint by $`(-1)^{|x|}`$. More generally this conjugation changes the sign of $t$.
* For $`t\ge q+1`$ the scalar coefficient above increases from its endpoint value by at least $`2(q+1)(t-q-1)`$. Use $`\|T_1\|\le q`$ by absolute row sums. This gives the entire remaining range and its reflection.
* At a checked integer let $H$ denote the matrix before $D$, so its diagonal is $`q+t^2+3`$. The [exact check](../experiments/second_differences_with_just_two_physical_positions.py) uses just three candidates for $D$, **one choice for all the weights**. First use zero. Next take the vector of row sums at $`t=1-q`$, negate it and add its original mean. Finally on three sites in the canonical order one may use the diagonal
```math
                       (-4,-1,-4,2,-4,2,-3,12).
```
This last choice is needed by this test for $`A=x_0x_1`$, $`B=x_0x_2`$ and $`W=D_B`$, $`D_A D_B`$ or $`D_A D_B(1+A(x)+B(x))`$. The least significant bit is vertex zero.

To reproduce (3), enumerate the two shapes of $A$ and all unordered pairs with repetition on at most four sites for the second item or six for the third. Use the lexicographically least joint incidence under all site permutations, ordering the two pairs of the third item freely. For a singleton second argument use all eight truth tables with zero constant, since complementation was absorbed. This gives 8, 42, 66, 47, 16 and 4 profiles respectively on one through six sites. Form the symmetric matrices at the indicated integers. After clearing the row-mean denominator, reject negative pivots, require zero rows at zero pivots and otherwise take the Schur complement scaled by the positive pivot. Common positive gcd factors can be removed. All 765 tests pass for the indicated choices. **74 fail before the diagonal adjustment.** Of 183 profiles, 158 use zero, 22 use the centered row sums and three use the displayed diagonal. This is an exact finite computational lemma.

## Using the diagonal simultaneously

We claim the following uniformly for every $w$.
```math
      M(w)+\frac{\delta\mu}{4}D\succeq
                  -\mu(1+\delta+O(\delta^{3/2}))I .            \qquad (4)
```
By the same conjugation as above take $`w\le(N-q)/2`$. Test on a unit vector. If its unadjusted value exceeds $`-\mu+(1+\|D\|)\delta\mu`$, there is nothing to show. Otherwise use [the local estimates (5) and (6)](where-the-best-two-position-cut-leaves-the-first-negative-interval.md#a-sparse-set-of-changes) with $L$ equal to that unadjusted quadratic form. The hypotheses hold because the scalar for each nonempty hit pattern is a signed translation of norm at most one. The estimates are uniform for this finite set of possible dimensions.

Write $a$ for the bounded scalar of that expansion and set $`t=2a-q`$. We have
```math
 \begin{aligned}
 C_0 &\ge -\mu+\frac{\delta\mu}{4}
       (q+t^2-\mathrm{dist}(q+t,2\mathbb Z)^2)-O(\delta^{3/2}\mu),\\[0pt]
 C_1 &= t\,\delta\mu/2+O(\delta^{3/2}\mu),\\[0pt]
 C_2 &= \delta\mu/2+O(\delta^{3/2}\mu),\\[0pt]
 C_j &= O(\delta^{3/2}\mu)\quad(j\ge3).
 \end{aligned}
```
Keep only indices present. Substituting (3) gives (4). On summing over characters, the added diagonal disappears by the per-string Parseval identity. This proves the required upper bound.

For the reverse inequality choose the ordinary minimizing weight on the outside sites and two special vertices. Keep both singleton signs positive and reverse the sign only on a double hit. This uses precisely the product of the first change control with the second diagonal, without the singleton terms of the OR. By the second-difference estimate at the ordinary minimum this improves its bias by $`\delta\mu+O(\delta^{3/2}\mu)`$. It works pointwise in the underlying displacement after permuting the sites. This proves (1).

## The signed transfer and a limitation of the argument

For completeness, apply [the two moments on the printed list](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md#allowing-the-chooser-to-see-the-formulas) as follows. The ordinary array and array-only corrections require only final letters. For a mixed correction with common input deterministic in the local endpoints the same is true. For one protected internal observation freeze its supplying polynomials as in the single-address argument. No other common argument has been selected. Conditional on this freeze, integrate the initial latent bits and use the unary enlargement. If the inspection is instead in an initial-bit polynomial, use the conditional minimum described above and apply the second moment bound to its dependence on that **one** final letter. The bound is independent of that polynomial's intermediate values. A source wire before the field computation is fixed in each comparison. This covers all positions without averaging a free diagonal separately at each outside frequency.

For $`N\le d`$, $`r=2k`$ and $`N/k\to\infty`$, the error $`2^{-\Omega(d)}`$ in the simultaneous upper bound and the sampling loss are both $`o(\delta^{3/2}\mu)`$ by the sparse lower bound. Hence (1) applies after the reader knows all the printed coefficients. The [actual-input transfer](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md#allowing-the-chooser-to-see-the-formulas) still charges an inverse polynomial improvement to verified search. The transfer does not assert time hardness on an individual instance.

There is a simple check on the need for the precise list. If new common inputs could give $`D_i+D_j`$, multiplying this bit by $`X_l`$ for a third vertex reverses two pair responses at once. On the outside minimizing mask it would improve the bias by $`2\delta\mu+O(\delta^{3/2}\mu)`$. One can see this directly from the second differences on three exposed sites. The common sum does not occur as a separate gate in the comparison bank.

[Signed gate replay](../experiments/the_common_gates_available_at_a_two_position_correction.py), `f55bb0cf0`, on the eight-site protected control classifies every name in the Gram and direction stage and its copies. All 6,880 such positions match on 16 settings under reordering and polarity changes, with 110,080 comparisons. The 24,264 ordered single and double hit comparisons also check (2) against the directed Boolean gates. Both this program and the rational matrix check `c4d50e277` passed from a clean signed archive. The asymptotic proof is handwritten. There is no general conclusion about corrections on other physical layouts or larger probe sets.

```sh
python3 -B experiments/second_differences_with_just_two_physical_positions.py
python3 -B experiments/the_common_gates_available_at_a_two_position_correction.py
```
