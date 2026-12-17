# What a polynomial fingerprint of the clause errors reveals at a proposed address

**Test for the genuine pair.** The reduction knows its own generator and can query a score at a proposed measured address. I tried to use the exact distribution of compressed clause errors. The obvious consecutive powers give **no information from the clauses**, even with many evaluation points together. Two carefully chosen signed counts behave very differently. On one reduced signed print each count separately has zero address correlation, while the product predicts every bit and gives true separation one against $`9/16`$ on fresh addresses. There is a specific reason for this success. For any prescribed product, the inverse-polynomial gap criterion reduces to finding the old word on a polynomial-size affine list computable from the product alone.

This leaves open selecting the masks on arbitrary old sources, or aggregating the counts in a more general way. All tests here have access to generator data as in the [signed address comparison](recovering-the-old-word-from-shifted-address-pairs.md#check-of-the-receiving-comparison). They do not require that a cut chooser recover hidden names from shuffled clauses.

## An exact counting attempt

Write $y$ for an assignment to the $n$ old variables. Let $`a_j,b_j,c_j`$ be the **false** indicators of the three literals of clause $j$, numbering clauses from zero. Introduce one virtual bit $`w_j`$ per clause and residuals

```math
 H_{2j}=w_j+a_j b_j,\qquad H_{2j+1}=w_j c_j.
```

All residuals vanish precisely at the unique lifts of satisfying assignments. Use binary field arithmetic. At a proposed measured address $z$ count assignments $`(y,w)`$ with $`Q(1,y)=z`$ and with specified values of $r$ linear combinations of the residuals. This is polynomial for $`r=O(\log n)`$. Eliminate the address restrictions and enumerate the $`2^r`$ output characters. Each term is a signed sum of a Boolean quadratic, computable exactly by binary elimination as below. This is a test on every original clause, allowing cancellation across the clauses.

One motivation was list recovery. In a polynomial encoding of the literal values at clause roots, a product vanishing there has the known root polynomial as a divisor. At each other point its quotient is then determined by just the literal evaluations. This offers a short list of possible tuples relative to a larger alphabet. But [the December 14 construction, version 1, Theorem 1.1](https://arxiv.org/pdf/2612.22665v1#page=4) selects a particular code and its time constant depends on the input list size. It does not decode an arbitrary such quotient code. There is a direct problem even with the combinatorial guarantee for arbitrary lists.

Take a bit $g$, force it to zero by a pin on two fixed padding variables with every polarization, and force every other free bit to zero when $`g=0`$ by similarly padded implications. Pin the padding bits independently with full padding. At $`g=1`$ with both padding bits fixed correctly, exponentially many assignments violate exactly the same one pin clause. This is a proper ternary instance with a unique solution. Interpolate each of the three false literal columns on distinct field points, multiply the interpolants and divide by the polynomial vanishing simply at those points. The remainder records precisely the clause violations. All those wrong words have the **same** remainder. Their quotient and three literal evaluations at any other point therefore belong to one list of size at most $`q^3`$ over a field of size $q$, by subtracting this common remainder before dividing. The words remain distinct when one evaluates the literal polynomials at enough other points, since every bit occurs. For polynomial $q$ this defeats small worst-case output lists. Even multiplying violations at their roots by assignment-dependent scalars in a fixed or polylogarithmic number of such tables leaves exponentially many wrong words with the same remainders by pigeonholing the scalars at the single bad clause.

## Injecting the whole assignment

A way around that *particular* collision is to use

```math
 D_{y,w}(T)=\left(1+\sum_{i=1}^n y_i T^i\right)
                  \sum_{j\ge0} H_j(y,w) T^{Nj}
```

with $N$ the next power of two strictly above $n$. Every nonzero polynomial determines its full argument. The nonzero blocks of length $N$ record $y$ verbatim and the odd and even block indicators record the residuals, from which all $w$ follow. Evaluation at a uniform field element has at most degree divided by field size probability of zero on each wrong argument. Field size can be an arbitrarily large polynomial. With $`O(\log n)`$ total binary evaluation bits one can count the fibers by also guessing the assignment factors and imposing their linear equations before the quadratic sums.

The following obstruction survives injectivity. Fix **any** points $u$ distinct from zero and one in binary extension fields. Keep one representative per binary conjugacy class and let $r$ be the sum of their degrees over the binary field. For every fixed $y$, as $w$ varies uniformly, the joint vector

```math
                   \left(\sum_i H_i(y,w)\, u^{Ni}\right)_u
```

is exactly uniform on the product of the generated fields if there are at least $`r(r+1)/2`$ clauses. Conjugate repeats read the corresponding powers. Consequently the histogram of $D$ over $w$ at fixed $y$ is obtained by zeroing just the components where the assignment factor vanishes. There is no dependence on the clauses. This holds simultaneously on all address cells, and for arbitrary order and orientation of the intact clause blocks. Even a panel chosen after reading the address rows is covered at its particular points. The conclusion concerns these counts. It does not erase clause information used elsewhere by the chooser.

To prove it put $`s=(u^N)_u`$. The component elements have the same respective minimal polynomials as $u$. Hence $`1,s,\ldots,s^{r-1}`$ span the product over the binary field by the coprime remainder theorem. Multiplication by $s$ has odd order. If the columns for $w$ failed to span there would be a nonzero linear functional $l$ on this product with

```math
 \alpha_i=l(s^i),\qquad
 \alpha_{2j}+c_j\alpha_{2j+1}=0
 \quad\text{for every clause }j.
```

Thus $`\alpha_{2j}(1+\alpha_{2j+1})=0`$ there. On $r$ binary coordinates the functions of degree at most two vanishing at the origin have dimension $`r+\binom r2`$. Substituting multiplication by $`s^2`$ acts linearly on them. Apply Cayley–Hamilton to that action on $`v\mapsto l(v)(1+l(sv))`$ evaluated at one. The first $`r(r+1)/2`$ zeros propagate to every $j$. The even powers traverse the entire orbit since the order is odd. This gives $`\alpha_i=1\Rightarrow\alpha_{i+1}=1`$ everywhere. A cyclic sequence with that property is constant. Then $`l((1+s)s^i)=0`$ for all $i$, impossible since $`1+s`$ is invertible and the powers span.

In particular an injective polynomial description followed by exact small fingerprints can lose all the relevant information. Each individual wrong polynomial is rarely zero, yet each cell is filled by the same number of wrong and right lifts **in total**, for the unmultiplied panel.

## Reusing a virtual product

Group clauses with the same first two false literals. Use one $w$ per group, one row $`w+ab`$ and up to $k$ rows $`wc_i`$. A run of groups of common block length equal to a power of two above $k$, using zero padding, again forces uniformity at a single primitive point of degree $`r\gt k`$ once the run has length

```math
                          \sum_{j=1}^{k+1}\binom rj.
```

Indeed a missing functional makes $`l(v)\prod_{i=1}^k (1+l(s^i v))`$ vanish on the initial block orbit, using the corresponding initial power to account for the run offset. The same recurrence now gives vanishing on the whole multiplicative group. But $`l,l(s\,\cdot),\ldots,l(s^k\,\cdot)`$ are independent since any nonzero polynomial of degree below $r$ acts invertibly. The pattern one followed by $k$ zeros occurs. This proof needs the orbit covering that pattern. In degree four at a nonprimitive point of order five the two-tail comparison can fail, as checked below.

## When a signed count predicts the real bit

Here is the escape test I used. Move the constant of one measured row outside the score and write $P$ for its other coefficients, uniform in $`\mathbb F_2^n`$. Freeze the remaining rows and data. A proposed address bit with this constant stripped is $b$. Score it by $`(-1)^b f(P)`$, $`|f|\le1`$. The signed difference from a fresh bit is $`\mathbb E_P(-1)^{P\cdot x}f(P)`$. This operation only uses a proposed address. It [suffices for verified search](recovering-the-old-word-from-shifted-address-pairs.md#opposite-signals-on-observable-labels) if the difference has inverse-polynomial magnitude on enough freezes.

For a fixed character $`\beta`$ on the residuals let

```math
 G_\beta(P)=2^{-\# w}\sum_{y,w}(-1)^{P\cdot y+\beta\cdot H(y,w)}
           =\sum_{y\in A_\beta}(-1)^{P\cdot y+h_\beta(y)}.
```

Here $`\# w`$ is the number of auxiliary bits. Summing each $w$ imposes the vanishing of its coefficient, an affine restriction on $y$. The residual phase $`h_\beta`$ is quadratic on their intersection $`A_\beta`$. Extra fixed affine restrictions on $y$ can be included. If the dimension is $d$ and the polar rank on the directions is $p$, use $`f_\beta=2^{-d+p/2}G_\beta`$, or zero for an empty set. Its signed difference at the true word is

```math
                   2^{-d+p/2}{\bf1}_{x\in A_\beta}.
```

This uses $`h_\beta(x)=0`$ when admitted, since the true assignment has an extension with all residuals zero. Thus any single prescribed sign with difference at least $`\delta`$ already puts $x$ on a computable affine list of at most $`\delta^{-2}`$ words.

**Products.** The same list bound, now on a different space, holds for a product of polynomially many normalized counts chosen independently of $P$. More generally allow any fixed affine family of restrictions on the summation bits, with right sides affine in $P$, and a fixed quadratic phase on the joint bits including $P$. Normalize by the nonzero magnitude if it exists.

The [quadratic spectrum calculation, Proposition 55 and Theorem 10](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=194) applies to each sum. In detail, eliminate its linear equations. This leaves affine consistency conditions on $P$ and the summation variables parameterized by a particular affine function of $P$ plus a fixed nullspace. Bring the quadratic part in free variables to disjoint products by binary elimination, isolating one nonzero polar pair and taking its perpendicular complement repeatedly. Each radical variable forces its affine coefficient in $P$ to vanish and gives a factor two. Each pair gives

```math
           \sum_{a,b}(-1)^{ab+a u+b v}=2(-1)^{uv}
```

for affine $u,v$ in $P$. A normalized count is therefore the indicator of an affine set times a quadratic sign on $P$. The product has the same form after intersection and adding phases. If the final set has codimension $d'$ and the polar rank of the sign there is $p'$, the very same summation with $`P\cdot x`$ added gives an affine set of possible frequencies $x$ and magnitude $`2^{-d'-p'/2}`$ on it. Its cardinality is $`2^{d'+p'}`$ by the squared Fourier norm $`2^{-d'}`$. In particular if the magnitude reaches $`\delta`$, the set has at most $`\delta^{-2}`$ elements. All its defining equations have just been computed. This gives a direct decoder by enumeration and verification.

An explicit polynomial sum of products with total absolute coefficient weight $W$ and gap $`\delta`$ needs only the union of lists at threshold $`\delta/W`$. The same applies to an adaptive decision tree of depth $`O(\log n)`$ whose branching information about $P$ comes solely from normalized counts. Enumerate the three outcomes $`0,1,-1`$ at each node. The branch indicators on $`a\in\{0,1,-1\}`$ are $`1-a^2,(a^2+a)/2,(a^2-a)/2`$. Expanding paths has polynomial length and weight. This argument gives no such guarantee for arbitrary inspection of $P$, or for arbitrary postprocessing of a polynomial-size panel of signs.

For the [masked reprint](../experiments/choosing_one_masked_site_on_the_genuine_power_address.py) at `e4187a5b0`, one application is to enumerate the three mask bits and eliminate all accumulator wires. With the original unmasked word as variable, each of the three resulting row equations, including the single varied measurement, is affine in the word except for a joint quadratic term $`P\cdot y`$. In a Fourier expansion of that equation the term is a quadratic phase. Quadratic tests fixed on the masked payload, masks, OR variables and extra summation bits before the terminal restrictions therefore fit this calculation when the OR variables are kept as independent summation bits and their tests enter as fixed quadratic phases. This does not allow arbitrary nonlinear use of the accumulator prefixes after examining the varied coefficients.

## Two losing signs together

Take an even number of bits $u$, and a guard $g$ fixed at zero by the old formula. Let $`q(u)=\sum_{i}u_{2i-1}u_{2i}`$. For each pair include two redundant clauses whose false predicates are the two pair products from $`q(u)`$ and $`q(u+t)`$, each times $g$. In this control the old solution is $`(t,0)`$. Take both residual bits for each unshifted clause as the first mask and both for each shifted clause as the second. Summing the virtual bits requires $`g=1`$ in both cases, so each individual correlation is zero. Yet translation by $t$ in the second sum gives

```math
                      f_1(P) f_2(P)=(-1)^{P\cdot(t,0)}
```

because both signs have magnitude one everywhere. Fixed extra coordinates can be restricted identically in the two sums when their true value is zero. Thus the product test succeeds even though neither affine set used for summation contains the true word. The final computed list is a singleton.

[Exact replay](../experiments/signed_counts_of_clause_syndromes_at_the_address.py), `45b15c9a6`, uses four old bits with first and last equal to one and both interior bits zero. The second is the guard, and a third redundant clause restricts the remaining bit in both sums. All sixteen challenge rows give individual correlations zero and product correlation one. The separate fingerprint test on all nineteen clauses gives exactly 16,384 lifts in **each** of 32 joint cells for **each** old assignment. At the degree-four point $`s=T^3`$ modulo $`T^4+T+1`$, the two-tail orbit test has annihilator 7 and rank three. At the primitive point $T$ it has no annihilator.

On the reduced signed print the generator adds the three redundant clauses, uses the product at each public measurement row sum and restores the constant. This predicts address 25. It chooses uniformly among the 128 parities of the eight named array loops separating the predicted change. Both true words pass all 4,614,870 clauses on 1,110,940 names. Actual separation is one. The eight different root changes each occur at four of the 32 possible addresses. Orthogonality gives separation one half at every other change and fresh mean $`9/16`$. The chosen clauses encode the shift in this control. There is no evidence here that an arbitrary source offers such a pair.

```sh
python3 -B experiments/signed_counts_of_clause_syndromes_at_the_address.py
```
