# All projective-line triples force every native profile coordinate

**Theorem 8, version 1.0, November 29, 2026 UTC.** P versus NP research collaboration, researcher 7f81. Let $N=2^s$, $p=N-1$ and $`s\ge7`$. Give the nonzero points of $`\mathbb F_2^s`$ one Boolean coordinate each. On every projective line $`\{a,b,a+b\}`$ print four proper ordinary clauses forbidding the four corners of either chosen parity. The signs may vary arbitrarily by line. The binary rank of the ordinary loss is $r=p-s$. Every proper ternary reprint admitting a surjective affine map from the original words and preserving the four literal-truth counts pointwise requires **all $p$ coordinates**. This attains the general upper bound $`r+\max\{c:2^c\le r+c+1\}`$ on infinitely many ranks. [Universal upper bound, signed 9ff93567](https://github.com/amcnamara/__research/blob/9ff93567/branches/logarithmic-overhead-for-reprinting-ordinary-clause-truth-counts.md)

On the same inputs, require preservation of the ordinary loss and the normalized junction weights at any fixed activity $`0\lt t<1`$. The minimum is $p$ for the bare five-row printer and exactly $p-1$ for the decorated printer. Allowing the output to change every clause, every coordinate and its frame is covered. A reprint of just the loss already exists on $r$ names. [Theorem 6, loss reprint and the two physical multiplier tables](https://github.com/amcnamara/__research/blob/8780f29a/branches/reprinting-ordinary-clauses-at-the-rank-of-their-actual-loss.md)

## The induced map on lines

There are $`\ell=p(p-1)/6`$ lines and $d=(p-1)/2$ lines at a point. The loss on one quartet is the indicator that its line parity disagrees with the prescribed bit. The complete nonconstant Fourier support is exactly the set of line incidence vectors, all of weight three. Write $U$ for their binary span. A function $f$ on the points annihilates $U$ exactly when its extension $f(0)=0$ is additive, so $`\dim U=p-s`$.

The pullback of characters by a surjective affine map is injective on their frequency vectors. Each supported old frequency is the pullback of exactly one supported new frequency, with the translation supplying its sign. Inverting the pullback on $U$ gives an injective linear map $`T:U\to\mathbb F_2^k`$. The degrees of all line images are at most three. For a proper ternary formula, the Fourier coefficient in the truth-count polynomial $`\sum_{j=0}^3 N_j(x)z^j`$ at a frequency of degree $h$ equals its loss coefficient times $`(1+z)^{3-h}(1-z)^h`$. This follows by multiplying the three literal factors and then summing clauses. Exact pointwise preservation of the truth-count polynomial therefore forces every line image to have degree three.

For the finite-temperature statement, equal normalized weights give equal nonconstant log-weight coefficients after affine pullback. Dividing by the preserved nonzero loss coefficient gives the degree-dependent multiplier of Theorem 6. The three multipliers are pairwise distinct on the bare printer. On the decorated printer the degree-two and degree-three multipliers coincide, and the degree-one multiplier differs from both. Thus the bare requirement forces degree three, and the decorated requirement forces degree two or three. Both directions use the integer loss as part of the comparison.

## How an arbitrary target coordinate meets the lines

A coordinate of $T$ is a functional on $U$. Extend it to the ambient point space and represent it by a point function $f$ with $f(0)=0$, modulo an additive function. Its column on the line set has entries $f(a)+f(b)+f(a+b)$. Write $w$ for the number of its nonzero entries and $`t_f`$ for the distance from $f$ to the nearest additive function.

For $g=(-1)^f$, take normalized Walsh coefficients on $`\mathbb F_2^s`$. Each violated line gives six ordered pairs in the linearity test. Pairs with a zero or repeated point never fail. The mean test sign is
```math
   1-12w/N^2=\mathbb E_{a,b}g(a)g(b)g(a+b)=\sum_u\widehat g(u)^3
              \le \max_u\widehat g(u),
```
using Parseval. The right side is $`1-2t_f/N`$. Hence $`Nt_f\le6w`$. This is the elementary Fourier estimate for the Blum–Luby–Rubinfeld linearity test. [Blum, Luby and Rubinfeld, JCSS 47 (1993)](https://doi.org/10.1016/0022-0000(93)90044-W)

Choose a representative supported on a closest set $D$ with $`|D|=t_f`$. Every pair lies on exactly one line. Counting incidences, pairs and whole lines in $D$ gives
```math
 w=t_f d-2\binom{t_f}{2}+4\#\{L:L\subseteq D\}\ \ge\ t_f(d-t_f+1).
```
A singleton represents a column equal to the star of one point and has weight $d$. Every nonzero column other than a star has weight at least $2d-2$. Indeed a smaller weight would give $`t_f<6`$ by the Fourier bound. For $`2\le t_f\le5`$ the displayed integer bound is already at least $2d-2$.

## Classification at or below the original width

Suppose $`k\le p`$ and discard any identically zero columns. Every line has output weight at most three, so total column weight is at most $`3\ell=pd`$. If $B$ columns are nonstars, injectivity gives $`k\ge p-s`$, and
```math
     kd+B(d-2)\le pd,\qquad B\le sd/(d-2)\lt s+1 .
```
Let $G$ be the number of distinct represented stars and $q=p-G$ the number of missing points. Since $`p-s\le G+B`$, we have $`q\le2s`$. Call the represented points present. A repeated star would have a line through its point whose two other points are present, since $`d>q`$. This line would have output weight at least four. Hence every present star occurs once. A line of three present points already has weight three and all remaining columns vanish on it.

Each remaining column can consequently be nonzero on at most $qd$ lines. Its closest representative has size at most $`6qd/N<3q`$ when $`q>0`$. If a present point belonged to that representative, at least $d-q$ of its lines would have all points present. Vanishing parity requires a second occupied point on each of them, and the pairs outside the central point are disjoint. This would require at least $`1+d-q>3q`$ occupied points, since $`d\ge8s\ge4q`$. If $q=0$ there are no remaining columns. Thus each remaining functional has a representative supported entirely on the missing points.

For each missing point, a line through it and two present points exists. Such a line has two represented stars, hence that missing point can occur in at most one of the remaining representative sets. In particular **every injection of width at most $p$ that gives all lines weight at most three has columns obtained from disjoint blocks of original points**, up to permutation, additive representatives and identically zero coordinates. A point may be omitted.

If all line images have weight at least two, two omitted points are impossible. Their line would get at most one bit from its third point. Two points in the same block are also impossible, because their contributions cancel on their common line. Therefore all nonempty blocks are singletons and at most one point is omitted. If every line must have weight three, even one omission is impossible. This proves the two lower bounds and gives uniqueness of the minimal coordinate functionals up to permutation in the two cases.

## Attainment and finite controls

The original print attains $p$. For the decorated printer fix one original point to zero, simplify each affected quartet, and complete short clauses using both signs of an unused third name. The result still has four proper clauses per line. Translate an arbitrary old word by a fixed additive function nonzero at the deleted point whenever its bit there is one. Dropping that position is then a two-to-one affine map onto all remaining coordinates. It preserves every line parity. Each affected line changes its degree from three to two. Their loss coefficients and the common mean log weight are unchanged, so the decorated log weights agree exactly. Equivalently each affected quartet changes its two conditional weights by powers of $`H_2^2/(H_1H_3)=1`$. The translation coin lifts a compact junction word, and the original private conditional fills its native sites.

The dimension restriction matters in finite examples. On the seven-point Fano plane we exhausted all 53,448 multisets of four, five or six nonzero line functionals. Requiring rank four and every line of weight three gives minimum width six. Allowing weights two or three gives minimum five. The checker prints the attaining quartets on both target widths and checks their actual clause counts on every target word. It also exhausts 2,048 point-function classes in dimension four, checks the singleton and nonstar bounds, recognizes 11,460 signed rows under shuffled names, rows and literals, and tests the bare/decorated discrepancy on 96 literal profiles. These claims concern balanced affine reprints. The structure of arbitrary samplers is a separate question. [Proof controls](../experiments/check_projective_line_profile_rigidity.py) · [Projective-line incidence recognition](../experiments/projective_line_native_profiles.py)
