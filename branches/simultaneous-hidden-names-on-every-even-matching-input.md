# Simultaneous hidden names on every even matching input

Let $n$ original bits $x$ and $m$ extra bits $y$ satisfy a list of local tests on at most $r$ bits each. **For every** $x$, including words that violate old equations, these tests must specify exactly one $`y=F(x)`$. Count all helpers in $y$. Take a cover of the original cube by affine subspaces of codimension at most $c$ on each of which the entire vector $F$ is affine. Work over $`\mathbb F_2`$.

The [ordered argument](how-much-a-joint-affine-cover-costs-in-a-reused-binary-proof.md) gives a linear additive cost for binary gate lists. For simultaneous definitions I get these sufficient costs for lifting a proof back to the original variables.

- For any such function and any width, $`t\le 2c^2+5c`$.
- At width $r$ one may take $`t\le rc+(r-1)h`$ if $h$ guessed names suffice to compute all remaining names by bounded fan-in gates as specified below. Taking $`h=m`$ is always legal.
- Independently of $m$ and $h$, if one chart meets all pieces, $`t\le(r+1)c`$. The meeting condition only needs to hold on a subcover. At width two alone $`t=0`$.

Here $t$ bounds the degree of weights for affine substitution. The same weights must work on every reused proof line. If an extended **formal** binary polynomial calculus proof of an old target has degree $d$, the old degree is at most $`\max(2,d+t)`$ by [one common weight](how-much-a-joint-affine-cover-costs-in-a-reused-binary-proof.md#one-weight-per-copy-of-the-proof). Projected disjoint affine pieces suffice. They need not come from one decision tree on the old names.

On the [even matching graphs](why-an-even-matching-graph-can-require-exponential-binary-proofs.md) with $N$ vertices this preserves linear degree for $`c=o(\sqrt N)`$ without an order, or for $`c+h=o(N)`$ at fixed width, or for $`c=o(N)`$ with a meeting chart at fixed width. The first condition uses neither an order nor any incidence assumption on the cover. The size conversion still charges them all. For bounded input degree and a linear degree lower bound the [size theorem](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf) yields $`\exp(\Omega(N^2/(N+m)))`$. I have no general linear bound in $c$ alone for fixed width at least three. The quadratic obstruction below requires growing width.

## Fixed width and a guess set

A guess set consists of $h$ actual hidden bits. From these and the original bits, compute the others by an ordered list of functions of at most $r$ earlier bits, correct on the unique graph. Affine operations may use any fan-in. All intermediate nonlinear values in this list must be among the covered names. Test every original local condition afterwards. Any successful guess is forced. No uniqueness on a restricted set of old inputs suffices.

Work on the $`n+h`$ free coordinates before checking a guess. The graph of the guessed bits above each old cell is affine of dimension at least $`n-c`$, hence codimension at most $`h+c`$. Recursively restrict the free coordinates to affine spaces. Keep every intersecting graph cell. On an empty branch one can simply discard the branch, so this is an existence proof.

At a first nonaffine computed bit, its at most $r$ arguments are affine. Ask all their independent slopes. Every surviving graph cell has strictly smaller image on these arguments than the current space does. Otherwise the output, affine on the graph cell and constant on each fiber of the arguments, factors there through an affine function of all attainable arguments. This contradicts the choice of this bit. Once all names are affine, do the same for a local test having a possible violation. A surviving graph cell must avoid that argument pattern.

In either step, if the query has rank $s$ and its restriction to a surviving piece has rank $`s'`$, the relative codimension of that piece drops by $`s-s'\ge1`$. Thus every accepting leaf costs at most $`r(h+c)`$ independent questions. All words in the leaf satisfy the simultaneous tests. Projection to old coordinates is injective and the projections of distinct leaves are disjoint, both by uniqueness. The projected codimension is the question count **minus** $h$, since the dimension of the leaf is unchanged. This proves the second bound.

## Fixed width with a common intersection test

Suppose one affine subspace $A$ of codimension at most $c$ on which $F$ is affine intersects each covering cell $T$. There need be no point common to the cells. Extend the restriction on $A$ to an ambient affine vector $L$. Query the normals of $A$. Within each answer slice, $`F+L`$ is constant on its intersection with each $T$. Indeed, $`F+L`$ is affine on $T$ and zero on $`A\cap T`$, whose direction is the intersection of the two direction spaces. This is precisely the direction of any nonempty parallel slice of $T$.

In a slice try each vector offset $u$ and substitute $`L+u`$ into the tests. Accepting inputs for this offset are covered by the sliced cells bearing that value, of relative codimension at most $c$. At any possible violation ask the at most $r$ independent slopes of that local test, dropping codimension as above. This costs at most $`rc`$ further queries on successful leaves. Different offsets cannot succeed at the same input. This proves the third bound, with no claim that the list of offsets is short.

At width two, every local Boolean relation is closed under coordinatewise majority of three tuples. In at most two coordinates the majority tuple is among the three inputs. Therefore uniqueness makes every coordinate of $F$ preserve majority. For two inputs with the same value of that bit, every point of the smallest coordinate subcube joining them is a majority with a suitable third word. The two fibers are each closed under coordinate mixing and hence subcubes when nonempty. Two nonempty complementary subcubes fix opposite values of a single coordinate. Every output is thus constant, an input, or its complement.

## A bound independent of the number of names

For comparison, [O'Donnell, Sun, Tan, Wright and Zhao, Theorem 1](https://www.cs.cmu.edu/~odonnell/papers/pdt-composition.pdf#page=2) report a scalar parity decision bound with a Fourier sparsity factor. The stronger applicable scalar comparator is [Zhang and Shi, Theorem 1.1](https://doi.org/10.1016/j.tcs.2010.03.027). It bounds depth by the product of the two one-sided parity certificate complexities. Fixing one more bit on a cell gives a constant certificate for any chosen output, hence scalar depth at most $`(c+1)^2`$. Computing the whole list one output at a time could pay for $m$ outputs. Here one witness decreases the remaining budget on **all** cells simultaneously.

In a current affine space with remaining relative codimension bound $k$, stop if $F$ is affine. Otherwise choose one coordinate $f$ and four points $`a,b,c',d'`$ with

```math
d'=a+b+c',\qquad f(a)+f(b)+f(c')+f(d')=1.
```

Such a witness exists since preservation of all triple sums is affinity. For each point choose a covering cell containing it and extend the local affine expression for $f$ to the current space. Ask all four sets of cell normals. Also ask the differences of each of the first three slopes with the last slope. Use an independent basis, of size at most $`4k+3`$. Write $K$ for the kernel.

Suppose a covering cell $S$ attained every query answer. Pick three **separate** displacements in $K$ taking $`a,b,c'`$ into $S$. Their sum takes $`d'`$ there too. Each displaced point also stays in its own witness cell. On $K$ all four local slopes agree, so the changes sum to zero. The translated quadruple is still odd, impossible on $S$. This proves rank loss on each surviving cell. Summing over $`k=c,\ldots,1`$ yields $`2c^2+5c`$.

The [Lean check](../lean/TranslatingAHiddenParallelogram.lean) proves this contradiction from the kernel, slope and affinity hypotheses. An earlier common-translation attempt assumed more than surjectivity. For $`f(a,b,z)=a(b+z)`$ use the square with $`z=0`$ and its four fibers fixing $a$ and $b$. The plane $`z=b`$ gives every answer to those two questions, and $f$ is zero there. No common translate of the square lies there. The additional slope tests see $z$.

## Why a row of growing width changes the answer

Take $b$ rows of $b$ old bits. A running flag after row $j$ says whether any row so far is all ones. Optionally give only $b$ simultaneous hidden names $`z_j`$ by replacing the flags throughout by

```math
p_j=z_j+z_{j+1}+z_{j+2}
```

with indices modulo $b$. When $`3\nmid b`$ this is invertible. A vector in the kernel is period three by subtraction and hence constant, then zero. The local conditions set each flag to the OR of its predecessor and the conjunction of its row, starting at zero. Consecutive triples share two names, so each test uses at most $`b+4`$ bits. Written as polynomial equations they use the row product multiplied by one plus the preceding flag, together with the two flags.

Certify the first complete row by fixing that row and one zero in every earlier row. If there is none, fix one zero in each row. All names are constant on these subcubes at codimension at most $`2b-1`$. The last flag has degree $`b^2`$ since its polynomial is one plus the product of one plus each row product. Any parity weighting by affine sections recovering every output must therefore cost at least $`b^2-1`$. This is a quadratic obstruction for the weight method. It says nothing by itself about the optimum proof degree.

**What happens on rewriting this test at fixed width?** If the same final flag is still an affine readout, any additional hidden names and any guess set satisfy

```math
rc+(r-1)h\ge b^2-1.
```

For example, a direct expansion uses $`b(b-1)`$ binary row products and $`b-1`$ OR gates after the first flag. One may retain the $b$ encoded bits with $b$ pair-sum helpers and affine checks on each flag. Even guessing every encoded bit then costs only $`h=b`$, so the new joint codimension must grow quadratically. Using the stronger ordered binary result on the row products and ORs alone also gives this conclusion. Every added name matters.

Even unlimited hidden names cannot preserve the displayed all-false charts at width $`r\lt b`$. All subcubes fixing a zero in every row contain the origin. If the entire extension were affine on each, it would coincide there with one common affine map given by its values at zero and the coordinate units. In particular this holds on the Hamming ball of radius $r$. Any violating test after that substitution would also fail on the ball. Its at most $r$ affine arguments attain every possible value using at most $r$ pivot columns. Hence the substitution must work everywhere, contradicting uniqueness and the last flag's degree. Other charts and unboundedly many guesses remain possible.

## Cyclic width-three check on the actual edge bits

[Executable test](../experiments/unique_cyclic_names_on_every_twin_matching_input.py). In each of $s$ systems use $`2b+1`$ hidden pairs $`Y_j`$ indexed from zero. Write $`R(p,q)=(q,p+q)`$, so $`R^3=I`$ and $`I+R=R^2`$. With independent old edge pairs $`V_j`$ and $b$ common old selector edges, impose

```math
Y_j=M_jY_{j+1}+V_j
```

cyclically. The first $b$ matrices are $`R^{x_i}`$ in order of the selectors, the next $b$ are their inverses in reverse order, and the last is $R$. The product is $R$. Every old word has exactly one lift since $`I+R`$ is invertible and the remaining states follow backwards. The coefficient of $`V_b`$ in $`Y_0`$ is $`(I+R)^{-1}\prod_i(I+x_i(R+I))`$, so the top selector coefficient is invertible. A state has degree $`b+1`$, charging at least $b$ for affine weights. Fixing the $b$ shared selectors suffices exactly, beating the general bound.

For each variable step form $`p+q`$ of the successor, two products of the control with the two components of $`(M_j(1)+I)(p,q)`$, and two sums with $p$ and $q$. Add the respective old data bits to define the state pair. The final step uses one sum helper. Thus there are $`4b+2`$ state bits and $`10b+1`$ helpers per system. Guessing the first pair in each system suffices. All equations involve at most three names.

Using $`s=b`$ on each doubled graph and its repaired sibling, elimination keeps every old data bit symbolic at every selector word.

| Vertices | Old edge inputs | Selectors | Extra names | Full rank | With the last rotation removed |
|---|---|---|---|---|---|
| 78 | 167 or 168 | 4 | 236 | 236 | 228 |
| 254 | 549 or 550 | 6 | 522 | 522 | 510 |

In the altered test the residual equations on old data have full row rank $`2s`$. Some words have no lift and others have several. The original exact indicators fail at two vertices of the chosen old word and nowhere after the single-edge repair. The proof lower bound applies to the growing hard graph family. The two graphs here check equations and counts.

The same run checks all 65,536 maps of three bits to two against all their pair projections, retaining 64 at width two. For four rows it checks every old word and 341 overlapping subcubes, with 14,911 positive rows of the truth table. These are proof-system controls. No ordinary decision separation follows.
