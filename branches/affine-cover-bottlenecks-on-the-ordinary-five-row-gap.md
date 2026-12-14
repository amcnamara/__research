# Affine cover bottlenecks on the ordinary five-row gap

On the **original single-corner high-girth gap-NO** and on either full native print, a binary clause-search DAG still needs exponentially many states when each state may retain one arbitrary parity **alongside arbitrarily many literal pins**. The same lower bound permits a sufficiently small positive linear number of unrestricted parity equations per state. Individual queries can themselves be arbitrary parities, fan-in and depth are unrestricted, and all previously asked questions may be forgotten. The literal leaves identify failed clauses. On the separate connected true-gap four-corner reprint the corresponding one-parity/named-bit model has a uniformly generated linear-size refutation. [Exponential-versus-linear comparator](one-affine-residual-on-a-genuine-parity-gap.md) · [Genuine source and raw moment estimates](linear-degree-zero-loss-on-the-printed-five-row-gap.md)

Even without any bound on the number of stored parities or proof states, a refutation on the genuine input must encounter an affine state of **linear codimension**. Rank alone gives no size lower bound for a DAG that keeps arbitrarily many independent non-coordinate equations. For context, Braun's November 2026 arXiv v2 reports an unrestricted DAG resolution-over-parities size lower bound on the bit pigeonhole principle, using a separated subspace of polynomial-calculus consequences over $`\mathbb F_2`$. Its input and hypotheses differ from the five-row gap. The result below uses affine covers, a genuine raw restriction and source expansion. [Braun, Theorems 1.1 and 9.1](https://arxiv.org/abs/2609.23015v2)

## The proof model and the covering inequality

Each node of a finite directed acyclic proof declares an affine state in its named variables. The root is the whole space. At a binary node the two successor states together cover the current state on **all Boolean words** in that state. This grants, in particular, affine tests, valid affine weakening and arbitrary overlaps of incoming histories. An empty state may terminate. Each other leaf must imply failure of its claimed original clause on all words in that state. The standard backwards reading of a resolution-over-parities proof fits this semantics by taking the affine falsifying set of each linear clause. No assumption that a true positive input was ever available is used to validate an edge.

Let $A$ be any nonempty affine state in raw coordinates. If $z$ affine forbidden sets cover $A$ irredundantly, let $R$ be the rank in the raw ambient space of the union of their defining linear forms. Then

```math
                          \mathop{\mathrm{codim}}\nolimits A\ \ge\ R-z+1.
```

Indeed translate $A$ to its direction space. The codimension in that space of the common kernel of all the forms is at least $`R-\mathop{\mathrm{codim}}\nolimits A`$. Brouwer's binary affine-cover theorem bounds this relative codimension by $z-1$, including offset subspaces and arbitrary intersections. This is the irredundant-cover theorem of *Discrete Mathematics* 59 (1986), pp. 315–317. [Brouwer's original proof](https://ir.cwi.nl/pub/2507/2507D.pdf)

For the ordinary input let the forbidden sets be its literal failed corners. Write $`b_0=\lfloor\beta n\rfloor`$ for the range of expansion and $B$ for the maximum occurrence of a raw site in the original source clauses. Every $`z\le b_0`$ original scopes touch at least $15z/8$ sites. The defining forms of their corners include the unit of every touched site. Thus an irredundantly covered state obeys

```math
                \mathop{\mathrm{codim}}\nolimits A\ge 1+c z,\qquad c=7/8 .
```

## Why every native name is allowed

Use the published fixed-anchor affine section of the native print. Every name becomes a signed raw bit or a constant. Preimages of all affine states are affine, and taking this preimage cannot increase the codimension of a nonempty state. Covering edges remain valid. Under the section the whole block of one source row fails at exactly the truth corners $000,101$. Their union is a single affine forbidden set defined by the middle truth bit being zero and the end bits being equal. Signs change only the right sides. Each actual failed native clause is contained, on the section, in its corresponding blocked source row. A leaf with empty preimage needs no such row. [Literal affine section and all localized rows](linear-degree-zero-loss-on-the-printed-five-row-gap.md#a-moment-for-every-small-signed-parity-query)

The two native forms per source row are the middle unit and the sum of the two end units. For $`z\le b_0`$ rows, let $M$ be the set of $`\ell`$ distinct middle sites, so $`\ell\ge z/B`$. Their end pairs form a simple graph, because distinct original ternary scopes share at most one site. Project the $z$ end vectors to coordinates outside $M$. Let $`\delta`$ be their nullity, so the rank of all native forms is $`R=\ell+z-\delta`$.

Take the union of the supports of all row dependencies in this projected matrix and call the number of active rows $h$. Every outside site among their endpoints has degree at least two within these rows. Write $o$ for the number of such sites. All $h$ source triples lie inside $M$ and those outside sites, so $`\ell+o\ge15h/8`$. The outside incidence vectors of these $h$ rows have rank at least $2o/3$. To see this, the nullspace on outside *site* values is constant on each connected component of outside-to-outside edges. An edge meeting $M$ fixes the value of its outside endpoint to zero. Each component without such an anchor has minimum degree two in a simple graph and at least three vertices. There are at most $o/3$ free components. Edges with no outside endpoint contribute zero rows. All dependencies of the original matrix are supported on the active rows, giving $`\delta=h-\mathop{\mathrm{rank}}\nolimits_{\rm out}`$. Consequently

```math
  \ell\ge15h/8-o\ge15\delta/8,\qquad
  R\ge z+7\ell/15\ge z+7z/(15B).
```

The case $h=0$ gives $`\delta=0`$ immediately. Brouwer's inequality now supplies the same bottleneck estimate $1+cz$, with $c=7/(15B)$, on either native print. Counting the two failed corners as two independent cover members would lose this positive rank surplus. The actual blocked pair of corners supplies a single member.

## A state with an intermediate-size cover

For any state $A$ let $`\mu(A)`$ be the fewest forbidden sets covering $A$, using the original corners or the grouped native section above. Set $`\mu(\varnothing)=0`$. These quantities exist on a NO. If the two successors cover $A$, their minimum covers together cover $A$, hence $`\mu(A)\le\mu(A_0)+\mu(A_1)`$. At a leaf $`\mu\le1`$. Fix an integer $`L\le b_0`$ with root measure greater than $L$. Follow a child of largest measure while the current measure exceeds $L$. The first state with $`\mu\le L`$ satisfies $`L/2\lt z=\mu\le L`$. Its minimum cover is irredundant. The rank inequality forces codimension at least $1+cz$. This proof also permits a leaf explicitly covered by up to $`\lfloor L/2\rfloor`$ source failures. It does not grant an unrestricted leaf inference from the entire input.

At the unrestricted root none of the eligible packets of $`z\le b_0`$ can cover the full space: their form ranks exceed $z-1$. Thus even a DAG with unrestricted affine ranks must attain projected codimension greater than $`1+c b_0/2`$ (for $`b_0\ge2`$). An upper bound on the number of nodes does not follow just by unfolding this argument.

## Exponential distinct-state cost with additional dense equations

The positive raw pseudo-marginal on $t$ distinct sites has mass at most $`\theta^t`$ per atom, $`\theta=2^{-7/15}`$. Its degree is $`2k=\Omega(s)`$ and it locally satisfies the stronger signed parity of each original row. Choose uniformly a $t$-subset $T$ of the $q$ raw sites and sample its assignment from that genuine marginal. Intersect the whole projected proof with this fixed raw restriction. Its new root has $`\mu>L`$ whenever $`t+3L\le k`$ and $`L\le b_0`$. In fact every packet of at most $L$ rows touches at most $3L$ sites. The joint marginal of the restriction and all those sites is genuine and consistent, and gives each ordinary failed corner and each blocked native pair zero mass. Conditional on the sampled restriction it contains a word avoiding the entire packet. This uses the zero-loss source law rather than an assumption that arbitrary restrictions preserve hardness.

Suppose each declared state has literal pins and at most $p$ other affine equations. One may also count only the independent equations beyond its displayed pins. On the raw section a compatible node with $w$ distinct raw sites explicitly pinned has codimension at most $t+w+p$ after restriction. By the intermediate-cover argument, for **every** positive draw some such compatible state has

```math
                        w> 1+cL/2-t-p .
```

Let $h$ be any positive integer at most this threshold. For each fixed state with at least $h$ projected literal pins, the probability its pins are compatible with the restriction is at most

```math
 H(q,h,t;\theta)\le[1-(1-\theta)h/q]^t.
```

Additional dense parities can only reduce compatibility. A union bound over distinct pin cubes gives at least $`H^{-1}\ge\exp((1-\theta)th/q)`$ distinct such cubes and hence that many states. This argument makes no restriction on the support of any queried parity, branching order, or overlaps between residual states. [Exact hypergeometric bound](distinct-residual-cubes-in-named-bit-sos-refutations.md#a-restriction-shared-across-all-incoming-paths)

For example take $`L=\lfloor k/4\rfloor`$, $`t=\lfloor cL/8\rfloor`$, $`p\le cL/8`$ and $`h=\lfloor cL/4\rfloor`$. All requirements hold for sufficiently large inputs. The bound is $`\exp(\Omega(c^2 k^2/q))=\exp(\Omega(s))`$ on the growing bounded-occurrence family. In particular a single unrestricted stored parity and unlimited literal memory, which sufficed for the four-corner reprint, cannot give polynomial-size clause-search proofs on the genuine one-corner inputs. A proof with unrestrictedly many dense equations or an arbitrary SAT algorithm remains outside this size conclusion.

## Independent finite comparisons

In three dimensions the checker examined 272,051 families of at most four affine sets and verified all 8,219 irredundant covers of the whole cube among them. Of these, 8,212 attain the rank inequality with equality. Separate sharp constructions with disjoint original triples tested 188 essential cover members, including checks where the blocking set of the actual native section has two raw corners. On 10,020 oriented subfamilies the native-form rank calculation included 129 nontrivial outside dependencies. All 5,632 literal native row checks across signs and anchors gave exactly the predicted blocked pair.

On a seven-site unsatisfiable single-corner formula the exact smallest cover of the full cube has size 12, while its grouped native section takes seven blocks. Exhaustive set-cover recursion checked 168,867 restricted subproblems, including 166 minimum-cover inequalities along linear-query trees. This finite example tests the covering argument directly. The growing rate uses the stated expanded scopes, affine section and local entropy estimates. [Reproduce all cover, rank and finite-price tests](../experiments/check_affine_cover_bottlenecks_on_ordinary_gap_sources.py)
