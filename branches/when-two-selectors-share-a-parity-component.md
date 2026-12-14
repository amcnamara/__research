# When two selectors share a parity component

December 14, 2026. Family 947. In the [hidden activation problem](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision), allowing two shared positions in each endpoint component already breaks independent copying. With the measured rank loss $h$ defined below and hidden Horn deletion budget $k$, [this receiver](../experiments/coupled_parity_selectors_on_an_activated_cubic_list.py) tests existence and returns an original zero on YES in time

```math
 8^{k+3h}\mathop{\mathrm{poly}}\nolimits(L)
```

for input length $L$. It can have unboundedly many interacting pairs. The loss can vanish even with arbitrarily long chains of forced choices and unbounded [projected rank excess](the-hidden-horn-budget-after-merging-affine-copies.md#statement). Conversely at $k=2$ the rank cover used here can itself cost $2m+1$ for arbitrary $m$, even with both values possible at every site. This last example concerns a particular compression. The original equations retain a simple affine relation lost by that compression.

## Input and comparisons

Take the [ordered readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md) from one promised public quadratic system. As in the [two-sign test](choosing-between-two-parity-graphs-without-finding-the-hidden-basis.md#entrance-and-comparison), require a reading in which every active scope in the maximal list $H$ has exactly two corners agreeing at just the selector position. They give the equation

```math
 G_{i,s}(p)=[x_i=s]p,\qquad p=y_u+y_v+c,\qquad G_{i,s}(p)=0.
```

Bits are in $`\mathbb F_2`$. The selector and endpoint occurrences at a common position must take the same value. First treat these roles as independently labelled to compute spans. The endpoint graph has edges $uv$ from the equations. Require at most two selector positions per component. Check this condition on the full graph for the budget guarantee.

In that same reading assume some hidden generating list $`F\subseteq H`$ has an orientation $z$ after deleting at most $k$ positions. In every forbidden corner at most one undeleted position agrees with $z$. No input gives $F$, the deletion or the orientation. Grant the earlier [cryptographic comparison](recovering-the-activated-cubic-system-from-one-hidden-map.md#comparison-before-using-the-affine-data), the [obstruction to recovering a basis](the-hidden-horn-budget-after-merging-affine-copies.md#a-parameter-preserving-obstruction-to-finding-a-basis-first), and the sign-space and rank cover arguments in the two-sign test. Gaspers et al., [JCSS 2017, Theorem 10](https://eprints.whiterose.ac.uk/id/eprint/130762/8/1-s2.0-S0022000016301039-main.pdf#page=14), cover the stated search for a strong backdoor into a tractable polymorphism class on supplied relations. The independent disjoint triples in the growing example already cost unboundedly many positions for a strong affine backdoor on the links.

I also checked conditional parity, XOR-clause propagation and DPLL(XOR). Grant ordinary parity path inference and the cut explanation for XOR unit derivations of Laitinen, Junttila and Niemelä, [SAT 2012, Theorem 1 in the version with proofs](https://users.ics.aalto.fi/tjunttil/publications/LaitinenJunttilaNiemela_SAT2012_proofs.pdf#page=8). We need a complete rule for which edges may be activated in the presence of a hidden generator bound. The propagation rule below relies on a whole default arm being true in **every** compatible completion. The search left novelty open.

## Measuring the cost before choosing signs

Let $`Q^+`$ be the span of the gated pair equations with roles independent, and $Q$ their span after identification, using multilinear polynomials. Compute

```math
 h=\dim Q^+ -\dim Q.
```

The identified pair sums on scopes where $F$ contains both corners generate $Q$. This follows by comparing the private top cubic monomial of each scope. Their split counterparts span at least $`\dim Q`$ since identification is linear on functions. Add at most $h$ measured pairs to complete the split span. Enlarge the deleted set $B$ by all three positions of each added pair. Now $`|B|\le k+3h`$. We use this argument only for existence.

For each selector and sign take the endpoint span $`U_{i,s}`$ over all measured links and $`V_{i,s}`$ over the completed collection. With constants retained, the [two-evaluation argument](choosing-between-two-parity-graphs-without-finding-the-hidden-basis.md#the-sign-information-that-survives-cancellation) gives

```math
\begin{aligned}
 A &= \sum_i(U_{i,0}\cap U_{i,1})=\sum_i(V_{i,0}\cap V_{i,1}),\\[0pt]
 U_{i,s}+A &= V_{i,s}+A.
\end{aligned}
```

Every complete choice of arms implies $A$. Reject if $`1\in A`$. Replace an arm with the single equation $1=0$ if its span plus $A$ contains one. Such an arm is impossible. Reject if both arms of some selector are impossible. Recompute components from the surviving edges. The receiver may also succeed when this smaller graph alone has at most two shared positions per component.

Call a component of the **original** endpoint graph clean if disjoint from $B$. Every surviving edge in a clean component $C$ agrees with $z$. To see this, every completed pair there agrees even before impossible arms are removed. Otherwise one of its corners matches both undeleted endpoints. Project an affine form onto $C$ by retaining its linear part on $C$ and choosing its constant to vanish at $z$. On any sum of completed edges this projection keeps exactly the sum of the edges in $C$. It thus preserves each $`V_{i,s}`$, their intersections, $A$ and $`V_{i,s}+A`$. For a measured edge inside $C$ the difference from its projection is a constant in $`U_{i,s}+A`$. The only possible one is zero for a surviving arm.

## The cover and the word

On the surviving graph each component with two selector positions gives a group of two. All other selectors are singletons. A pair can take as defaults either of the two relative-compatible settings obtained from a potential satisfying every surviving edge in its component. If no such potential exists the pair must be skipped. A singleton has either default. Charge one per skipped group and the joint rank of all default endpoint equations modulo $A$ and the constant one. Skipped groups have no default obligations.

There is a cover of cost at most $`|B|`$.

- In a clean original component, the hidden orientation supplies admissible defaults. In each remaining original component skip its paired group if present. Skip any singleton in $B$. Use $z$ on all remaining selectors.
- For each unskipped selector the equations on its default arm are covered modulo $A$ and constants by completed edges wholly in $B$. Indeed if the arm was removed the only equation is the constant one. Otherwise use $`U_{i,s}+A=V_{i,s}+A`$. A completed edge there with even one undeleted endpoint would have a forbidden corner matching both that endpoint and the selector.
- Within an original component containing $b$ deletions these edges have rank at most $b-1$ modulo constants by even weight. This pays for one skipped group. If two groups are skipped there, both are deleted singletons in different surviving components, possibly isolates. The counted edges are all surviving edges, hence have rank at most $b-2$ by separate even weight. Deleted selectors outside the original endpoint graph pay for themselves.

For a supplied budget $j$, keep the current paid span and skipped groups. If some group has no default covered by this span, branch on skipping it or buying one uncovered equation for each possible default, a separate child per option. At least one child preserves any witnessing cover extending the current choices. This costs $`3^j`$ times a polynomial. At a successful leaf fix one covered default per unskipped group.

Guess the values of all bought forms and the selector values of all skipped groups. Additionally guess the selectors in every surviving endpoint component containing a bought edge. These last guesses cost at most two bits per bought form. There are at most $`3j`$ guessed bits, so the implementation uses at most $`8^j`$ trials on this one leaf. Set $j=k+3h$ for the promised bound.

For each remaining selector, evaluate its default arm using $A$ and the guesses. If any equation fails mark the selector as forced away from default. Keep all other unfixed selectors at default for now. Form the graph of the equations on the currently selected arms and the guessed edge values. Reject the branch on a contradiction. Every one of these equations is true in every compatible solution. In particular, an unforced default remains valid in such a solution even when the selector there takes the other value. This uses the linear span and the fixed guessed bits.

Solve the active parity equations. Complementing a connected component changes all its endpoint values while preserving the equations. So the computed endpoints can match the chosen selectors unless two sites in the same active component disagree on which flip is needed. If their selectors were guessed, this is a contradiction. Otherwise the two belonged to one pair with a potential. Their active path contains no bought edge. Its parity agrees with the default difference. A mismatch therefore means precisely one of the two has been forced away from default. The path forces the other away as well in every compatible solution. Mark it and repeat. This step is [formalized](../lean/PairPropagationInAnActivatedParityList.lean) as `PairPropagation.propagates`.

Each repetition adds a forced choice. At termination perform the flips, assign any remaining selector-only sites, lift the reading and check the supplied rows. There is no need to add $A$ as extra edges, since any complete choice passing the selected arms entails it. Failure of all trials certifies NO. Failure to find a cover within the cap leaves that reading open. The algorithm tries at most six readings. Every returned verdict is sound, and a single promised reading suffices for completeness.

## A chain with unboundedly many shared pairs

The [checker](../experiments/check_two_shared_selector_sites_at_a_hidden_horn_budget.py) starts on the [five-position obstruction](choosing-between-two-parity-graphs-without-finding-the-hidden-basis.md#two-shared-positions-can-invalidate-a-word). The independent selector and endpoint copies allow word $34$. Restoring just the requirement that sites zero and three have the same relative parity on the two sides rules out all four settings. On the actual five positions this procedure returns NO at cost two. Reversing the parity in the third row gives word $2$ at the same cost. Both verdicts passed through full $108$-bit prints of $127$ rows with seed $461$.

For a growing test, at either value of selector $g$ impose the same potentials along two edge-disjoint spanning paths on four vertices. The paths visit the vertices in orders $1234$ and $3142$. Use one such pair of trees to force $a+b=1$, with only $b$ at one in the potential. Use another on the first selector pair $`x_1,y_1`$ and two private positions, all equal. Use the following links for $m$ pairs.

```math
\begin{aligned}
 x_i=0 &\ \Longrightarrow\ a+b=0 && (1\le i\le m),\\[0pt]
 y_i=1 &\ \Longrightarrow\ x_{i+1}=y_{i+1} && (1\le i\lt m),\\[0pt]
 y_m=1 &\ \Longrightarrow\ a+b=e .
\end{aligned}
```

All the $x$ sites are forced to one, so successive paths force all the $y$ sites to one. The answer is YES exactly for $e=1$. The receiver defaults to zero and takes $m$ propagation steps. For an additional obstruction to earlier readers join $m$ of the [large-excess blocks](choosing-between-two-parity-graphs-without-finding-the-hidden-basis.md#both-answers-with-large-excess) using $a,b$ for their two common sites, complementing $b$ there and taking the all-equal label choice. Delete $g,a,b$. The displayed links have a Horn orientation zero on all other positions. The earlier omitted corner and private orientation in each attached block still work.

These lists remain maximal after filling the omitted corners. The split quadratic coefficients have even endpoint weight at each selector. All selector-to-endpoint incidences go between different groups, with no reversed incidence and no quadratic term joining the endpoints of an active scope. Indeed all endpoints in the attached blocks are distinct from selectors, and along the chain all incidences point forward or to the $a,b$ pair. Thus identification loses no quadratic coordinates. A new selector sign on a scope would require its endpoint product in a difference of corners. A single changed endpoint with unchanged sign would require odd weight at that selector. Both are impossible. The ranks with copies independent and identified agree, since the only possible cancellation of the quadratic terms occurs within one selector, and the two tree alternatives have consistent potentials. More explicitly, outside $g$ a selector with just one sign contributes only independent endpoint forms or dependencies that already cancel their constants. In an attached block the private sign and the common sign have independent linear supports across signs, with the cycle relation entirely on one sign. At $g$ cancellation leaves only unconditional endpoint forms. None of these cancellations yields a pure selector coefficient.

The two spanning trees at $g$ give unconditional equations covering both its arms. Modulo them every default arm costs zero. The former two-sign procedure declines because of the shared pairs. The earlier projected-rank reader at three also declined throughout the growing tests. Its excess is unbounded by the independent cycle in each attached part, and the maximal-list deletion needs a private position in each part. Both answers passed through $m=16$, with $119$ old positions, $296$ generating masks and $312$ maximal masks. The independent recomputation of the entire closure ran through $m=9$.

On the unaugmented one-pair source with seed $7123$, both full $804$-bit prints had $923$ rows. The paired procedure at zero returned NO or a checked physical zero reading as old word $491$ in the source coordinates. The earlier projected-rank reader at three already decides these two prints. Separately, on $560$ small admissible systems with generators reduced by stripping dependent indicators, exhaustive truth gave $402$ YES and $158$ NO. The solver matched all at the proved budget. There were $46$ instances with positive split loss and none of these random cases required the surcharge.

## A loss that changes the required cover

The following fixed-budget comparison shows why the random result alone is insufficient. Use two positions $a,b$ and $m$ disjoint groups of four new positions $x,y,u,v$. Write $d=a+b$, $r=x+y$, $s=u+v$. In each group impose each entry of this array as a separate equation equalling zero.

```math
\begin{array}{cccc}
 x(1+d)& (1+y)d & ar & br\\[0pt]
 u(1+d)& (1+v)(1+d)&as&bs\\[0pt]
 ur&vr&ys&(1+x)(1+s)
\end{array}
```

The three row sums are $x+d$, $1+s+d$, $1+s+x$. Their total vanishes identically with roles identified. Retain both corners on each link except the last, where just $`(x,u,v)=(0,1,1)`$ is needed to regenerate the other corner. Deleting $a,b$ gives orientation zero on the rest. The [Boolean identity](../lean/PairPropagationInAnActivatedParityList.lean) is `PairPropagation.dependence`.

The list with all pairs is maximal. In each row the quadratic terms lie between the two distinct pairs of positions involved and have even total weight there. A changed selector would introduce a within-pair quadratic coefficient, while a single changed endpoint would introduce odd weight across the two pairs. The quadratic parts in a row have rank three with only their full sum as dependency. The cross terms of different rows use disjoint sets of position pairs. Thus the identified rank of the $12m$ products is $9m+2m$, since $x+d$ and $1+s+d$ per part are independent over all parts. With independent copies all $12m$ products are independent by the distinct target pairs at each selector. The split loss is $m$.

In that split system $A=0$ because opposite arms at a selector use disjoint target pairs and each arm is consistent. Every $u,v$ pair is unbalanced, as is $a,b$. Each requires a skip. Each $x,y$ pair is balanced with equal values. Whether defaulting to $00$ or $11$, it imposes a form with the private linear part $s$. Thus the joint price is at least $2m+1$. Skipping all groups attains equality.

Yet the actual equations imply $x=d$ and $s=1+d$. For $d=0$ the only extension has $a=b=0$ and each part equal to $0010$ in the order $x,y,v,u$. For $d=1$ either order of $a,b$ works, with $x=y=1$ and independent equal pairs $u=v$ in every part. There are $`1+2^{m+1}`$ solutions and every position takes both values. The unsplit affine projection directly sees the shared direction. The earlier greedy propagation also returned a word on these examples. The failure concerns the split cover, and leaves open a guarantee in $k$ alone.

The checker reproduced the closure, ranks and mixed affine consequences at $m=1,2,3,7$. It enumerated the solution sets and checked both sides of the cover threshold through three parts. For comparison, four links with $x,y$ activating $s=0$ and $u,v$ activating $r=0$, all at one, also lose one dimension per disjoint part but permit defaults at cost zero. Hence a large measured loss need not obstruct the solver.

Run `PYTHONPATH=experiments python3 -B experiments/check_two_shared_selector_sites_at_a_hidden_horn_budget.py`. On Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` run `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/lean/PairPropagationInAnActivatedParityList.lean`. Both declarations report no axioms. These local results leave both project objectives open.
