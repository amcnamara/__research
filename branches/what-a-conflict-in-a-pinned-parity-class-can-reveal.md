# What a conflict in a pinned parity class can reveal

December 15, 2026. Family 947. **Without pins, one deletion per hidden product suffices for a polynomial witness algorithm.** With arbitrary old pins I get a $`2^k`$ search factor under the stronger condition of one deletion per direct summand. The search can split anywhere in a conflicting class, even when it contains no deletion. Under just the product condition, the two sides can realize any nontrivial bipartition of the settings on the remaining deletion sites. A bound on the number of successful leaves still holds. The cost of rejecting the other leaves is open.

## Decision on received equations

Use the [mixed quadratic entrance](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) and [recovery of the old readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md#recover-the-triple-supports-even-without-a-width-bound). On one reading of $n$ old bits, write $H$ for all forbidden triple indicators in the recovered cubic space. The input promise is about this reading.

Every occurring triple of distinct sites in $H$ has two forbidden corners agreeing only at the selector $`x_i=b`$. Their sum as Boolean functions over $`\mathbb F_2`$ is

```math
 g=[x_i=b]\,(x_u+x_v+e).
```

The equation $g=0$ is equivalent to avoiding both corners, so $e$ is the required parity when the selector fires. We call $u,v$ the targets and the gates with one fixed selector and trigger sign an arm.

* Some sublist $`F\subseteq H`$ spans the same functions. For a low word $z$ and deletion set $D$, each corner of $F$ agrees with $z$ at most once outside $D$. Call sites in $D$ paid, the others unpaid. At an unpaid site high means opposite to low.
* A product is hidden when both its corners are in $F$. The basic promise requires at most one paid site among the three sites of each hidden product. The stronger promise requires at most one distinct paid site in the union of scopes of each finest direct summand of the full product vectors, including their constant and linear terms. These summands are the components obtained by joining each nonbasis item to the basis items in its expansion. A site may meet many summands.

The [reader](../experiments/charging_a_conflict_through_hidden_high_products.py) never receives $F$, $D$ or $z$. On the unpinned mixed input `public` tries the at most six readings and checks the lift against the original rows. One reading with the basic promise suffices. There is no input $k$ for this call. The promise itself implies existence of a solution. Outside the promise the cube test can abstain.

For the pinned decision give `Conflict.pinned` the recovered reading, literal pins in those coordinates and a bound $k$ on the deletions still free. Under the stronger promise the reader returns a word extending the pins or excludes every such word in deterministic time

```math
 2^k\mathop{\mathrm{poly}}\nolimits(L),
```

where $L$ is the input length. No bound on selector count, order, affine rank or cut width is needed. A capped unresolved search returns OPEN. A word in this reading lifts by its section. For [the sparse physical printer](../experiments/reading_triangle_components_before_a_physical_pin.py), `sparse` recovers the wire chart from the numbered rows and takes literal pins on the old physical names **plus the zero pin on the common masking bit**. That extra pin makes the named values coincide with the old ones on every admissible solution. In this printer, the two anchors equal one and the central star variable vanishes. The pair and triple rows determine their named products, and the remaining unconstrained slack can be zero. Both verdicts therefore apply to the pinned physical file. This interface leaves arbitrary constraints on mixed input coordinates open.

## Prior comparisons

Grant the [linear and multivariate quadratic comparisons](affine-projections-pay-for-two-hidden-parity-selectors.md#comparisons-that-fix-the-decision) and the [explicit Horn and unit propagation comparisons](the-hidden-horn-budget-after-merging-affine-copies.md#prior-comparison). In particular [Gaspers and Szeider, Lemma 1, Claim 1](https://cgi.cse.unsw.edu.au/~sergeg/papers/backdoor-survey.pdf#page=13) use the literal graph of the given formula. [Gaspers et al., JCSS 2017, Theorem 10](https://eprints.whiterose.ac.uk/id/eprint/130762/8/1-s2.0-S0022000016301039-main.pdf#page=14) also start with explicit constraints. The deletion cost here belongs to an unknown generating sublist. Given the deletion sites, trying every setting and propagating on $H$ suffices. Searching all subsets of sites first costs up to $`\sum_{j=0}^k\binom nj 2^j`$ trials.

Grant the [earlier one-deletion path](one-hidden-deletion-along-a-long-parity-path.md), the [bounded order search](one-remote-payment-for-each-missing-parity-product.md) and the [bounded selector count per summand](charging-the-selectors-of-a-large-parity-summand.md). The comparison with [order recognition](recovering-the-line-of-a-parity-split-before-assignment.md) led to testing the word without finding cuts. The [mixed coefficient test](which-shortcuts-survive-the-hidden-parity-clauses.md#the-mixed-coefficient) concerns retained binary implications. Here the relevant path joins two quadratic monomials before pinning.

For the split test I searched algebraic immunity, annihilators of majority, Reed–Muller information sets and erasure decoding. Grant the information set of [Key, McDonough and Mavron, Theorem 1 in the authors’ preprint](https://www.math.clemson.edu/~keyj/Key/KMM2_elsRR.pdf#page=6), and the odd majority application in [Carlet, page 366](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=366). These fix the rank comparison once the two sets of points are known. The work here is to realize the sets on the same measured conflict with one missing corner. Priority for the input model remains open.

## The unpinned cube

As in [the direct summand argument](charging-the-selectors-of-a-large-parity-summand.md#one-proposal-per-signed-arm), each scope contributes at least one corner to $F$ by its private cubic monomial. In an expansion of a measured product through $F$ the cubic terms cancel separately on each scope. Consequently hidden products span all products. This also holds inside each direct summand by projecting away the others.

If a hidden selector is unpaid it must trigger high. Otherwise its low trigger and at least one unpaid target agree with some corner in the hidden pair. When both targets are unpaid their lows must have the required parity, since otherwise one forbidden corner agrees at both. Hence every assignment with all unpaid sites low and the paid sites arbitrary satisfies every hidden product and thus all of $H$.

Two consequences apply even to a measured product with only one hidden corner.

1. A paid selector can only have unpaid targets, with the correct parity at low. Fire it and vary any paid target independently in the cube to see this.
2. An unpaid selector cannot trigger at low. If it did, the same variation would require two unpaid targets with the correct parity at low. Each forbidden corner would then agree at the selector and one target, impossible for the corner in $F$.

Set each selector occurring on only one sign to its disabling value. Every selector occurring on both signs must be paid. Impose all its parity equations unconditionally. This affine system is consistent. Start at low on unpaid sites and change the single-sign paid selectors to disable them. None is a target of a two-sign selector. Any solution of this system gives the promised word.

## Search with pins

At every node run unit propagation on $H$ to stability. Reject a contradiction. On the free sites form one parity graph, including isolates. A fixed active selector with two free targets gives an edge with the required parity. Exactly one free target would have been fixed. Reject an inconsistent cycle. Each remaining component is a class with two complementary settings. Fixing one member propagates through the entire class or gives a contradiction.

For every free selector request the disabling value of **every original arm**, even an arm whose gates are already satisfied. If no class has conflicting requests, choose consistent settings and fill unrequested classes arbitrarily. Fixed selectors are handled by propagation and the graph, free selectors by the requests. Otherwise choose any conflicting class and try the two values of any member. The requests guide the split only. They are never assumed as consequences of the input.

### Why either surviving child pays

If the chosen class meets $D$, propagation fixes a previously free deletion in either surviving child. Otherwise the requested values are all lows. A conflict then gives an active parity edge $`uv`$ with

```math
 z_u+z_v\ne e .
```

Its fixed selector $i$ must be unpaid and high by the two consequences above. Let $W$ be the direct summand of this measured product. It must meet a **free** deletion. If it did not, keep the pins and set the remaining sites of $W$ to low. Every unsettled hidden corner of its hidden products has at least two free sites after propagation. Both are unpaid, so this setting satisfies it. Local spanning forces the displayed edge correct at low, a contradiction. By the stronger promise all deletions touching $W$ were therefore free at the start of the split.

Project the full hidden product vectors in $W$ onto just their quadratic coefficients. A product becomes the incidence vector of an edge joining two monomials. The edge joining $`iu`$ and $`iv`$ is spanned by those hidden edges. Thus a hidden path joins the two names. Otherwise its endpoints would have odd total incidence in each of two components, whereas every sum of the hidden edges has even incidence on each component. The algorithm need not find this path.

After either surviving choice, one of $u,v$ is high and the other low. Start at the name containing $i$ and the high target. At a name $`xy`$ with both bits unpaid high, a hidden step to $`xw`$ has selector $x$ and targets $y,w$. Exchange the order of the two letters if needed. The selector fires. Propagation gives $w$ its required value. If paid, it is newly fixed. If unpaid, the required parity holds at low, so $w$ is high too. Reaching the last name in two highs would contradict the already fixed low target. Hence a new deletion is fixed. This proves the two-sided charge and the search bound.

[HighPair.transport and impossibleEnd](../lean/FollowingAHighProductInAPinnedClass.lean) check this induction with explicit hypotheses for firing, parity at low, freshness, propagation and endpoint consistency. The existence of the path and the search bound are mathematical arguments. The proof also works at a node with several deletions per summand if every summand meeting a free deletion is disjoint from the previously fixed deletions there. This weaker local condition may fail in a descendant.

### What survives at one deletion per product

Fix all remaining deletions at a node. If propagation succeeds, putting all remaining bits at low satisfies $F$, since every unsettled clause has at least two free unpaid bits. This proves the earlier enumeration bound. It also permits constructing a word without knowing the lows. Try one bit at a time, keeping any sign that survives propagation.

For any conflicting class, that same complete deletion setting permits at most one child. If both extended, propagation with that setting could fix no member of the class, since its two settings are complementary. Thus the class is unpaid. The low completion would solve the parity edges and fulfill all its disabling requests, contradicting the conflict. In particular a full tree has at most $`2^k`$ satisfiable leaves. This counts no failed searches. The next construction shows why a local charge based on one new low-degree identity need not follow.

## The first remote charge

Use variables as names for their bits. With low zero and only $p$ paid, take in order

```math
 \begin{aligned}
 i(a+b+1),\quad a(i+d),\quad d(a+p+1),\quad (1+p)(d+c),\quad (1+p)(c+i),\\[0pt]
 i(p+q),\quad q(i+t),\quad t(q+b),\quad b(t+i).
 \end{aligned}
```

Their sum is zero. The quadratic names form a simple cycle and the full vectors have just the same dependency. Delete the forbidden corner $`(i,a,b)=(1,0,0)`$ from the first pair. The remaining list spans all eighteen indicators and obeys the agreement bound. With only $i=1$ pinned, propagation leaves a conflict on $`\{a,b\}`$ since both request zero. This class contains no deletion. At $a=1$ the next two gates force $`d=1,p=0`$. At $a=0$ we have $b=1$ and the last four gates force $`t=q=p=1`$.

The [checker](../experiments/marking_one_parity_class_before_and_after_a_paid_pin.py) computes the maximal list by elimination and tests all $`3^8=6561`$ pin patterns against the $46$ satisfying words on the active bits. It finds $3316$ YES and $3245$ NO. Eight trials split, with all sixteen children fixing $p$.

For each sign of $p$ add a separate chain of three equalities triggered on that sign, each chain on four fresh bits. Keep $i=1$. Pin the ends on the zero arm to $`(1,j)`$ and on the one arm to $`(1,0)`$. Thus $j=0$ rejects both values of $p$, while $j=1$ admits $p=0$. These extra columns are independent from the cycle and one another by their path incidences on new quadratic names. Each new summand still has only the one paid site $p$.

With seed $1841$, the same $7518$ physical bits and $8486$ equations give $29$ input corners and $30$ recovered ones. The named pins are

```math
 x_{338}=x_{1501}=x_{4757}=1,\quad x_{7098}=x_{1653}=0,\quad x_{4393}=j .
```

Here $1653$ is the mask. Both trials split once on the recovered class with physical names $544,5467$. The [signed conjunction reader](a-common-signed-conjunction-on-parity-paths.md) needs four choices. The selector reader takes three calls, and the greedy completion succeeds on YES. On NO, even before completing the missing corner, trying both signs of either $6297$ or $7105$ and running unit propagation suffices. The missing corner adds the two class members to that list of single-site tests.

Insert $h$ fresh sites between $t$ and $b$ on the final chain $`i,q,t,b,i`$, taking each interior site as a high trigger requiring its neighbors equal. Also add $h$ disjoint triples of fresh variables $`x,y,w`$, each giving the products

```math
 x(p+y),\qquad x(p+w+1),\qquad x(y+w).
```

Each triangle sums to its own $x$. Its columns are independent in the full vectors, although their projections sum to zero. Their quadratic names are disjoint from all other triangles and the original list. The long cycle still has its one dependency. Here order counts the quadratic names in the largest summand and affine rank is the rank lost by keeping only quadratic coefficients. Thus order, distinct selectors in the largest summand and affine rank are respectively $`9+h,7+h,h`$. The checker uses $`h=0,5,16,32`$, recomputing the entire maximal list, the two ranks, both signed verdicts and the earlier selector comparison on the old readings. Both methods still take one split. Only the fixed size in this series is printed physically. The separate dense test at seed $1841$ uses both signs of a paid selector in two gates and finds a zero of all $58$ rows on $49$ bits without pins.

## Any nonconstant truth table at one conflict

Let $`Y=\{0,1\}^k`$ with $`M=2^k`$ and $`k\ge1`$. Prescribe the nonempty proper set $`A\subset Y`$ where the answer should be one, and let $`B=Y\setminus A`$. The [construction](../experiments/realizing_a_truth_table_on_one_measured_parity_cycle.py) uses paid bits $`p_1,\ldots,p_k`$ and one further paid bit $s$. Pin $`i=s=1`$, with $i$ unpaid. Use low zero. We assign a truth set to every site to give an explicit word for each $`y\in Y`$. The paid bits $`p_j`$ read $y$ in binary. Start with the same product $`i(a+b+1)`$ and the same omitted corner as before. Give $a,b$ truth sets $A,B$.

### An ordered list of switches

A state is a subset of $Y$. A switch has an unpaid site $w$ of truth set $W$ and a paid site $p$. It is an undirected edge between the two parts of $W$ cut out by the values of $p$. In particular using $s$ gives $`\varnothing,W`$.

1. Include the switch on $`i,s`$.
2. Split each of $`Y,A,B`$ recursively to singletons, choosing any varying input bit at each internal node. For each internal occurrence of $W$ take a fresh site $w$ with that truth set. Give it two switches, one on $s$ and one on its splitting bit.
3. For each of the $M$ distinct singletons take a fresh site and two switches, one on $s$ and one on $`p_1`$. Both edges join that singleton to the empty state.

Every nonempty state is adjacent to the empty state. In the three trees, each nonroot occurrence has one incidence as a child. Each internal occurrence has one more incidence from its switch on $s$. Each singleton occurs twice among the leaves, once in $Y$ and once in $A$ or $B$. The extra switch on $i$ cancels the odd parity at $Y$ and the singleton pairs add even degrees. Counting occurrences also covers singleton roots. Therefore precisely $A,B$ have odd degree among the nonempty states. The empty state has even degree by the parity of the degree sum. Take an Euler trail from $A$ to $B$. The three trees have $`2M-3`$ internal occurrences and the trail has $`m=6M-5`$ switches.

### Joining the products

Orient a switch along the trail from $U$ to $V$. Choose $`\sigma`$ so that $`w(p+\sigma)`$ has truth set $U$ and $`w(p+1+\sigma)`$ has truth set $V$. Use fresh $`\ell,r`$ with truth sets $U,V$ and append the two products

```math
 w(\ell+p+\sigma),\qquad w(r+p+1+\sigma).
```

The [switch identity](../lean/FollowingAHighProductInAPinnedClass.lean) checks these halves. They join quadratic names $`w\ell,wp,wr`$. Connect the previous last name $`v r'`$ to $`\ell w`$ by the sequence

```math
 v,\ r',\ t,\ \ell,\ w .
```

Here $t$ is fresh with the common truth set $U$. Each interior bit, when one, requires its neighbors equal. The three products vanish on the prescribed words. In fact $`r',t,\ell`$ all have truth set $U$, contained in the truth sets of both $v,w$. Start from $`(v,r')=(i,a)`$ and finish with one more such join ending at $`(\ell,w)=(b,i)`$.

All quadratic names on this circuit are distinct before returning to the start. The joins use fresh middle sites, including when two successive switches use the same $w$. The end names of a switch use fresh sites, and its paid name $wp$ occurs at only that switch since the two switches at one site use distinct controls. No product has its third possible quadratic name anywhere in the circuit. At a switch that would connect a fresh end to a paid bit. In a join it would connect $t$ to an outside site, or the two distinct end bits to each other. The initial $ab$ is absent as well. The scopes are therefore distinct. In particular a repeated triple would either repeat the edge between the same two names or use the absent third name.

The projection has just the full cycle dependency. The affine terms from one switch sum to $w$, so all the twice-used sites cancel. The lone switch at $i$ cancels the initial linear term $i$. This proves the same single dependency for the full columns. Counting the initial gate, switches and joins gives

```math
 1+2m+3(m+1)=30M-21
```

products. With two idle old sites the count of old bits is

```math
 2+3+k+1+(2M-3)+M+2m+(m+1)=21M+k-11.
```

Every scope meets at most one paid site. The initial omitted corner is the only one agreeing twice with low outside the paid set. By the dependency the other corners span the full paired list. It is maximal. On any scope, subtracting an additional indicator from a known one must give a sum of products. Its quadratic weight equals the Hamming distance between the corners, because changing one coordinate changes the coefficient on the opposite pair. Every sum of products has even quadratic weight. The distance would be two, and the missing third name forces the differing coordinates to be the targets. This gives just the existing mate. New scopes are excluded by their cubic monomials.

### What the branch learns

The prescribed words show that none of the $k$ input bits, $a$ or $b$ is fixed by initial propagation. The only fixed-trigger parity incident to $a,b$ is the initial edge. In the joins their other incident target occurrences have selectors with nonconstant truth set $A$ or $B$. Both $a,b$ are themselves high triggers. Thus they form a conflicting class. For each $y$, the completion argument with all deletions fixed forces the value of $a$ since its class cannot remain free. The prescribed word determines which sign it is. Therefore the two child projections are **exactly** $A$ and $B$.

Take odd $`k=2d+1`$ and let the answer be strict majority. The zero side contains precisely the inputs of weight at most $d$. The matrix of evaluations of square-free monomials up to degree $d$ on those inputs is triangular with unit diagonal, by inclusion of subsets in order of size. Complement all bits for the other side, an invertible change preserving the degree bound. Thus neither side imposes a nonzero multilinear equation of degree at most $d$ on the remaining paid bits. A product of $`d+1`$ distinct bits vanishes on the zero side, and the corresponding product of complements vanishes on the one side. This is the information-set comparison above, applied to the actual projected solutions. It makes no proof-degree assertion.

The number of sites grows exponentially in $k$. The writer uses time polynomial in the size of the truth table. Every site except $s$ and the $k$ inputs is unpaid. This defeats a rule demanding a new bounded-degree identity from **any** conflicting class when one paid site per summand is relaxed to one per product. There can be a better class to choose. There is no search hardness conclusion.

## Original words on both sides

The generic trial checks all $270$ nonconstant truth tables on one through three bits by cycle incidence, the prescribed words and propagation at every setting. It additionally computes the maximal list and both ranks by elimination through two bits and for three-bit majority. For majority on $`3,5,7`$ bits the old sizes are $`160,666,2684`$ and the product counts are $`219,939,3819`$. On both sides the respective evaluation ranks are $`4,16,64`$. The larger cases use sparse incidence checks on the old coordinates.

For the physical majority trial use a shorter trail. With a state encoded by the integer whose bit at $y$ is its indicator, the successive states and controls in `compact_majority` are

```math
 \begin{aligned}
 &232,0,21,2,32,136,34,0,68,17,4,64,168,0,85,170,0,23,\\[0pt]
 &s,p,p,r,q,q,p,p,q,q,r,p,p,p,p,p,s .
 \end{aligned}
```

Here the masks of $`p,q,r,s`$ are $`170,204,240,255`$. Reuse the same switch site for each union of two consecutive states, including $a,b,i$ for masks $`232,23,255`$. The switch site with mask $170$ is distinct from $p$. Omit the fresh middle bit in the internal joins. Use just one gate at each end, $`a(i+\ell)`$ at the start and $`b(r'+i)`$ at the end. The checker verifies the distinct names, missing chords, agreements, word values, single dependency and maximality directly. This gives $49$ old bits, $17$ switches, $69$ products, both ranks $68$, and $137$ of the $138$ corners emitted.

At seed $1843$ the physical size is $167044$ and there are $186643$ equations. The mask is $68171$ at zero. The physical names of $`i,s,a,b,p,q,r`$ in that order are

```math
 3414,\ 91879,\ 43794,\ 767,\ 108314,\ 164202,\ 111859 .
```

At $`i=s=1`$ the first conflict in the recovered order is $`\{a,b\}`$. On either choice of $a$, propagation leaves all of $`p,q,r`$ free. At each of their eight joint settings the wrong $a$ is rejected and the right $a$ succeeds. All eight specified full words pass the original equations and the literal pins. On each side the actual physical triples with a leading one have rank four. Each side also yields a verified physical word from the conflict reader in one further split. Here the cap of one is just a trial, with every reported word checked. The signed conjunction test with cap four abstains. Both the old selector method and a greedy completion succeed on both sides, so the obstruction concerns progress accounting.

## Replay and limits

At `7a779c295` use a clean checkout, Python with `PYTHONPATH=experiments` and Lean 4.19.0.

```sh
python3 -B experiments/realizing_a_truth_table_on_one_measured_parity_cycle.py
python3 -B experiments/marking_one_parity_class_before_and_after_a_paid_pin.py
lean --trust=0 -DwarningAsError=true lean/FollowingAHighProductInAPinnedClass.lean
```

The signed archive passed. The solver and construction are at `5f3ea6813`. The Lean file at `71a746e27` reports `propext`, `Classical.choice` and `Quot.sound` for `transport` and no axioms for `impossibleEnd` or `switch`. The formal check covers these three steps. The other proofs and physical verification are separate. This is a witness-search result for the stated promises. It gives no general complexity-class implication.
