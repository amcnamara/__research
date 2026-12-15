# Preserving each witness on cubic matching expanders of prescribed girth

December 15, 2026. Family 947. Working proof and controls for `preserving-each-witness-on-cubic-matching-expanders-of-prescribed-girth`.

## Which cuts can remain?

Fix an even integer $`g\ge8`$. A variable of a matching instance represents a triple. A row for an element of one of three shores enforces exactly one of its three incident variables. The graph here is the bipartite **incidence graph** on the variables and the rows. A cyclic cut has a cycle on each side.

There is a deterministic polynomial-time reduction from 3-CNF with the following guarantees.

* Its number of triples is linear in the number of variables plus clauses plus one, with constants depending on $g$. It uses no auxiliary pins. Every variable occurs exactly once on each shore. Every row has three different variables.
* The incidence graph is cubic, has girth **exactly** $g$, and has minimum cyclic cut **exactly** $g$. This is the largest possible for a cubic graph of this girth and size. The graph is three-vertex-connected. It has edge expansion at least a positive constant depending only on $g$.
* There is a bijection from satisfying words to perfect matchings. The forward map is local. Each matching bit is a Boolean function of at most three input bits. The reverse map reads one bit per original variable. A negative input gives no perfect matching.
* With a bounded occurrence input, each failed input clause under decoding can be charged to a failed output row, with constant congestion. An equivalent assertion holds for fixed finite relations of bounded occurrence, allowing the local function to use the inputs to one relation.

Consequently decision and counting on the restricted graphs are NP-complete and #P-complete, respectively, with parsimonious reductions. A checkable spectral form of the restriction is given below. There are also [linear-width obstructions on these graphs](#a-constant-gap-or-one-wrong-triple) for simultaneous local, real and field reasoning, including a wrong choice on inputs with a unique perfect matching.

The [November 28 proof, sections 1–4](https://github.com/kolinhuang0427/open-math-results/blob/4b2f97a9d9ae2fe971a91fdbc8f9bf414ed4acff/targets/docker-2611.31145-cubic-3con-3dm-girth/PROOF.md) already gives the exact-girth parsimonious result with three-vertex-connectivity asked for in [Döcker, Dorn, Van Santvliet and Willger, Question 9.1](https://arxiv.org/pdf/2611.31145v1#page=35). It attaches a separate part at three edges, as does our [previous planting](preserving-every-cover-at-each-prescribed-even-girth.md). Such an attachment exposes a cyclic cut of size three and can inherit a large sparse cut from the source. Here even a disconnected source works. The change is to send **forced zeroes** across a fixed expander. No assertion of priority.

## Preparing the Boolean variables

For a signed ternary exact-one equation use integer addition of Boolean values. The three equations

```math
 (1-x)+z+s=1,\qquad (1-y)+z+t=1,\qquad s+t+u=1
 \qquad (1)
```

force $z=xy$ with the unique values $`s=x-z`$, $`t=y-z`$, $`u=1-s-t`$. Indeed $z$ is at most both inputs and cannot be zero when both are one. Inputs may be literals. Force a bit $v$ to zero by the row $`(v,v,1-v)`$. This repeated name is allowed only at this intermediate stage.

For each clause compute the conjunction of its three failing literals by two gates (1) and force its output to zero. Short nonempty clauses can repeat literals. An empty clause can be handled by introducing a fresh bit and imposing both constant values. Retain even the unused declared variables. For an arbitrary fixed finite predicate the same procedure works with its fixed truth circuit on the bits of its arguments, including a check for valid alphabet codes. Negation uses a sign. No variable of this circuit needs to depend on an input outside that predicate.

Replace each used variable by one copy per occurrence. Join consecutive copies $x,y$ by $`(x,1-y,f)`$ and $`(f,f,1-f)`$ with a fresh $f$ for each join. These equations enforce equality and determine $f$ uniquely. Each name now has at most four uses including both signs. Add private forced zeroes to reach a square number $M=m^2$ of names, with $m\ge3$, using the least such square at least the current number. All these operations preserve the count. Read back the first copy of each input variable, or its own bit if unused.

## Two constant graphs

Write $K=g+12$ and $L=6K$. All constants below can be chosen before receiving the input.

### A graph with distant deletions

Use a connected cubic bipartite Cayley graph $T$ on $N$ vertices per side with a proper edge colouring by three colours. Require girth greater than $10K$, with $N$ sufficiently large that $N-4\ge9L$ and we can greedily choose four vertices on prescribed shores mutually more than $4K$ apart. This only requires more vertices on each shore than four bounded-radius balls. Use the [three involutions on reduced words](preserving-every-cover-at-each-prescribed-even-girth.md#obtaining-the-scaffold) with a sufficiently large cutoff. The orders are unbounded since reduced words up to that cutoff have distinct images of the empty word. By [Nedela and Škoviera, Theorem 17, p. 498](https://dml.cz/bitstream/handle/10338.dmlcz/132921/MathSlov_45-1995-5_3.pdf#page=19), a connected vertex-transitive cubic graph has cyclic edge connectivity equal to its girth. This lets the same $T$ serve **every** occurrence count. A cut of at most $K$ edges in $T$ has a forest side with at most $K$ vertices. Indeed a forest on $s$ vertices with $c$ components in a cubic graph has $s+2c$ edges to the outside.

For name $i$ with $t_i\le4$ occurrences, delete one vertex per occurrence, on the right for a positive occurrence and on the left for a negative one. Use the separation just specified. In the remaining graph $T_i$ the neighbours of each deleted vertex are three distinct ports missing one edge of each colour between them. Each colour has $`a_i=N-t_i`$ edges left. Distinct ports are more than $K$ apart. A short path would either shorten the distance between deletions or close a short cycle at a common deletion.

Each $T_i$ is connected. If disconnected, a component of size at most half has at most twelve edges leaving in $T$. The complementary side in $T$ is too large to be the forest side, so this component is a tree of size at most twelve. It has at least three outgoing edges to the deleted vertices, contrary to port separation. The argument includes zero uses.

### A graph forcing its open variables

For $a$ any of the five possible $a_i$, take the [three independent socket orders](preserving-every-cover-at-each-prescribed-even-girth.md#the-part-with-one-solution). There are $d$ variables $D$, $2d-2a$ ordinary variables $C$, and $3a$ special variables $C$, with $a$ missing each colour. A star consists of a $D$ and its three rows, one per colour, each with two free sockets. In each colour independently, assign the $2d$ available variables $C$ by a uniform bijection to its $2d$ sockets.

We require the following, for a sufficiently large constant $d$.

1. The core has unique solution $D=1$, $C=0$.
2. Its graph has girth exactly $g$ and distance greater than $g$ between specials.
3. Every internal cut with $b\lt g$ edges has a side of size at most $b$, a forest with at most one special per component. This includes the empty cut and implies connectedness.

For fixed $a,g$, the [first moment calculation](preserving-every-cover-at-each-prescribed-even-girth.md#competing-assignments) bounds the expected number of other solutions by $O_a(1/d)$. The [finite cycle calculation](preserving-every-cover-at-each-prescribed-even-girth.md#a-cycle-of-exactly-the-specified-length) gives the second requirement with limiting probability strictly positive. It also excludes, with probability tending to one, every bounded connected subgraph with two independent cycles, a cycle and a special, or two distinct specials. The size bound can be **any fixed constant**. We verify the stronger third requirement on the same space before intersecting events.

Let $q=g-1$. Choose the side containing $k\le d/2$ centres. Given those centres, the selected rows can differ from their leaves in at most $q$ positions, with $O_g(d^q)$ choices. In colour $j$ write $r_j$ for selected rows and $b_j$ for selected available $C$ variables. The socket image of the latter differs in at most $q$ places from the sockets of the former. Thus $`|b_j-2k|\le 3q`$. Set $`P=\binom{2d}{2k}`$.

Choose the $C$ subset by its members available in the first colour and its intersection with the $a$ others. This costs $`O_{a,g}(d^{3q}P)`$, since shifting a binomial index one step costs a factor at most $2d$. For fixed sets each independently chosen image is uniform among the $`\binom{2d}{b_j}`$ subsets. The probability of the required agreement is at most $`O_g(d^{4q})/P`$ per colour. A union bound at $k$ gives

```math
 O_{a,g}(d^{16q})\binom dk P^{-2}
 \ \le\ O_{a,g}(d^{16q})\binom dk^{-3},
 \qquad P\ge\binom dk^2 .
 \qquad (2)
```

Choose a fixed $k_0$ with $`3k_0\gt16q+2`$. Summing (2) from $k_0$ to $`\lfloor d/2\rfloor`$ gives $o(1)$ by monotonicity. Below $k_0$ the side has at most $`6k_0+4q+a`$ vertices. Apply the bounded pattern exclusion. Any component containing a cycle would be unicyclic, consist of degree-three vertices in the core, and have boundary equal to its size, at least $g$. Thus each component is a tree with at most one special, and has boundary at least its size plus one. This proves item 3. In particular the condition holds simultaneously with the other two for some core. Exhaustive finite search for all five choices is deterministic and independent of input size.

## Where the forced zeroes go

The $M$ names are indexed by $`(\mathbb Z/m)^2`$. Use the eight permutations from [Hoory, Linial and Wigderson, Construction 8.1 and Theorem 8.2](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/LinialHooryWigderson_expander_survey.pdf#page=65). These are the four maps

```math
 (x+2y,y),\qquad (x+2y+1,y),\qquad (x,y+2x),\qquad (x,y+2x+1)
```

and their inverses. Keep arc labels, loops and repetitions. This symmetric degree-eight multigraph has nonconstant adjacency eigenvalues bounded above by $`5\sqrt 2`$. For a subset of $f$ indices the number of **outgoing** arcs is at least

```math
 (8-5\sqrt2)\, f(1-f/M)
 \ \ge\ (2/5)\min(f,M-f).
 \qquad (3)
```

Apply the Laplacian to the indicator minus its mean. In particular this graph is connected.

At index $i$ put $T_i$ and a core of parameter $a_i$. Every edge of $T_i$ becomes one row of its colour containing both endpoints and one special missing that colour. Call the incidence to this special a link. In each colour send $L$ links to the core at $`\pi(i)`$ for **each** of the eight permutations. Send all $`a_i-8L\ge L`$ remaining links to the core at $i$. There are exactly $a_j$ incoming links per colour at $j$ since each permutation contributes exactly $L$ there. Use any fixed order to pair the incoming links with the distinct specials. This balances the counts even when the $t_i$ differ.

For each old ternary row make one copy of each colour. Each position has its own deleted vertex. Insert its port of that colour. All incidences have now been used once. The signed intermediate row becomes a positive row on three distinct variables, even at repeated occurrences.

Every core is already forced by its internal rows, so each subdivided edge makes its endpoints opposite. Connectedness of $T_i$ gives exactly the two internal patterns

```math
    A_i=x_i,\qquad B_i=1-x_i ,
    \qquad C=0,\qquad D=1 ,
    \qquad (4)
```

where $A_i$ and $B_i$ are left and right vertices. The new external rows demand precisely the old signed values. Equations (1) and (4) give uniqueness of the entire extension. They give a Boolean map even on false inputs, in which the final forcing equations can fail.

### Short cycles and small cuts

A cycle using links to a core traverses an internal path between two distinct specials before it can leave again. This path alone has length greater than $g$. A cycle in the remainder either stays in a subdivision of $T_i$ or uses a path between distinct ports there. Both are longer than $g$. The cores supply a cycle of length $g$. In particular no pair of variables occurs together in two rows, so even the list of triples has no repeated pair of elements.

Consider any cut of size $b\lt g$ in the completed graph, allowing an empty side. In each $T_i$, extend the assignment of sides to the deleted vertices arbitrarily. The cut in $T$ has size at most $`b+12\lt K`$. Every separated surviving edge needs a cut incidence on its subdivided path. Thus there is a majority side and the opposite side contains at most $K$ original vertices, forming a forest. At most $3K+b$ subdividing rows are opposite this majority. Each such row either touches an exceptional original vertex or spends a cut edge. In each core all but at most $b$ vertices also agree on a majority side.

For any bundle of at least $L$ links, opposite majorities would require

```math
 L\le (3K+b)+b+b \lt 6K=L .
 \qquad (5)
```

Indeed a link either uses an exceptional end or crosses the cut. Links in the bundle have distinct ends on both sides. The local bundles and (3) now make every majority identical.

The entire minority side is a forest. Each minority core component is a tree meeting at most one link. Removing these trees leaves subdivided forests with possible leaves and isolated rows. Each such connected component meets at most one port by separation and the $K$ bound on its original vertices. Attaching the external rows cannot make a cycle since each port is used just once. This proves that no smaller cyclic cut exists. It also gives connectedness and excludes any cut of size one or two, since a nonempty forest side in the final cubic graph needs at least three boundary edges. The [elementary cubic argument](preserving-every-cover-at-each-prescribed-even-girth.md#connectivity-and-girth-after-attachment) gives three-vertex-connectivity.

The shortest cycle has no chord and exactly $g$ edges leaving. There are more than $g$ other vertices, so they cannot form a forest behind this boundary. This proves equality.

### Expansion and recognizing the restriction

Place each $T_i$ with its subdividing rows, its own core and all external rows whose first position it supplies into one cluster. The cluster is connected through the local links. Let $B$ be a constant upper bound on its vertex count, using the five finite shapes and at most twelve assigned external rows. For a side of size $s$ at most half the graph with boundary $b$, write $f$ for the number of full clusters on that side and $h$ for the mixed ones. Then $h\le b$ by connectedness. Take one link for each arc in one fixed colour. Among outgoing arcs of the full set, at most $8h$ end at mixed clusters. Every other arc uses a different cut link. Consequently

```math
 \begin{aligned}
 2\min(f,M-f)&\le5(b+8h),\\[0pt]
 s&\le B\big(\min(f,M-f)+h\big),\\[0pt]
 2s&\le47 B b .
 \end{aligned}
 \qquad (6)
```

The second inequality bounds the side by $B(f+h)$ and its complement by $B(M-f)$. Put $`\eta=2/(47B)`$.

For a polynomial-time input test impose, in addition to the incidence, girth and cyclic cut conditions, a lower bound $`\eta^2/6`$ on the first nonconstant eigenvalue of the unnormalized Laplacian. Here are both directions needed for this formulation. For a nonnegative function $u$ supported on at most half the graph, integration of the edge expansion inequality over the level sets of $u^2$ gives

```math
 \eta\sum_v u_v^2
 \le \sum_{vw\in E}|u_v^2-u_w^2|
 \le \sqrt{\sum_{vw\in E}(u_v-u_w)^2}\,\sqrt{6\sum_v u_v^2}.
```

Apply this to the two parts of a mean-zero function split at a median. The sum of their energies is at most the original energy, and their total square norm is at least the original square norm. This proves the stated spectral bound. Conversely it implies expansion at least $`\eta^2/12`$ by a centered indicator. Test positive semidefiniteness after subtracting $`(\eta^2/6)(I-J/n)`$ on $n$ vertices with all-ones matrix $J$. Rational symmetric elimination is polynomial, with pivot sizes controlled by minors. For each edge set of size below $g$ check whether its deletion leaves two separate components with cycles. This detects any smaller cyclic cut. With girth $g$ and $n\gt2g$ the upper bound is automatic.

These tests allow invalid instances to have count zero. Guess the incidence choice bits once and check all rows to see membership in #P, and similarly NP. For hardness use 3-CNF, or directly encode the fixed-length witness bits of a polynomial-time verifier by its Boolean circuit with unique gate values. A nondeterministic branch representation can require unused choices to be zero. Thus the parsimonious claim concerns **matchings**, without any later signed SAT printing step. There is no efficient dependence on $g$ claimed.

## What is local after the reduction?

For a bounded occurrence input, connect the correctness test for each source predicate to its constant truth circuit, all chains and equations of the variables it uses, and their forced zeroes. Use the analogous private, bounded-size tests for alphabet validity. Each such intermediate test has bounded size and uses each intermediate row with bounded congestion. This follows because no input participates in more than a constant number of predicates, and gates outside input copying are private. A chain of copies can be read from its first position when all its equalities hold.

For each intermediate variable include all subdividing rows of its graph and every internal equation of every core supplying such a row. These are also a bounded number. Conversely a core supplies at most $3N$ such rows. Include the three copies of each requested intermediate row. Whenever this entire local test passes, all the relevant cores are forced, even if other external rows fail. Thus (4) holds on the variables inspected, (1) computes the gates correctly, and the decoded input predicate holds. A failed test can therefore charge an actual failed matching row. Each such row is inspected a bounded number of times, with the bound depending on the input occurrence and predicate bounds and $g$. If an alphabet code is invalid, decode it arbitrarily and charge any affected predicate to the failed validity test, also with bounded congestion.

For a degree comparison, use Boolean multilinear polynomial calculus over an arbitrary field. Encode a positive exact-one row by its sum equation and all pair exclusions, including in characteristic two. For a 3-CNF with no empty clause, substitute the forward Boolean functions in every line of a matching proof. Each output variable has degree at most three on the original variables. The sum and pair inputs from internal rows become identities in the Boolean quotient. For a replicated forcing row $`(v,v,1-v)`$, the sum minus one is $v$, and its pair products are $v$ or zero after reduction. Here $v$ is either zero or precisely one original clause violation. So a refutation of degree $d$ in this model gives degree at most $`3(d+1)`$ on the old formula. For multiplication of a derived line by a variable, expand its image and multiply by each monomial one bit at a time, then return to the image of the line. This explains the spare unit even when the original multiplication dropped degree by Boolean reduction. Input pins on copies transport the same way. This argument uses no degree estimate for proving the internal constants from the graph. For a signed exact-one input itself the forward substitution is just by signed copies and constants.

## A constant gap or one wrong triple

There is a stronger test of what the absence of small cyclic cuts achieves. Use the [sparse alphabet of size 29](pinning-linear-sized-records-before-the-first-public-pair.md#hosts-beyond-the-nine-site-comparison) **before** the prime matrix or a signed SAT layout is introduced. Take $n$ groups, $2n$ checks of arity three, six occurrences per group. Each check requires a linear form with all coefficients nonzero modulo 29 to lie in a prescribed interval of length five. We use two properties proved there.

* Every nonempty set of at most $`h=\lfloor n/2^{40}\rfloor`$ checks uses more than $7/4$ as many groups.
* Some targets cause every assignment to miss more than $n/100$ checks. These targets can be chosen on the same host.

This is an existence argument for the hostile inputs. We make no efficient selection claim. On this host use any fixed injective five-bit code for the letters, checking validity and the allowed ternary tables by fixed gates. A conjunction tree for each forbidden bit pattern followed by a zero requirement suffices. The total printed matching size is $`\Theta_g(n)`$.

**Without a switch**, take the targets in the second property. Bounded congestion makes every assignment miss a positive fraction of the output rows. In particular every packing of disjoint triples leaves that fraction of all elements uncovered. Yet it passes the combined tests below through levels linear in its size.

**With a switch**, add a bit $z$. Require all validity tests and ternary checks when $z=1$, and require every code bit to be zero when $z=0$. For example, conjoin $z$ to each violation indicator and $1-z$ to each individual bit before forcing zero. Split occurrences of $z$ just as for the other names. This gives a unique matching on the hostile input. Choosing the positive copy of $z$ is a false request, and is still hard for the same combined tests. Bounded congestion through the switch is neither required nor asserted. Indeed a single wrong choice can be made by changing one bit of the true matching and violating only three rows.

### The common test budget

Here is the precise transfer of the [joint test on a false pin](one-false-pin-for-local-real-and-dynamic-field-tests.md#the-proof-rules-and-the-common-budget). On the hard branch always interpret $z=1$. Each final name is now a function on **at most three groups**. The set declared for a gate may include all the groups of its original predicate even when its Boolean value simplifies to a constant. Copies keep their declarations. A forced-zero circuit output used to assert the validity of a relation keeps all its input groups. Core bits use no groups. Thus for every initial row the union of declared groups contains what is needed for its pointwise correctness on legal assignments to their closure. Copy equalities are pointwise correct, as are all gates. A predicate assertion holds because its whole original row belongs to the closure. This is also true for replicated assertions and in characteristic two with the pair equations.

Use $k$ for the number of matching names in a local table, $w$ for the union width of an exported local implication, $d$ for the degree cap within each field and $a$ for all extra pinned names along a branch, excluding the initial switch. With $k\ge\max(w,3)$ a sufficient common budget is

```math
  3\big(a+\max\{k,d+1,w,3\}\big)\ \le\ \lfloor h/8\rfloor .
 \qquad (7)
```

Under (7) neither the NO nor the wrong request is excluded by the following operations together, in the conventions of the joint test.

* Consistent nonnegative local tables and signed integer tables of mass one supported on them, projection and deletion of unsupported choices, with fresh tests after every surviving extra pin.
* Positive semidefinite real moments for functions on up to $r$ names with $2r\le k$.
* Dynamic Boolean polynomial calculus in any fields, arbitrary linear combinations within a field and adaptive exchange of Boolean consequences on at most $w$ names in total per exchange. This includes the [integer identities certified by zero expected square](one-false-pin-for-local-real-and-dynamic-field-tests.md#combining-the-tests) in the stated degree and product budgets.

For clarity, apply the [closed-set construction](one-false-pin-for-local-real-and-dynamic-field-tests.md#closed-sets-and-two-way-elimination) to the unions of declared group sets. A supported pin is realized by a legal local group record. Fix one extension on its closure as the base, even if the signed mass of that record was zero. The real kernels give positive weight to every legal extension. Pushing their weights and the integral kernels to functions of the indicated groups gives the required tables and projections, with zero integral weight off real support. Each product tested for moment positivity lives on a union fitting (7). Orthogonality at distinct closed tags in the real decomposition is unchanged by replacing a coordinate with a function on a declared set.

In each field, decompose every monomial's function into the closed tags of [equations (3)–(6) of the joint test](one-false-pin-for-local-real-and-dynamic-field-tests.md#the-shared-target-for-all-degrees). To multiply a zero vector by one matching bit, enlarge each monomial domain by its at most three groups. For a common tag the intersection of any two enlarged closed domains still contains that tag, the base and all those groups. Consequently multiplying and decomposing a tag entry there gives the same vector on both larger domains. Its cancellations persist. The next line is represented at its actual degree. This argument pays the three extra groups once per step, with no accumulation. Injectivity on local functions makes exchanged consequences true on the retained legal assignments. Restricting to an enlarged legal base preserves the same cancellations. For the dense integer transfer one changes real kernels to integral ones on each monomial's domain and reduces the resulting integer vector exactly as in the joint test. No relation equating a modular zero with an integer zero is used.

For each fixed $g$, (7) gives positive linear bounds relative to the numbers of matching variables and rows. These conclusions concern that explicit list of proof and relaxation operations. They do not bound arbitrary algorithms. On the switched example the default matching is easy given the reduction map. No conclusion about P versus NP, conditional or unconditional, follows.

## Finite checks and boundaries

The [matching check](../experiments/keeping_the_solutions_and_removing_small_cyclic_cuts.py) uses much smaller graphs than the sufficient constants. It checks their cuts directly. It combines the 36-variable rigid core from the [earlier test](../experiments/testing_unique_matching_extensions_at_girth_eight_and_ten.py) with the three shifts $0,1,3$ on seven or eight positions per side. It tests one AND and its specialization $y=1-x$. In the latter a single variable has deletions on opposite shores. Both controls use the same three gate equations.

| Inputs | Matching bits | Matches | Matches asking for output one | Path pairs |
| --- | ---: | ---: | ---: | ---: |
| Independent | 297 | 4 | 1 | 57,024 |
| Opposite | 249 | 2 | 0 | 47,808 |

The first unfiltered shuffle on the independent gate has girth six. Keeping each core separate can obtain girth eight, but the side at $u$ has 97 vertices and just three edges out. At the recorded mixed orders the girth and cyclic connectivity are both eight. The full exact cover counts agree with the expanded truth tables. The finite orders do not certify expansion of a sequence.

To verify the cut lower bound, take a smallest cyclic cut. Each side induces minimum degree at least two, since a leaf or isolated vertex could change sides without losing a cycle. At each crossing edge both other neighbours at either end have that end's colour in the cut. Starting with the two neighbours and their centre, continue in a fixed direction on the same side to six vertices. This is possible by the degree condition and girth. For every edge and every pair of those candidate paths the program constructs eight units of integral flow between the paths or detects inconsistent sides. Any separating cut would need at least eight edges. A shortest cycle supplies the upper bound.

[Lean 4.19](../lean/CubicMatchingExpanderCut.lean) checks (1), the contradiction in (5), the count of arriving arcs at mixed clusters and the arithmetic of (6). Its inputs include the coarse expansion inequality and the graph boundary counts. The random construction, graph arguments and simultaneous proof lower bounds are mathematical arguments outside these declarations.

Replay the Python file with Python 3 and `z3-solver` available for a transitive import. The cut and count routines use no solver. For Lean, pass the file on standard input to `lake env lean -t0 -DwarningAsError=true --stdin` in the pinned mathlib checkout. The four declarations `CubicMatchingExpanderCut.gate`, `agree`, `departures` and `expansion` use only the standard axioms `propext`, `Classical.choice` and `Quot.sound` or a subset of them.
