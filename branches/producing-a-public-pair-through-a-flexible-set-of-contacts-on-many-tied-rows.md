# Producing a public pair through a flexible set of contacts on many tied rows

**A complete deterministic word is possible with arbitrarily many ties when the third contact of each tie enters one flexible matching component.** The component need not be supplied. The receiver tries at most three choices, solves a general graph matching outside each and checks the actual selected contacts inside it. There is also a polynomial sufficient certificate of flexibility on the examples below.

This extends the [two-contact test](testing-two-charge-contacts-with-a-change-of-ternary-target.md) at `49e0b3fa`. Its subset search needs $`\binom{k}{k/3}`$ guesses for $k$ ties when three divides $k$. Even with just two contacts per switch, unrestricted targets can encode cubic positive one-in-three satisfiability. The use of a flexible component is substantive. A connected control admits thirteen of fifteen placements, and the actual outside choice fails despite a full solution returned by the earlier subset search.

## Input and the candidate components

Grant the acquisition from [signed source clauses](testing-two-charge-contacts-with-a-change-of-ternary-target.md#acquisition-before-selecting-the-pair) at `e194972b`. A switch is one recovered complete matching block of side three. Its six permutations give four inactive and two active possibilities. Each switch joins one left endpoint at prime three to one right endpoint at prime five. At each right endpoint and at each ordinary left endpoint, exactly one incident switch must be active. At a tied left endpoint all three must be active or all must be inactive. The acquired graph is simple cubic bipartite with $n$ vertices per shore. The public input is just the ordered sequence of signed three-literal clauses, after the permitted variable flips and permutations. No order of the endpoints or planted gauges are given.

The case $k=0$ uses ordinary matching. For $`k>0`$, remove the $k$ tied left vertices but retain all right vertices. Consider each remaining connected component $C$ such that

* each tie has exactly one neighbor in $C$, and
* these $k$ neighbors, called the ports, are distinct.

The first tie has only three neighbors, so there are at most three candidates. For one candidate write $x$ and $q$ for the numbers of left and right vertices in $C$. Counting incident edges gives $3q=3x+k$. Thus $k$ is divisible by three and $q-x=k/3$.

Call $C$ **flexible** if deleting any $k/3$ ports leaves a graph with a perfect matching. We aim at feasibility. The number of such completions can depend on the deletion. This condition is a promise in the general statement. The separate certificate below recognizes a family on which it holds.

## First select the other two contacts

Outside $C$ keep the ordinary vertices and the original edges between them. For each tie put a new edge joining its two outside neighbors and label that edge by the tie. The result can be nonbipartite. Keep one representative of a parallel class of new edges. No old edge is parallel to a new one, since the new edges have two right endpoints.

A solution gives a perfect matching of the outside graph. Each active tie covers its two outside neighbors with a new edge. Conversely let a perfect matching there use $a$ new edges. If there are $h$ outside ordinary left vertices and $y$ outside right vertices, we have

```math
                  q+y=x+k+h=n,\qquad y=h+2a.
```

Consequently $3a=k$. Use the labels of the selected new edges to occupy the corresponding ports. All three original switches of each selected tie become active. If $C$ is flexible, its remaining vertices have a perfect matching. This also justifies choosing arbitrary representatives of parallel edges. Always test the proposed deletion by matching, even when flexibility is unknown. Use any verified completion and continue to the next candidate after a failed proposal.

This gives the [direct algorithm](../experiments/matching_two_external_contacts_before_routing_tied_public_rows.py), `4686721f`. If one candidate is flexible then the graph is feasible exactly when the outside graph of that candidate has a perfect matching. The algorithm succeeds in that case or earlier. On all inputs it checks the lifted witness. It can decline on a feasible input outside this promise.

The [earlier signed exact-cover operation](matching-after-contracting-signed-exact-cover-components.md#pairing-the-two-ends) converts agreement of two ends to a perfect matching edge. Here a contracted tied signal still has **three** ends. Counting and routing inside $C$ justify exposing just the outside pair to that operation. As implemented, at most six [general matching computations](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.matching.max_weight_matching.html) with unit weights cost $O(n^3)$ total after acquiring the graph. The tested NetworkX version is 3.6.1. The polynomial input parser retains its linear algebra and individual block tests, without the binomial search.

## A growing family with a checkable certificate

The following network uses ordinary cubic vertices only, apart from the entering ties. We need routing of a fixed **number** of occupied ports. Related [rearrangeable networks](https://homepages.inf.ed.ac.uk/rni/comp-arch/Networks/benes.html) use two-input switches for arbitrary permutations. The matching and load proof here is direct.

Take $k=3b$ ports, with $b$ a product of powers of two and three, including $b=1$. A wire entering a right vertex is occupied if its incoming edge is selected. For two wires make the two right vertices adjacent to the same two new ordinary left vertices. Give each of these left vertices one output wire. This is a $`K_{2,2}`$ with its four external contacts. It passes the occupied count unchanged and can realize either permutation. After choosing the outputs, match the remaining left vertices bijectively to the unoccupied inputs. With three wires, use switches on pairs $01,12,01$ in that order, with an unused wire carried forward at each step. These choices realize all six permutations. The switch settings give the identity, either adjacent transposition, their two ordered products and the product of all three.

If $b=1$, terminate on three right vertices adjacent to two new ordinary left vertices, a $`K_{2,3}`$ accepting exactly one occupied input. Otherwise choose $d=2$ when $b$ is even, and $d=3$ otherwise. Divide the inputs into groups of $d$. Give each group its two- or three-wire network with one output to each of $d$ smaller instances of size $3b/d$.

Of the $3b$ inputs suppose exactly $b$ are occupied. Traverse the groups in any order and number their occupied wires consecutively from zero. Send number $i$ to child $`i\bmod d`$. Within one group the indices are consecutive and there are at most $d$ of them. Thus the child choices in that group are distinct, so a permutation implements this request. Exactly $b/d$ wires go to each child. The induction ends with one at each terminal. Each stage uses at most $k$ two-wire switches, and there are at most $`\log_2 b`$ stages. The number of vertices is $`O(k(1+\log b))`$. Every vertex has the required original degree and the network is connected. The proof of connectedness is inductive since every top group meets every child.

For an outside example take any loopless cubic graph on $2b$ vertices, including parallel edges. Use its $3b$ edge labels as the ties and its vertices as outside right endpoints. The complete input is simple even with parallel edges outside, since the corresponding ties are distinct. Each of their third wires enters a different port of the network. All ties thereby belong to one connected instance. Exterior feasibility in this construction is exactly ordinary perfect matching of the chosen graph.

## Reading the certificate

The check `routed`, added in `5de6a707`, uses only the component and its entry set. The current slots must be degree-two right vertices and every other vertex must have degree three. To remove a two-wire switch, demand that its two input slots have identical pairs of neighbors. Each neighbor must have one other right endpoint. Require the two output endpoints to be distinct and of current degree three. Delete the switch. Those endpoints are now slots. A terminal is checked directly.

For a binary layer pair all slots by equal neighborhoods. For a ternary layer, exactly one third of the slots must initially be singletons and the rest paired. After removing the initial switches, each singleton must pair uniquely with one output of a still unused initial switch. Remove this second switch. Exactly one of its outputs must now pair with the remaining first output. Remove this third switch. Its two outputs and the unused second output form one group of three. Keep the groups distinct throughout. These checks read the generated layout because the second switch sees one original input, the third sees a wire of the first and one of the second, and every new receiving slot has exactly one incoming wire.

After stripping a layer, require exactly $d$ connected components with exactly one output of each group in each. Recurse on those components. Each accepted check records the structure used by the induction. This test is polynomial by direct neighborhood scans and component searches. It neither needs nor claims to recognize every flexible component. The implementation can also succeed with a particular deletion when this sufficient test fails.

## Full checks and costs

Run `python3 -B experiments/check_routed_contacts_on_numbered_two_prime_rows.py` at `5de6a707` with no argument, then separately with `large`, `negative` and `physical`. The [checker](../experiments/check_routed_contacts_on_numbered_two_prime_rows.py) uses seed 1361. The [shared printer](../experiments/check_disagreement_of_adjacent_public_matching_charges.py) accepts a smaller even torus side here. The existing default is ten. A side of six supplies eighteen distinct eligible edges for at most eleven inputs and retains the same simple cubic incidence and apparent one-hot tables. In particular each field copy is connected, and each control uses its own input and output indicator groups there. All names, signs and row orders are scrambled. Only the check after reconstruction sees the original mapping.

At the graph level the test permutes each shore independently three times at $b=2,3,4,6,8,9,12,18,27$. The largest projection has 621 endpoints per shore. All recursive certificates pass. The six- and nine-port cases also exhaust all subsets of the required size. These graph checks do not generate large signed formulas for every $b$.

The six-port positive has the complete four-vertex outside graph. Six ties, sixteen vertices per original shore and 193259 signed clauses give the following comparison.

* Every pair of the six ports can be occupied. The earlier subset procedure also succeeds. The new choice activates outside edges zero and five in printing order. All 21542 variables satisfy both the input and the inverse-ordered clauses.
* Keep that same outside graph, but put a switch on just the first two wires. Send the first output and unswitched wires two and three to one terminal, the other output and wires four and five to the second. The inside is still connected. Precisely pairs $(2,3)$ and $(4,5)$ both occupy two places at the same terminal and fail. The other thirteen port sets admit completions. On the actual 144947-clause order the proposed exterior matching selects an impossible pair. Its checked completion declines, while the previous subset search succeeds. This finite tie-breaking observation is for the stated implementation. The exact obstruction to universality is independent of that choice.

At $b=9$, use 27 ties and 153 vertices per shore. The candidate has 126 ordinary left and 135 right vertices. The previous cap is exceeded because

```math
                  \binom{27}{9}=4686825>1847945 .
```

On both actual 1847945-clause streams the receiver recovers 459 switches. The old enumerator stops at its cap.

* The positive outside graph consists of two nine-cycles joined in corresponding order. Nine matched pairs restore all 205944 original names, including all internal gates and private alphabet letters. The selected outside labels in zero-based order are 2, 5, 7, 11, 14, 16, 18, 19 and 22.
* For the negative outside graph give a central vertex three bridges to three disjoint odd fragments. In each fragment use a triangle and double the edge opposite the bridge endpoint. Add four separate pairs each joined by three parallel edges. This is still one connected input through the flexible component. Each bridge is required to match its odd fragment, impossible at their common vertex. The exterior search obtains eight matched pairs on eighteen vertices. The earlier [odd-fragment obstruction](matching-after-contracting-signed-exact-cover-components.md) is used here as a control.

Both positive assignments went through the [actual lead checks](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#the-two-verifier-calls-and-the-first-rows) under both public forcing signs. The smaller one yielded $P(2)$ values 36391960797 and 237477273396. The larger one yielded 246610657662 and 54626000830. Both used $`Q=2^{38}`$, and the nonconstant direction passed too.

On any covered YES use the previous canonical split of the full word to obtain the two addresses for the same print. With dense length $`B=Q^{80}`$ and chain length $K=B^2$, their charges in half-chain units are at most $`649B/2^{20}`$ each. Even with the overhead $D$, the physical weights are at most $`649KB/2^{21}+D`$, below the [public verifier threshold](verifying-a-public-pair-without-a-supplied-lift.md#which-verifier-to-run) of $(KB+8D)/8$. Both pass. This gives deterministic polynomial production and verification, with a polynomial clock also on a NO. Full expansion is analytical. The two raw marker settings and two forcing signs are tested literally on the shortened hub control. There are 3144952 rows with threshold 393119. All eight individual calls passed with maximum weight 371202. The claim is confined to this matching family. It supplies no general SAT producer.

[RotatingPortLoads](../lean/RotatingPortLoads.lean) at `4686721f` contains `route_injective` for two numbers with distance smaller than the modulus, `balanced` for the exact number receiving each residue, and `external_count` for the two degree counts and the exterior matching balance. In Lean 4.19 with Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` run `lake env lean --trust=0 -DwarningAsError=true RotatingPortLoads.lean`. Each reports `propext`, `Classical.choice` and `Quot.sound`. The switch implementation, recursion, recognition, matching and signed lift are justified separately.
