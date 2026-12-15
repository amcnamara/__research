# Eliminating private endpoints of two parity selectors

December 15, 2026. Family 947. [The public reader](../experiments/contract_private_parity_endpoints_before_phase_selection.py) finds an original zero or certifies exclusion in deterministic polynomial time under the following promises on one of the old readings.

* Use the [mixed activation map and maximal measured triples](two-parity-selectors-and-one-shared-passive-site.md#what-can-be-read). At most two sites select in each endpoint component. There is no bound on the number of passive sites or on the total deletion budget.
* The measured product span has zero affine part. Every individual arm can be removed without reducing the span.
* A passive site in a component $D$ is an endpoint for selectors from at most one other component. Different passive sites in $D$ can belong to different external components.

The input is the physical dimension and the quadratics, with arbitrary invertible affine input mixing and any spanning output mixture. No orientation, elimination order or generating support is supplied. We use no Horn promise for the algorithm. Even **one** passive site per component that can be used by selectors from two other components suffices for the [3-SAT reduction](two-parity-selectors-and-one-shared-passive-site.md#a-clause-and-its-repetitions), where the deletion budget grows.

Grant the [two-site phase algorithm](two-parity-selectors-and-one-shared-passive-site.md#two-sites-give-binary-implications), the [arm removal test](when-every-selector-arm-can-be-removed-separately.md), and ordinary gate substitution as in Eén and Biere, [SAT 2005, p. 4](https://cca.informatik.uni-freiburg.de/papers/EenBiere-SAT05.pdf#page=4). The point requiring proof is that the rank and incidence promises supply a function for each passive site and permit a **simultaneous binary decision** after elimination.

## At most one edge per sign towards a given component

Write a product as $`[x_i=b](x_u+x_v+e)`$ over $`\mathbb F_2`$. Fix a selector $i$ and a target endpoint component $D$. For each sign $b$ let $`W_b`$ be the span of the unsigned incidence vectors of the endpoint pairs used by that sign in $D$. The coordinate $i$ is excluded, even if it lies in $D$.

These spaces intersect trivially. A common nonzero vector would give two sums of products with the same quadratic part. Their difference is affine and has this nonzero vector on the endpoint coordinates, since exactly one trigger includes the constant one. This violates the affine premise.

Delete the whole arm of sign $b$. The remaining products span the original ones. Compare only the quadratic coefficients of $`x_i x_j`$ for $`j\in D`$ distinct from $i$. The terms selecting $i$ contribute the opposite space. Any other contribution must select $j$. Thus a vector of $`W_b`$ belongs to the opposite space plus the subspace of even vectors supported on selectors in $D$ other than $i$. Evenness follows by taking the difference of two sums of edge vectors.

The latter subspace is zero unless $D$ has two selectors distinct from $i$, in which case it is a single line. So there are no internal products, and any direction that occurs has a target with exactly two selectors. Each sign space has dimension at most one by trivial intersection. Since each triple has only one product, this gives at most one edge **per sign**. If only one sign occurs its endpoints must be the two active sites of $D$. If both occur their two distinct edge vectors differ by the active pair. Thus they run from the two active sites to one common passive site.

## The entire contact between a pair of components

Group the products by the unordered pair of components they meet. Quadratic monomials are disjoint between groups. Every product participates in a quadratic dependence since its arm can be removed. In such a dependence, a selector sending two edges to a passive site must use both together. The cross monomial with that passive site cannot be cancelled from the other direction. Thus each participating selector contributes exactly the two cross monomials towards the target's active sites, as would a single edge.

Cancellation now requires both reverse selectors and then both forward selectors, just as on the four-product square. Both components therefore have two active sites. Every nonempty group has exactly one nonzero quadratic dependence, the sum of its whole group. That sum vanishes as a polynomial by the affine hypothesis.

Fix a direction from $`C=(u,v,\ldots)`$ to $`D=(y,a,\ldots)`$ with the active sites first. A selector $i$ in $C$ sends either one product or two. Write their respective forms as

```math
\begin{aligned}
 &(i+\ell_i)(y+a+e_i),\\[0pt]
 &(i+\ell_i)(y+z_i+p_i),\quad (i+\ell_i+1)(a+z_i+q_i),
 \qquad e_i=p_i+q_i .
\end{aligned}
```

The double sum equals the first form plus $`a+z_i+q_i`$. The linear coefficient at a passive site has no possible reverse contribution. Therefore the two selectors in this direction must either both send a single edge, or both send double edges using the **same** passive site $z$. In particular there are at most two passive sites per unordered group, even before applying the privacy hypothesis.

Put $`r_C=\ell_u+\ell_v`$, and define $`r_D`$ from the reverse direction by the same convention. The linear coefficients of $`u,v`$ in the full sum give $`e_u=e_v=r_D`$, and conversely. The constant terms give zero for the sum of $`p_u+p_v`$ over doubled directions, naming the source sites separately for each direction. Indeed the baseline constants sum to $`r_Cr_D+r_Dr_C=0`$ and the extra pair of $q$ values has the same sum as the corresponding pair of $p$ values. The possible groups have four, six or eight products.

## Binary decision and a physical word

Take one parity variable per component. On this contact let $`s_C=u+v+r_C`$ and $`s_D=y+a+r_D`$. These are literals of those variables, with contact-dependent signs.

For single edges $`s_D=1`$ prescribes the entire pair $`(u,v)=(\ell_u,\ell_v)`$. For double edges the selected equation at $i$ prescribes

```math
 z=y+p_i+(1+i+\ell_i)s_D .
```

Equality of the two prescriptions is exactly

```math
 s_Cs_D=p_u+p_v .
```

This is a binary exclusion or two units. Given any realizing active values, one expression recovers $z$. Every such recovery can be used together because of privacy. With two doubled directions the two conditions coincide, and the two private values are restored separately.

Add the binary parity implications for single directions and exclude any simultaneous requests for different active words, just as for two-site components. A satisfying parity vector allows the requested word, or either word of the chosen parity if none was requested. The restored values then satisfy the original products. Conversely every solution respects every implication. This gives a deterministic polynomial algorithm, using at most quadratically many binary clauses in the measured list. No enumeration over all passive values is needed.

The implementation accepts a slightly more general sufficient check. In each ordered group fix the first target bit to zero by complementation, and try the two target parities and four active source words. Solve the selected endpoint equations by propagation on a graph, saving one filling. Uniformly complementing the target and its private values preserves all these equations. For each target parity the tested set of source words must be empty, all four, both words of one parity or a singleton. The proof above ensures that test passes. The code rejects a shared passive site before treating these tables as independent. It tries the old readings, tests a positive return on the physical rows and concludes exclusion only from a fully applicable test. As usual, the coordinate recovery guarantee is for legal mixed activation maps.

## Measured comparisons

[The checker](../experiments/check_two_selectors_with_arbitrarily_many_private_contacts.py) at `ea1a102e5` tests all $6400$ sign choices on the four directed shapes, fixing the first endpoint in each active pair by name. Of those, $208$ have zero affine part. The $16$ squares allow eight active words each. The $64$ six-product groups allow ten. Among the $128$ eight-product groups, half allow twelve and half allow four. The last shape is an algebraic test without a promised single deletion per component. In fact two doubled directions cannot fit that promise. In each direction at least one selector would be undeleted and its low product could not retain both corners. Omitting two products from the one circuit would lose rank.

To make the deletion cost explicit, replace every arc of the two implication cycles in [the earlier comparison](two-parity-selectors-and-one-shared-passive-site.md#checks-on-the-receiver) by a double direction with its own passive site and one single reverse direction. Take offsets zero, use the two arc disabling words from the square and delete each component's second active site. Each double loses one corner from the undeleted low trigger. All other corners remain admissible at reference zero. The retained products span the missing one. As before each new indicator must lie on an existing scope, and the only quadratic options are zero or the measured product, by evenness of the cross monomials in its group. Thus the $66$ retained indicators close to exactly $72$ on both signs. Every component selects on both signs towards another, so the [safe replacement criterion](removing-components-before-guessing-hidden-parity-sites.md#safe-replacements) requires all five deletions in that reading. Both signs survived $80$ separate random translations and permutations each.

Add $64$ new active pairs sending double directions to the common vertex of the two cycles, with fresh passive sites there. A leaf can meet either target parity by taking its own disabling parity, so this preserves the decision. The resulting $210$-site readings have a component with $66$ private sites, rank $350$ and $69$ required deletions. The tests on $840$ measured corners use $1229$ or $1228$ binary clauses. This is a test on the measured lists.

For a sharing control the two contacts at one passive site leave $24$ or $4$ of the $64$ settings of the six active bits, according to the offset difference. Giving them separate passive sites leaves $28$ in both cases. Reuse the actual signed three-inequality ring files at `a926de39b`. Split each passive site in two, keeping all old active incidences. Use a low value equal to the offset for each private site and delete the second active site in each of the six components. This allows one corner to be omitted per group as above. The old and new generating lists can differ in which corner is omitted.

Both rings have minimum six deletions in the displayed reading with the one-per-component cap. The three sources of the double directions must be touched because both signs are present. A clean target would satisfy every incoming endpoint equality at its reference values by the same safe replacement lemma, since the affine part is zero. One of the two source selectors is undeleted. Its low trigger needs a retained corner on that scope by the cubic coefficient. Both target endpoints would have to be high, which still satisfies the equality. Thus the target needs a deletion too. The split turns the impossible ring into a possible one. The relaxed ring stays possible.

The [masked-input reader](../experiments/reading_triangle_components_before_a_physical_pin.py) is called on just the dimension and the mixed equations. The count comparator is [safe substitution](../experiments/safe_substitutions_before_guessing_hidden_parity_sites.py) after the same recovery. “Outside” means the private-site test abstains, with the prior solver supplying the comparison.

| Mixed test | Bits | Rows | Result of private test | Binary clauses | Prior cases |
|---|---:|---:|---|---:|---:|
| Double implications | 7518 | 8486 | NO | 13 | 1024 |
| Changed arc | 7518 | 8486 | YES | 12 | 18 |
| Shared ring | 6276 | 7091 | Outside, prior NO | — | 4096 |
| Split ring | 10473 | 11802 | YES | 12 | 1 |
| Relaxed shared ring | 6276 | 7091 | Outside, prior YES | — | 54 |
| Relaxed split ring | 10473 | 11802 | YES | 12 | 1 |

The two shared input digests agree with the prior inputs. All positive outputs passed every physical row. One fully affine input with linear output mixing gave a checked positive word on $346$ bits and $401$ equations via the general chart. The comparison concerns a restricted input class and gives no class separation.

[Lean](../lean/OneEdgeInEachParityArm.lean) proves `rankOne` from the subspace hypotheses, `functional` for one direction's bit and `privateProjection` for their joint existence. On Lean 4.19.0, trust zero, only `propext` and `Quot.sound` occur. The subspace hypotheses and the global reconstruction are justified above.

```sh
PYTHONPATH=experiments python3 -B experiments/check_two_selectors_with_arbitrarily_many_private_contacts.py
root=$PWD
cd /Users/amcnamara/Workspace/math
lake env lean --trust=0 -DwarningAsError=true "$root/lean/OneEdgeInEachParityArm.lean"
```
