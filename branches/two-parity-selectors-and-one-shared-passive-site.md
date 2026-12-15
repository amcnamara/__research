# Two parity selectors and one shared passive site

December 15, 2026. Family 947. On the [public activation map](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision), one passive endpoint in a component can carry the information that separates a binary phase test from a full 3-SAT instance.

* With at most two **sites** per endpoint component, zero affine part and individually dispensable arms, there is a deterministic polynomial-time algorithm for a physical zero or exclusion. No deletion bound is needed.
* With at most two **selectors** and one additional passive site per component, the same problem is NP-hard. This holds even with zero affine part, individually dispensable arms, and at most one deletion per component in an eligible generating list. The total deletion budget grows linearly in the construction.

Both statements concern the actual word. Grant the previous [two-selector search](when-two-selectors-share-a-parity-component.md), [safe replacements](removing-components-before-guessing-hidden-parity-sites.md#safe-replacements), [rank test](when-every-selector-arm-can-be-removed-separately.md) and [one paid selector reduction](after-every-singleton-and-selector-test-the-word-can-still-encode-sat.md). That last reduction uses components with three selectors. The binary comparison uses Aspvall, Plass and Tarjan, [Information Processing Letters 8 (1979), pp. 121–123](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf), on the derived implications. A finite constraint-language classification by itself would leave the incidence, spanning and orientation requirements unchecked.

## What can be read

The input gives the ambient dimension and mixed quadratic equations, with invertible affine input changes and linear output mixtures preserving the equation span. Use the [old readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md) and take the maximal list $H$ of forbidden corners in each recovered cubic span. The promises refer to one of at most six readings. All questions about existence are equivalent and a solution lifts. Work over $`\mathbb F_2`$. Each occupied triple has exactly two forbidden corners. They agree at the selector $i$, there taking value $s$, and differ at both endpoints $`j,k`$. Their indicator sum is a product

```math
 [x_i=s](x_j+x_k+e).
```

The equation sets that product to zero, excluding both corners. The endpoint graph joins $j$ and $k$. Include isolated selectors. An endpoint that never selects is passive. Write $Q$ for the span of the products after identifying sites in all roles. Its intersection with affine functions must be zero. Deleting all products of any **single** selector and sign, called an arm, must preserve $Q$. For the lower bound also require a generating list $`F\subseteq H`$ spanning the cubic equations with a reference vector and deletion set such that every corner of $F$ agrees with the reference at most once outside the deletion set.

## Two sites give binary implications

There are no internal triples. Group rows by the unordered pair of components they meet. Their quadratic monomials are private to this pair. If a product occurs, individual arm removal requires a dependence containing that product. Its two cross monomials must each occur again. The unique triple for this selector and target pair has already been used. Thus the only possible other occurrences select in reverse. This excludes singleton components and forces both reverse selectors. Each reverse row requires the other forward selector in turn.

On two pairs there are now four products, one for each selector, and their quadratic parts sum to zero. Their entire sum vanishes by the affine hypothesis. Denote by $`L_C`$ the two-bit word disabling both selectors in component $C$ in this contact. Translate each bit by its disabling value. For the translated pairs $`(u,v),(y,a)`$ the products must be

```math
 u(y+a),\quad v(y+a),\quad y(u+v),\quad a(u+v).
```

Indeed the four possible extra constants inside parentheses multiply four different variables and cannot survive summation.

Introduce one Boolean variable $`t_C`$ for the actual parity on each pair. Whenever the parity at the other end of a contact disagrees with that end's disabling parity, the word at this end must be exactly $`L_C`$. Add the binary implication that this forces its parity, and forbid every pair of simultaneous requests at the same component that prescribe different words. These are all the constraints. A satisfying parity vector determines a word at each requested component. Use either word of the chosen parity elsewhere. Every product vanishes because a failed endpoint equation requested the disabling word.

[The reader](../experiments/six_trigger_contacts_with_one_shared_passive_site.py) checks completeness of each two-bit request directly. It solves the resulting 2-CNF with at most quadratically many clauses in the measured list. Under the map promise it can try every reading in polynomial time, skipping an unsupported shape. It returns exclusion only on a complete set of implications and checks a lifted positive result against all supplied equations.

## Six products with one passive site

Use a phase pair $`P=(u,v)`$ and a component $`D=(y,a,z)`$ in which only $z$ is passive. Given bits $`e,t`$, print both forbidden corners on each of these six products for the moment.

```math
\begin{aligned}
 i(y+z+t),\qquad (1+i)(a+z+e+t) &\qquad (i=u,v),\\[0pt]
 y(u+v),\qquad (a+e)(u+v).&
\end{aligned}
```

For $`T=y+a+e`$ the two products at $u$ require the signal

```math
 z+y=t+(1+u)T .
```

The other four give precisely the additional requirement that $u=v$ if $y$ or $a+e$ is one. This covers every case in which $T=1$. If $T=0$ and both are zero the signal holds for either value of $v$.

Let two distinct phase pairs meet this same $D$ at the same $e$. With both offsets $t=0$, a value $T=1$ forces equality of the first phase bits. At $T=0$ the signal is independent of both phase bits. With offsets zero and one, equality of the two expressions for the signal forces $T=1$ and unequal first phase bits. All these conditions suffice if we take the two entries of each phase pair equal. Nothing else will require them to differ.

## A clause and its repetitions

Use a proper 3-SAT source with three distinct variables per clause, as in the [earlier construction](after-every-singleton-and-selector-test-the-word-can-still-encode-sat.md#data-and-prior-comparison). For a clause make four private phase pairs $`P_0,\ldots,P_3`$. For the literal at position $j$ false at $b$, attach a fresh $`D_j`$ to $`P_{j-1},P_j`$ with $e=1+b$ and both offsets zero, for $`1\le j\le3`$. The source bit is represented by $y+a$. Thus the two first phase bits must agree if the literal is false. A fourth component joins the first and last pairs with $e=0$ and offsets zero and one respectively. It forces the first and last phase bits to differ. Consequently at least one literal is true.

For repeated occurrences of the same source bit connect their active pairs in a directed cycle. Add one dummy pair when there are just two occurrences and use no cycle for a single occurrence. On each arc use the four products from the two-site comparison with disabling words $00$ at the tail and $01$ at the head. A tail parity one forces head parity one. Thus all parities for the same variable coincide. When they coincide, $y=0$ and $a$ equal to the common parity satisfy every arc. The dummy uses the same convention.

Conversely use these settings from a satisfying assignment. Set both entries of the first phase pair to one and change both to zero at one true literal, staying zero thereafter. Set the fourth component's active bits to $01$. Every passive bit is now given consistently by its two signal equations. This constructs an actual word on the old sites.

## The measured list and the hidden budget

No pair of components interacts twice, since a cycle using arcs has length at least three. Each square uses its four private quadratic monomials. The six-product contact uses a cycle on the six distinct cross monomials

```math
 uy,\ uz,\ ua,\ va,\ vz,\ vy .
```

Each product uses two consecutive monomials, including wraparound. Its only quadratic dependence with the other five is their full sum. That sum is identically zero because the first four sum to $`(u+v)(y+a+e)`$ and so do the last two. This proves zero affine intersection globally. An arm hits at most one row per cycle of either kind. Such deletions preserve all ranks.

Use reference zero. Delete the second site of each phase pair, the bit $a$ of each occurrence and dummy, and $z$ of each fourth component. Keep every corner with at most one undeleted zero, obtaining $F$.

* On the four-product arcs all corners qualify. A low trigger can only be at a deleted site and each endpoint pair contains a deletion.
* In a six-product contact only the low trigger at $u$ loses a corner. Its endpoints are $`a,z`$ with precisely one undeleted. Keep the corner in which that endpoint is one. The high trigger at $u$ has an equality on $y,z$ whenever neither is deleted, because then $t=0$. The deleted $v$ can trigger either way. A low reverse trigger can occur only at a deleted $a$.

Recover the one missing indicator by adding its retained partner to the sum of the other five products. Hence the retained corners span all printed corners. Conversely any new corner in the span would have to use an occupied triple by its top monomial. Its difference with one printed indicator on that triple lies in $Q$, by cancelling all top monomials in pairs. Only two cross monomials of that contact are available on the triple. Every element of $Q$ uses evenly many cross monomials per contact. With zero affine intersection this permits only zero or the printed product. The measured list is exact.

For $m$ clauses this uses $20m$ sites plus two per dummy and two idle initial positions to protect the first plane in the public readings. There are $8m$ deletions plus one per dummy. Duplicate every original clause if necessary to ensure at least two occurrences per used variable. Then this budget is necessary in the displayed reading. Each phase pair has both signs on outgoing products. Each occurrence and dummy has both signs at $a$ on the cycle. Each fourth component receives inconsistent requirements on $y+z$ if the incoming endpoint equations must always hold. None permits a [safe replacement](removing-components-before-guessing-hidden-parity-sites.md#safe-replacements), which any component without a deletion would permit. The same argument survives individual bit translations.

The reduction uses polynomially many physical bits and equations by [the original construction](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision). Even an algorithm required to output a word only on covered YES inputs in a known polynomial time could be used on the constructed instances by verifying its result within that time. No fixed-budget hardness or general complexity separation follows.

## Checks on the receiver

[The checks](../experiments/check_binary_phases_and_shared_passive_inputs.py) use signed source `a926de39b`. For one clause false at $000$ the $`2^{20}`$ old words give multiplicities $`32,32,80,32,64,80,208`$ for the seven nonzero parity triples ordered by increasing little-endian value. This also obstructs any exact existential 2-CNF representation on those three bits. Coordinatewise majority preserves a binary clause, even after taking witnesses for auxiliary bits, but the three singletons have excluded majority. The $88$ retained corners close to $96$. For seven and eight distinct forbidden source corners the measured ranks are $`343,392`$, with respectively $`56,64`$ deletion sites and no safe components. These are direct old-list tests. On the larger lists the checker eliminates one top monomial per occupied scope before testing every other corner.

The binary solver agreed with exhaustive truth on $200$ translated and permuted square lists, including five exclusions. An instance with an affine input change and linear output mixing with $204$ physical bits gave a checked zero through the general reader. The remaining four controls used the [masked print](a-physical-request-through-many-pins-and-mixed-parity-proofs.md#when-a-physical-column-is-too-large), with randomly permuted physical bits, shuffled equations, and only $F$ printed. The receiver took the dimension and rows alone. It recovered the maximal list, ran the binary test, then used a finite fallback if needed. This fallback enumerates the two-site components when their union meets every triple, leaving at most a binary clause per scope. The prior comparator is the [safe-substitution solver](../experiments/safe_substitutions_before_guessing_hidden_parity_sites.py) with the number of visible components as budget.

| Received system | Original bits | Rows | Verdict | Public test | Prior cases |
|---|---:|---:|---|---:|---:|
| Two implication cycles | 2061 | 2346 | NO | 20 clauses | 1024 |
| One changed arc | 2061 | 2346 | YES | 19 clauses | 81 |
| Three inequalities | 6276 | 7091 | NO | 64 cases | 4096 |
| One relaxed inequality | 6276 | 7091 | YES | 18 cases | 54 |

All positive returns passed every original row. The fallback retains exponential cost. The two-selector bound by itself does not control how often the same passive site can convey a phase.

[Lean](../lean/SixTriggersWithOnePassive.lean) proves `signal`, `same`, `opposite` and `threeGuards` at Lean 4.19.0 with `--trust=0 -DwarningAsError=true`. The first and last are axiom-free. The other two report only `propext` and `Quot.sound`. This checks the local truth identities. The rank, budget, wiring and physical transfers are the arguments above.

```sh
PYTHONPATH=experiments python3 -B experiments/check_binary_phases_and_shared_passive_inputs.py
root=$PWD
cd /Users/amcnamara/Workspace/math
lake env lean --trust=0 -DwarningAsError=true "$root/lean/SixTriggersWithOnePassive.lean"
```
