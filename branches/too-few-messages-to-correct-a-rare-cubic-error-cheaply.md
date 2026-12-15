# Too few messages to correct a rare cubic error cheaply

[The same order holds at mean error below the silent rate by any fixed fraction](two-forward-runs-charge-an-imperfect-cubic-reply.md). The output comparison uses two forward runs because an imperfect correction can change the cost of the reversed wires.

The [fully supported classical record](correcting-a-fully-supported-noisy-cubic-answer.md#registers-and-protocol) permits a cheap exact reply when its noise is very small. How many actual deliveries does that require? The answer changes even if each message register can be arbitrarily large.

Fix $h$ independent fair bits, in order on a line, and use them as the variable coordinates of $w$ with leading coordinate one in $`\mathbb F_{2^{h+1}}`$. A public uniform binary functional $a$ asks for $`S=(-1)^{a(w^3)}`$. The first site has both a fair pad $U$ and $`T=USZ`$, with independent noise $`\Pr[Z=-1]=q`$, $`0\lt q\le1/2`$. The private sites emit signs whose product must equal $S$ exactly. There is no rejection. Each public mask has a fixed schedule, arbitrary finite work, local isometries with environments retained, and arbitrary prior entanglement independent of the private data. Grant exact local gates. Count at most $`t\ge1`$ actual messages per cut in total, counting both directions and every crossing.

Use the same receiver cost as in the [unlimited exchange](correcting-a-fully-supported-noisy-cubic-answer.md#reverse-charges-on-a-correlated-input). For each mask and cut group the two sides, purify the actual conditional input with reference $R$, and sum $`I(M:R\mid B)/2`$ over deliveries of $M$ to a receiver holding $B$. Use bits, average masks, then sum cuts. Write $C$ for this cost. Local processing on either side is free for that cut.

Let $`L(s)`$ be the infimum of the same half information on a **single** AND with uniform law on $`00,01,10`$, at most $s$ deliveries, Bob answering with worst-case error at most $`1/3`$ on all four inputs. Then
```math
 C\ \ge\ \frac{21}{128}\,L(t+1)
 \left(\frac12\lfloor h^2/4\rfloor-\frac56-2(h-1)\right).
 \qquad (1)
```
In particular the extra scale is quadratic in the line length divided by the number of messages, under the following preprint premise. The logarithmic version below does not require that premise.

* Grant [Yao and Zhou v2, Theorem 1.1](https://arxiv.org/pdf/2609.39328v2#page=4) as an external preprint bound $`L(s)=\Omega(1/s)`$. [Definitions 2.7 to 2.10](https://arxiv.org/pdf/2609.39328v2#page=8) use an individual transmission, the full input reference, the factor one half and a measured answer at Bob. A distributed product of signs needs a conversion.
* Alternatively [Braverman, Garg, Ko, Mao and Touchette v1, Lemma 7.1](https://arxiv.org/pdf/1505.03110v1#page=34) gives the order $`1/(s\log^8(2s))`$ with the **maximum** over laws on those three corners in [Definition 4.16](https://arxiv.org/pdf/1505.03110v1#page=23). Uniform puts at least one third the mass of any such law at every point. Concavity below transfers the bound at cost a factor three. If both parties need the answer, send Bob's final bit back. On the charged distribution in our exact conversion it is identically zero. An alternating convention can also be enforced by adding at most one constant message per delivery. These changes preserve the indicated order.

With the preprint premise, the optimal cost as $h$ grows, uniformly when $`\log\min(t,1/\sqrt q)=O(h)`$, has order
```math
 \Theta\!\left(h^2\max\{1/t,\sqrt q\}\right).
 \qquad (2)
```
For example, with $`q=2^{-h}`$ and $`t=h`$ the cap costs order $h$ bits, compared to order $`h^2 2^{-h/2}`$ without a cap. Even the older lower bound separates these prices. At $`q=0`$ a silent guess suffices. The discontinuity for exact correction at fixed positive cap comes from the fourth AND input.

## Which distributions can pay for the protocol?

For an original delivery with sender remainder $A$, purity gives
```math
 I(M:R\mid B)=H(M\mid B)+H(M\mid A).
```
Both conditional entropies are concave in the physical input for a fixed protocol. Thus if the original probability law dominates a mixture with weight $p$, its cost dominates $p$ times the corresponding average of costs. The residual cost is nonnegative. No mixture index goes to the original players.

In embedding new inputs we sometimes keep extra registers containing coherent copies of classical labels or a local control. They are untouched during the original protocol. If $`D_B,D_A`$ are these receiver and sender spectators and $`R'`$ is the new reference, then
```math
 I(M:R'\mid B D_B)\ \le\ I(M:R'D_BD_A\mid B).
 \qquad (3)
```
Apply strong subadditivity separately to the two conditional entropies in the difference. The right side is the original charge before halving, provided tracing all spectators and $`R'`$ gives the intended physical input. The direction of the inequality matters. There is no independence assumption on a pad and a word after conditioning.

## A whole inner product inside one cut

Fix $a$ and let $`u,v`$ be the prefix and suffix at cut $j$. The exponent is quadratic over the binary field by linearity of squaring. Let $r$ be the rank of its cross term. On the suffix take a complement of the right kernel, of dimension $r$. On this complement take a subspace of dimension $`d\ge\lceil r/2\rceil`$ on which the suffix polar form vanishes. Indeed a binary alternating form splits into symplectic pairs and a radical. Keep one from each pair and the whole radical.

Write $V$ for the inclusion in a basis of this subspace. On each suffix coset with representative $`v_0`$,
```math
 S(u,v_0+Vz)=s(u)(-1)^{X(u)\cdot z},\qquad s(u)=S(u,v_0).
```
The exponent difference is linear in $z$ after subtracting its value at zero, including all contributions from the suffix quadratic. Its coefficient $`X(u)`$ is affine and onto by the choice of complement. Trivialize its fibers by an affine right inverse plus a kernel offset. Thus one fixed coset and one fixed offset give a rectangle indexed by $`X,z`$, and these rectangles partition the physical input words with equal sizes.

Take $`d\ge3`$, $`m=d-2`$, $`D=2^d`$. Put $m$ ordinary AND inputs $`(x_i,y_i)`$ on the two sides with product law $`\mu_0^m`$, where $`\mu_0`$ is the three-corner law. For each fixed binary invertible matrix $G$, coset, offset and sign $g$, use local maps
```math
 X(u)=G(x,1,0),\qquad z=G^{-{\mathsf T}}(y,0,1),
 \qquad U=g\,s(u),\quad T=g.
 \qquad (4)
```
The original players see only their specified registers. Keep $`x,y`$ as local spectator copies. Their purifying reference makes the effective law diagonal. All charged pairs satisfy $`x\cdot y=0`$, so all tags are correct. On **every** pair of binary vectors, the physical answer times $`s(u)`$ equals $`(-1)^{x\cdot y}`$. This uses full support of the original law even when the simulated pair contains $`11`$.

Average the fixed choices uniformly for the cost comparison. The two extra bits make both arguments nonzero. Invertible maps act transitively on nonzero vector and covector pairs with pairing zero, by extending the vector to a basis of the kernel and appending a vector of value one. Hence each charged input is uniform on
```math
 N=(D-1)(D/2-1)
```
pairs in its rectangle. The pad is fair at every such pair. The physical law therefore pays for this mixture at weight
```math
 p=(1-q)N/D^2\ge 21/128 .
```
Without the two extra bits the all-zero pair alone has probability $`3^{-m}`$ even after a random linear change of coordinates, against $`4^{-m}`$ under independent uniform coordinates. The elementary [inner product self-reduction comparison in Pankratov, Section 3.4](https://people.cs.uchicago.edu/~laci/students/pankratov-phd.pdf#page=154) motivates checking randomization. The condition here concerns the actual correlated law and its receiver cost.

## From two output signs to one answer

Fix the choices in (4). Multiply Alice's output product by $`s(u)`$ locally. Coherently copy this corrected sign to Bob in a single further message $M$, leaving a copy at Alice. Bob combines it with his product. On $`\mu_0^m`$ the two local signs agree with certainty. They may both be random. Conditioning on either laboratory gives $`H(M\mid A)\le0`$ and $`H(M\mid B)\le0`$, since measuring the retained sign there predicts the basis value of the copy exactly. By the charge identity and nonnegativity the extra fee is zero. It is still a physical delivery. This gives an exact inner product answer with at most $`t+1`$ messages.

There is also a direct coherent return. Use Bob's local control $c$ initialized in equal superposition, replacing $y$ by $`cy`$ in (4). Keep $c$ and the original inputs. After the original protocol, phase by the two local answers and the correction $`s(u)`$, run backwards and undo the local embedding. A Hadamard on $c$ then gives $`x\cdot y`$ exactly. There are at most $`2t`$ messages. On the charged law the effective distribution averages the two control cases, still paying $p$ after the same randomization. At the end of the forward original circuit its product phase is constant on each classical input component. It can equivalently act on an external purification of that effective law, leaving all physical wire marginals unchanged. The [reverse identity](correcting-a-fully-supported-noisy-cubic-answer.md#reverse-charges-on-a-correlated-input) therefore applies with all spectators provisionally external. Inequality (3) pays each actual wire in either direction. This route gives (1) with $`L(2t)/2`$ in place of $`L(t+1)`$. It never substitutes a product distribution for the actual initial law.

## Splitting the message ledger

Grant the coordinate argument of [Braverman et al., Lemmas 3.10 and 4.18](https://arxiv.org/pdf/1505.03110v1#page=23). Here a **single** inner product answer suffices. For coordinate $i$, generate all other three-corner pairs in superposition with purifying copies, as input-independent shared entanglement. All other ANDs vanish. Hence the parity of all ANDs is exactly the desired answer for every value of the fresh pair, even $`11`$.

Write $`R_k`$ for both input reference registers of coordinate $k$. Give the idle references with $`k\lt i`$ to Bob and those with $`k\gt i`$ to Alice. Leave them untouched. The cost before halving on a delivery to Bob is $`I(M:R_i\mid B R_{\lt i})`$. For Alice it is $`I(M:R_i\mid A R_{\gt i})`$. The state used in either expression is the same product-input execution, because only ownership of untouched references changed. Sum by the chain rule in opposite orders for the two directions. The total is the original inner product cost. In particular the coordinate protocols cost at least $`m L(t+1)`$ together for the single-copy conversion. No input-dependent resource has been supplied to any AND instance.

Use $`m=0`$ for $`d\lt3`$. At each cut we have $`m\ge r/2-2`$. The [cross-rank estimate](what-it-costs-to-read-an-orthogonal-sign-across-a-cubic-cut.md#the-whole-line) and its [independent check](the-cost-of-reversing-a-noisy-cubic-answer-at-every-cut.md) give
```math
 \sum_{j=1}^{h-1}\mathbb E_a r_j
 \ \ge\ \lfloor h^2/4\rfloor-5/3.
```
Indeed for smaller dimension $`\ell`$ every nonzero vector there has injective polar derivative on the opposite space. Its annihilation probability is $`2^{\ell-h}`$, so the expected dimension deficit is at most $`(2^\ell-1)2^{\ell-h}`$. Summing the geometric series gives the stated loss. Combining this with (3), (4) and $p$ proves (1).

## Stop the repeated returns at the cap

For $`t\lt4`$, a single forward prefix pass suffices with the last site giving the answer, at most $`\binom h2`$ bits. Otherwise choose
```math
 k=2\min\{\lfloor t/4\rfloor,\lceil1/(2\sqrt q)\rceil\}.
```
Use exactly the [repeated rotations and prefix returns](correcting-a-fully-supported-noisy-cubic-answer.md#exact-correction-by-repeated-returns) with angle $`\pi/(2k)`$. Every cut sees $`2k\le t`$ deliveries. Correct guesses cancel in pairs and incorrect guesses rotate to the orthogonal coin. On both passes in step $i$, the probability of a nonblank is
```math
 e_i=(1-q)\mathbf1_{\{i\ {\rm odd}\}}\sin^2(\pi/(2k))
       +q\sin^2(i\pi/(2k)).
```
Since $`qk^2=O(1)`$, every $`e_i=O(k^{-2})`$. The message entropy bound gives
```math
 C\le (h-1)\sum_{i=1}^k(2H_2(e_i)+h e_i)
    =O((h^2+h\log k)/k).
```
This upper, (1), the preprint bound and the [unlimited exact lower bound](the-cost-of-reversing-a-noisy-cubic-answer-at-every-cut.md) prove (2). A cap on expected deliveries would require another argument.

## Checks and limits

[The signed embedding replay](../experiments/an_and_query_inside_the_noisy_cubic_return.py) starts with field degree three, mask $`2`$, rows in order $`1,0`$. The four coherent deliveries each cost $`1/3`$ bits versus $`0.4045627476\ldots`$ when controls are placed in the original reference. The two-copy test enumerates all $`20160`$ changes of basis in dimension four. Its controlled mixture has peak density ratio $`256/105`$ versus $`71.111\ldots`$ without the two extra coordinates. The degree eleven mask $`45`$ has four rectangles and $`840`$ occupied signed atoms. An opposite-direction pair of parity wires costs $`4/9`$ each, split as $`1/9+1/3`$ in the respective chain orders. A shared random sign makes the final copy have entropy one at zero charge. With $`h=64`$, $`q=2^{-14}`$ the upper estimate reaches $`78.973`$ bits rounded upwards at $`256`$ deliveries.

[Lean checks](../lean/CappedCubicAND.lean) cover the orbit-size constant, both charge substitutions, the reference telescoping sum and the spectator comparison given entropy monotonicity. The quantum reductions and external AND bounds are mathematical premises outside that file. This is a receiver-information result. It gives no class implication.
