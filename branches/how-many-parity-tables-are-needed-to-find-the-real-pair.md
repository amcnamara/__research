# How many parity tables are needed to find the real pair?

December 17, 2026. BIAS, family 947, r1880. The [four-question calculation](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#an-exact-program-on-the-actual-words) gives a way to recover a real pair from the signed formula. Every shared parity must have the same expectation even across tables with different bases. I tried to compress this calculation using arbitrary dense measurements or to run it with accuracy better than the required separation advantage. The following example limits both approaches.

## Exact on each small collection, exponentially accurate on the whole collection

Use the [genuine two-word generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$. Write $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$ for the old length, and $`\epsilon=\sqrt k/m`$. Fix the correction cap $h$. On some allowed signed prints at every sufficiently large size the following hold. Constants can be taken uniformly as the size grows.

A table of rank $q$ means a probability distribution on the answers to $q$ binary linear questions about the **two full physical strings jointly**. Include every parity in their span and its correct value on each answer. Signs and affine constants are harmless. Include the usual complete gates for inequality by taking pairwise XORs then an OR chain, if desired. They have constant values at each chosen address in the construction below.

1. Any specified collection containing at most $`2^{a n}`$ masks, for a sufficiently small absolute $`a>0`$, admits **exact** nonnegative rational tables agreeing on intersections. Count the masks in the full spans. Give every printed clause zero violation probability on both words. The outer guard is zero, both endpoints are nonzero and the $`2k`$ full hits are distinct. The two words differ. Include the tables needed to score every permitted cut. In a common feasible solution no cut separates with probability above $`1/2+C_h\epsilon`$. The same bound holds for any mixture. One may first read the whole signed input and then choose the collection.
2. Even if every rank up to $`a n`$ is requested, the answers can pass the same local checks and agree on **every intersection** to within $`\exp(-\Omega(n))`$ in total variation, with the same scale of cut bound. The agreement error is exponentially below the desired gap.
3. For the first statement one may also require a single positive semidefinite matrix on any specified $`2^{a n}`$ parity indices with entries given by the corresponding difference moments. A common mass-one signed **integer** solution of the overlap equations exists supported on the positive entries of the rational tables. An extension of this kind exists even after choosing an individual positive answer. We distinguish such tables from actual joint probabilities on all the sites.

Without the cut bound one can pin any one usable measured address throughout the first statement, including the wrong ones. The low score uses a mixture over addresses. It does not condition on a particular differing array coordinate. A coordinate found to differ **on the actual pair** is already a solution to the separation problem.

The number of masks needed to force the genuine law up to orientation by such explicit tables is thus $`2^{\Omega(n)}`$. Conversely all rank-four tables on the two old assignments cost $`2^{O(n)}`$ masks and isolate the one old solution by inversion. The rest can then be computed using the layout if supplied. The lower bound allows the layout to be supplied as well. It does not exclude efficiently manipulating a much larger implicit collection, solving the clauses directly or giving a different proof of an advantage.

## The old clauses before hiding any positions

Start with $N$ three-valued variables. Each constraint forbids one tuple on seven distinct variables. Take $`M=C N`$ independent uniform scopes and uniform forbidden tuples, with $C$ a sufficiently large fixed integer. With high probability the instance is unsatisfiable since the expected number of solutions is $`3^N(1-3^{-7})^M`$. With high probability every set $U$ of up to $`s=\lfloor\gamma N\rfloor`$ constraints meets at least $`11|U|/2`$ variables, for sufficiently small fixed $`\gamma>0`$. Indeed for $`t=|U|`$ and $`j=\lfloor 11t/2\rfloor`$, the union estimate at that size is at most
```math
 \binom M t\binom N j(j/N)^{7t}
 \le (C_1\sqrt{t/N})^t .
```
Sum first to $`\sqrt N`$ and then to $s$. Fix any such instance. The total number of occurrences is linear. Later we copy names with large fanout.

Write $`V(U)`$ for the touched variables. For a set $S$ of at most $`s/10`$ observed variables, take the largest maximizer $`C(S)`$ of
```math
             5|U|-|V(U)\setminus S|,\qquad |U|\le s ,
```
and put $`W(S)=S\cup V(C(S))`$. Every maximizer has size at most $`2|S|`$ by comparison with the empty set. Unions of two fit under the cap. The objective is supermodular, so the largest maximizer exists. It increases with $S$. Indeed for $`S\subseteq T`$, the increase in the objective on enlarging a family of constraints is at least as great with $T$ pinned as with $S$ pinned. Union and intersection of the two maximizers therefore maximize for $T$ and $S$ respectively. In particular $`|W(S)|\le15|S|`$.

For any nonempty $U$ outside $`C(S)`$ of size at most $`s/2`$,
```math
             |V(U)\setminus W(S)|>5|U|.
```
Otherwise adjoining $U$ contradicts largest maximality. More than $`3|U|`$ variables outside $`W(S)`$ occur just once in $U$, by counting the seven incidences per constraint. In particular some constraint has at least two such private variables. This also applies throughout the removal of $`C(T)\setminus C(S)`$. Every constraint wholly on $`W(S)`$ already belongs to $`C(S)`$.

### Compatible local probabilities

Independently for each forbidden tuple $f$, choose seven independent uniform nonzero coefficients in $`\mathbb F_3`$ and impose
```math
                 \sum_{i=1}^7 a_i(x_i-f_i)=1 .
```
This is an auxiliary choice in the proof. Every satisfying local tuple avoids $f$. Every tuple other than $f$ has positive probability of passing. With one nonzero difference we can get sum one. With two or more we can get every field value since two independent nonzero summands already have full sumset.

For fixed coefficients, use the uniform solution of these equations for $`C(S)`$ on $`W(S)`$, projected to $S$. The laws are consistent. To extend from $`W(S)`$ to $`W(T)`$ for $`S\subseteq T`$, peel off the extra constraints by their private variables and assign in reverse order. Each new equation has an as yet unused variable, so the count of extensions is positive and independent of old values. Start from the empty system for existence. Consequently, after averaging the auxiliary choices, the support at $S$ consists of precisely those patterns extending to a solution of the original forbidden-tuple constraints in $`C(S)`$. In particular any function on $S$ vanishing on this support has a short-degree derivation over **every** field. On the at most $`15|S|`$ variables of $`W(S)`$ expand over all assignments. A nonzero term must contain a forbidden tuple and follows by multiplying its violation. In Boolean one-hot indicators use also the constant-size domain equations. The degree is $`O(|S|+1)`$ with no bound on the number of terms.

There are also signed integer weights on that same support, of mass one and consistent on overlaps. For one rational system take fixed ternary coefficients as above. Denominators are powers of three. For a second, offer only two symbols at every site. On scopes where the forbidden tuple is still available, impose the opposite binary parity to it. Ignore other scopes. The same extension argument gives dyadic probabilities. Take a common denominator for each finite family and combine the two numerator arrays by Bézout. Both supports lie in the preceding real support.

### Why the real moments are positive together

For fixed coefficients use additive ternary characters on at most $`s/40`$ sites. The mean of the quotient of two characters is zero or a phase of modulus one, from uniformity on an affine space. A phase means that the ratio is constant with that value. For any three characters their supports together fit under $`s/10`$. Consistency therefore makes the nonzero relations transitive and makes their phases compose. The matrix of means of ratios is a sum of rank-one positive blocks. This proves positivity at once on the whole list. Averaging the coefficients preserves it. By expanding in characters it applies to any functions each depending on at most $`s/40`$ sites. Positivity on separate small principal blocks alone would not prove this step.

## Returning to the physical two words

Use one Boolean activation $g$ in the old part of the print. In a logical circuit encode each ternary variable with three indicators and its domain clauses. Compute each forbidden-tuple check by binary gates and impose it when a logical activation bit is set. This makes the on setting impossible. The off setting has a fixed simple lift, for instance using the first symbol at every site. Copy high-fanout names with chains of equivalences. Pad short logical clauses with fresh logical bits in all polarities, assigning them fixed values in the lift. There are $`O(N)`$ names and clauses of bounded occurrence, all ternary on distinct names. Each logical name has a specified value as a Boolean function of at most seven ternary variables for either activation. A clause on these intended values is either automatic or follows from its one underlying constraint. The domain checks are automatic on the ternary alphabet.

Use the [majority construction and private coins](false-addresses-in-the-leading-space-of-a-signed-clause-walk.md#a-hard-old-branch-with-a-single-real-setting) of `5d8a3e9ec`. The details that matter for this application are as follows.

* Represent each logical bit by the majority of three physical bits. Each literal is a conjunction of the three same-sign pair disjunctions. Distribute a logical clause into 27 clauses of length six and split each by the private path
```math
 (a\vee a'\vee u),\quad(\neg u\vee b\vee v),\quad
 (\neg v\vee b'\vee w),\quad(\neg w\vee c\vee c').
```
  The three pairs have the order displayed. Require $g$ to imply that each pair in the root activation triple contains a one. At $`g=0`$ force the whole chosen off lift including the triple bits and private path bits, by separate implications. Use one fixed path extension per clause. Give this block free fillers at $`g=1`$ and fix them to zero otherwise. Pad short physical clauses in all polarities. Thus the only actual setting has $`g=0`$ and is unique.
* For a formal on reading set the logical activation to one. In each triple independently, two positions have the logical value. One uniformly chosen exceptional slot takes either a private fair coin or a fixed fair bit with equal probability. Distinguish choosing the substitution from later evaluating the private coins. For the path, let $`A,B,C`$ be the three intended logical literal values. Use $`u=\neg A,w=C`$, and $`v=C`$ if $b$ is ordinary or $`v=\neg A`$ otherwise. One middle clause enforces the logical clause, and the rest hold. If both $a$ and $c$ are exceptional and fixed true, instead assign one uniform path position a private coin, earlier positions zero and later ones one. Then the whole path holds. The additional root pairs hold whenever the activation triple has two ordinary ones.
* A **raw** position here means a triple position or a private path position. Its substituted value is constant, a signed logical bit or a private coin. A coin is used in only one raw position. Every raw position has an absolute positive probability of becoming such a coin. Each opportunity involves at most two triples and one path, and each triple participates in a bounded number of opportunities by bounded occurrence. Thus for some constant $`\alpha>0`$, a fixed raw mask of weight $j$ misses all coins with probability at most $`\exp(-\alpha j)`$. Greedily retain a constant fraction of the positions with disjoint opportunities.

Choose $`N=\Theta(n)`$ sufficiently small as a fraction of $n$ to allow a positive fraction of fillers and an optional disjoint unique payload on at most $`n/4`$ old positions. The fixed off lift and the payload give an ordinary proper unique old formula. Use the [same full-rank filler substitution](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#keeping-the-readings-on-the-signed-print). Choose the raw measurement matrix onto on the fillers. Set the **outer** guard, all its markers and private positions to zero. Fix all $`26k`$ measured aggregate bits at any proposed string $z$, with a canonical splitting among their raw measurements. Solve for pivot fillers, keeping the other fillers zero and the payload at its actual word. No payload value is supplied to the reader. Compute every physical gate and alias and take the two array endpoints.

Before choosing the majority substitutions, every binary mask $p$ on these two complete signed strings now reads a constant depending on $z$ plus the XOR on a raw mask $`R(p)`$ independent of $z$. Indeed each chain before the powers is affine with a fixed linear part. The raw answers and powers are constants at $z$, and all subsequent chains have nonzero coefficients only on these retained names. All inequality XORs between corresponding sites are constants. In particular $`R`$ is linear. After the majority substitutions an answer has the form
```math
               c_p(z)+f_p(X)+J(p)\cdot u
               \quad\text{over }\mathbb F_2,
```
where $X$ consists of the ternary variables, $u$ of private coins, and $`f_p`$ is an XOR of logical readings. This representation is additive in $p$. For any preselected list of $`\exp(o(N))`$ masks, except with exponentially small probability, every listed mask satisfying $`J(p)=0`$ has $`|R(p)|\le d`$ where $`d=\lfloor\lambda N\rfloor`$ and $`\lambda>0`$ is sufficiently small. The same holds for sufficiently small exponential list rate. This estimate also applies to lists chosen after seeing the print. The majority substitutions are part of the mathematical proof, independent of that print.

## A table on one span

Include every mask in the requested span $V$ in the preceding test. The union of the raw supports of $`V\cap\ker J`$ has size at most $`2d`$, since a uniform member uses each site in that union with probability one half. Its logical readings therefore involve a set $`S_V`$ of at most $`14d`$ ternary variables. Use their local law, evaluate all the zero-coin questions, and answer the other questions using uniform independent free directions. More precisely the answer is uniform over extensions of the specified linear functional on $`V\cap\ker J`$ to all of $V$. This works because the image of the private coins in the dual of $V$ is exactly the annihilator of that kernel. It also describes evaluation by taking any extension of the local ternary pattern and then uniform coins.

The construction is consistent on every tested inclusion. The sets of underlying variables are nested and restricting uniform extensions to a smaller subspace gives uniform extensions of the corresponding kernel data there. Equivalently, each answer character has mean zero for $`J(p)\ne0`$, and otherwise exactly the expectation from its own ternary support. Thus all intersections agree. Every original clause is true in its local table. For a clause, include in the local expectation the bounded set of inputs needed by its intended logical values, extending the support if necessary. All their required complete scopes are respected and the private-bit calculation holds for every coin value. The same is true of padded clauses and gate chains. The nonzero endpoints, distinct hits and any desired late checks hold by taking a usable $z$.

### A common positive matrix and integer weights

For a specified list of characters include their pairwise sums in the good-mask test. Separate classes according to $`J(p)`$. Different classes have moment zero across them. In a class pick one representative $r$. The functions given by the signs of $`p+r`$ depend on at most $`7d`$ ternary variables each. Their pairwise products give exactly the required difference moments. Use the simultaneous positivity proved above in each class. This is the positive matrix for the whole list, including arbitrary dense combinations of its entries.

The integer assertion needs extra work. Uniform private coins would introduce factors of two even in the ternary law. Fix the proposed address. The dyadic law extends by the ordinary uniform-coin construction and still has dyadic entries on the required support. For a second system take the ternary law for fixed coefficients, with denominators powers of three. Denote expectation on compatible small scopes by $L$. Use $`q=\lfloor a n\rfloor`$ as a rank cap. Include all pair differences of the requested masks in the good-mask test.

For every class of masks with the same coin label choose one reference $r$, using zero in the zero class. Write $`\sigma_p`$ for the sign at mask $p$ with coins set to zero. It is a signed product of factors $`1-2b`$ with each bit $b$ a function of at most seven ternary sites. Expand this product for $`\sigma_r`$, keeping terms of order strictly below $q$ in the factors $`{-2b}`$. Call the result $`H_r`$. Use the following moments in every table, followed by ordinary Walsh inversion.
```math
                 M(p)=L\big(H_r\,\sigma_{p+r}\big).
```
Each summand uses at most $`7q+7d`$ sites. The constant moment is one. All shared marginals agree.

To check support, fix a table $V$ and group its inversion sum by coin class. In one nonempty class choose $`p_0`$ in the table. Its contribution before normalization, for a proposed answer $`\beta`$, is
```math
 (-1)^{\beta(p_0)} L\left(
 H_r\,\sigma_{p_0+r}
 \sum_{v\in V\cap\ker J}(-1)^{\beta(v)}\sigma_v
 \right).
```
The inner sum vanishes unless the kernel answers are correct. All its sites together fit in $`S_V`$. For each term of $`H_r`$ use the local law on its sites together with those of the other two factors. Every resulting pattern on $`S_V`$ is in the real support. Hence an unsupported response has entry zero, also in this signed construction.

To check denominators, extend the local ternary laws to a **signed** measure on the entire ternary cube with denominators powers of three. Use the tensor basis with constant one and the two single-symbol indicators for symbols one and two on each coordinate. Prescribe the given moments on small supports and zero on larger ones. Expanding the third indicator as one minus the first two gives the asserted extension by integer operations. Its expectations on small scopes equal $L$. Therefore $`M(p)`$ agrees modulo $`2^q`$ in $`\mathbb Z[1/3]`$ with the extended expectation of $`\sigma_p`$. Indeed the omitted terms of the reference sign are divisible by $`2^q`$. Walsh inversion of the latter expectations on $V$ is the pushforward of the signed measure with coins zero and already has only powers of three in the denominators. Inversion divides by at most $`2^q`$, so the new table entries too are in $`\mathbb Z[1/3]`$. We have two compatible systems supported on the positive cells, one dyadic and one with odd denominators. Clear each set of denominators and use Bézout on the resulting masses.

### Fixing a live response

Even after fixing a single positive cell on $V_0$, every requested table can be filled on the original support, consistently, with nonnegative rational weights and also with signed integral weights. Here and below take all sums of a constant number of requested masks in the good-mask test. In particular use all of $`V+V_0`$ for every $V$.

Choose a supported assignment on $`S_{V_0}`$ producing the specified zero-coin answers. Fix an extension to $`W(S_{V_0})`$ satisfying $`C(S_{V_0})`$. Solve for pivot coins giving the required remaining answers. Their values are affine in the logical bits and the remaining coins. On every further mask this adds a linear combination of masks in $`V_0`$ and a constant. Thus the zero-coin calculation still applies. For example any mask with zero residual coin label is now represented by an original zero-coin mask in $`V+V_0`$. The union bound of $`2d`$ raw sites applies to this entire subspace. Use adjusted representatives for differences between two arbitrary requested masks as well.

Choose the residual equations, their coefficients and the binary symbol subsets **once**, common to all further domains. As in the unconditioned case the fixed ternary equations and their average play different roles. For each newly needed small domain $T$ work in $`C(S_{V_0}\cup T)`$ with the old closure fixed. On the remaining sites choose the ternary linear equations so as to avoid each residual forbidden tuple. Drop constraints already satisfied by the fixed sites. For the dyadic version restrict the remaining sites to two symbols, again ignoring any unavailable forbidden tuple. Every extra constraint has private sites as in the same peeling proof, so the extension counts are independent of the previous assignment and the laws agree. Their supports project into the original positive support, by the closure characterization there. On a smaller span the restricted law again uses the same fixed closure and projects the larger support, since the adjusted raw supports are nested. Use free coins for the nonnegative rational systems and the preceding truncated-sign construction on the remaining coins for the odd-denominator system. All these domains fit under $`s/10`$ by making $`a,\lambda`$ sufficiently small. These new weights need only stay on the previous support. They need not equal the conditional probabilities of all the original tables.

## One print and all the cuts

For scoring, take the same uniform measured parameters as in the [one-average calculation](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#the-simultaneous-cut-estimate), conditioning on distinct hits and nonzero endpoints. The selector substitution is chosen independently of the parameter before scoring. For each cut include the span of the combined ordinary parity on the two words and the at most $`2h`$ positions of the correction in the two words. There is no need to include the two ordinary parities separately to score the cut. In their sum the common positions cancel identically. Thus all cuts together need just $`2^{O_h(k^4)}`$ masks, even if the sampler assigns positive probabilities to many more cuts. The score is the same in any extension of this table.

Here are the quantifiers for choosing the late data. With probability tending to one the majority substitution passes the good-mask check for all raw restrictions of up to $`2h`$ individual positions and their sums. This test precedes the late data. Each early position has a fixed raw linear part. All late positions have zero raw part at the fixed parameters. For each such substitution and support, average its queried early readings with the local real law **before** applying the low and high estimates. This is a bounded conditional average independent of the late choices at each parameter. No common probability law on all ternary variables is used. The ordinary array mask is fixed, and the conditional mean of the correction sign still depends on the ordered visible hits and has value one when none changes. The local average uses no high matrix information beyond the visible readings already allowed. Hence the same interpolation and ordinary-group estimates apply. The resulting upper bound on every cut holds except on a set of late data of probability tending to zero, uniformly in this substitution.

Use Fubini and Markov. Fix late data passing the common checks and the genuine local promise, such that at least half of the substitutions pass the preceding simultaneous estimate and raw checks. This is possible since the common and normalization checks fail with probability tending to zero and the genuine local promise has probability bounded below. Call these substitutions good for scoring.

Now specify **any** collection as above after seeing the print, adding the required sums. The mask test fails with exponentially small probability for the unconditioned substitution under a sufficiently small rate $a$. Pick one substitution good for scoring passing every test in the collection. The table constructions hold at every retained address, so the mixture gives the exact statement. For integral weights choose any single retained component. For a positive response choose a retained component giving it positive mass. The conditioned construction then stays on the support of the mixture.

Finally start with the common law on substitutions good for scoring. For each requested span individually, condition this law on its own good-mask check. This costs $`\exp(-\Omega(n))`$ in total variation even after the first conditioning. Average the real tables over the resulting substitutions and over the same address law. Each table meets its tests exactly. Any two restrictions to their common span agree whenever using the same passed substitution, so the intersection errors are $`\exp(-\Omega(n))`$ uniformly over **all** choices of the two spans. The cuts retain the same upper bound. No joint positive matrix on every parity is being asserted. A single matrix on **all** masks with entries given by sums of masks would force a genuine distribution by Walsh diagonalization.

## Consequence for the attempted algorithm

The attempted algorithm was to solve a linear feasibility problem on adaptively selected parity measurements, verify proposed words and return one differing position. The full system recovers the words. The obstruction shows why a compact explicit subsystem cannot certify the larger advantage on all its feasible points. The same holds for every candidate mask menu, including one chosen after unrestricted preprocessing. The ordinary public parity still attains the known scale on the usable addresses. The estimate does not say that a solver must return the bad feasible point, or that a proof has to enumerate its tables. In the empty-payload version one can instead try the two guards off and verify the resulting two assignments by the [direct procedure](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#how-a-proof-or-a-reader-can-escape). In particular an unrestricted algorithm can beat the bound there.

This uses the private-coin lift from [the leading-space obstruction](false-addresses-in-the-leading-space-of-a-signed-clause-walk.md#exposing-high-weight-differences). The [separate average certificate bound](when-an-average-address-gain-is-hard-to-certify.md) treats real Fourier cost before fixing a measurement draw. The construction here asks for exact overlap, signed integer support and conditional extension on one print. It does not infer global positivity from agreement of the individual blocks.

## Check of the odd-denominator step

[ParityIntegralSupport.lean](../lean/ParityIntegralSupport.lean) checks the following integer calculations with Lean 4.19.0 and mathlib.

* Scale the signed extension of the ternary laws by a common power of three. `integral` proves divisibility of each proposed Walsh numerator by the table size for arbitrary shared class labels, sign reference products and rank cap. The product expansion has the claimed remainder even for a reference of unbounded support.
* `support` allows one local reweighting per short term and coin class. It needs agreement on those products with **each** mask in the class and an incompatible kernel answer at every nonzero local weight. The union bound on the underlying sites in the proof above gives one such scope. Take any extension of that local law to whole strings, putting arbitrary fixed values outside. Use a common scaling for these local laws and the signed extension. The missing kernel answer supplies the translating mask. The lemma proves cancellation of the entire forbidden numerator.
* `table` takes Walsh orthogonality and divisibility and obtains integer weights with exactly the specified common moments and all the certified zeros. `masses` checks the final Bézout coefficients simultaneously usable for all tables.

The formal check covers these implications. It assumes rather than constructs the local reweightings, and does not formalize the graph expansion, hiding substitution or separation estimate. Run from the project root with the sibling mathlib checkout.
```sh
export LEAN_PATH=$(printf '%s:' "$(pwd)"/../math/.lake/packages/*/.lake/build/lib/lean)
~/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean --trust=0 -DwarningAsError=true lean/ParityIntegralSupport.lean
```
