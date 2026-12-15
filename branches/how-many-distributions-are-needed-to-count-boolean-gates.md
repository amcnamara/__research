# How many distributions are needed to count Boolean gates?

**SIZE stays open.** A fixed-distribution obstacle for the Fusion method persists when each test must be an actual gate with its entire Boolean computation paid for. More strongly, consider any list of distributions over Fusion witnesses. Allow the proof to see the whole candidate circuit before picking a distribution from the list. For gate budget $`s\ge n^{1+\epsilon}`$ at fixed $`\epsilon>0`$, a successful counting proof in the model below needs $`2^{\Omega_\epsilon(s)}`$ distributions. This holds for every Boolean function on $n$ inputs. On SAT we can make the same obstruction while agreeing on **all** complete affine packets, rejecting every NO instance and using a fixed decision function. Charging only gates true on the witness input changes the problem.

## The counting rule and the gap in the earlier objection

For a Boolean function $f$, write $`X=f^{-1}(1)`$ and $`Y=f^{-1}(0)`$. A witness is $`(x,F)`$ with $`x\in X`$. The semi-filter $F$ is an upward-closed collection of subsets of $Y$, containing $Y$ and excluding the empty set. A signal $g$ has trace $`[g]=\{y\in Y:g(y)=1\}`$. We require that $F$ accept the traces of the literals true at $x$. The ordinary exact convention also rejects the opposite literals. The basic barrier works with just acceptance. The strengthened SAT test below uses the exact convention.

A binary AND of $`g,h`$ has a **loss** if
```math
[g],[h]\in F,\qquad [g]\cap[h]\notin F.
```
It has an **active loss** if also $`g(x)=h(x)=1`$. In a circuit over binary AND, OR and both signs of the inputs, the absence of active losses propagates acceptance to every gate true at $x$, by induction in topological order. For OR, use upward closure. Thus any circuit computing $f$ has an active loss for every witness. Shared subcomputations count once. Arbitrary internal negations are allowed in SIZE. Producing both rails of every gate costs at most two binary gates per original binary gate by De Morgan duality. Negating an internal signal exchanges the rails. We use free input literals and count binary gates. Adding all input negations costs at most $n$.

A list $`\mathcal L`$ passes the **ordinary counting rule** at budget $s$ if for *every* candidate with at most $s$ gates, some law $`\nu\in\mathcal L`$ makes the loss probability of each of its ANDs less than $`1/s`$. A union bound would disprove existence of a correct circuit. The requirement includes wrong candidates. The result below is about this sufficient proof rule. It does not require every proof by contradiction to consider any particular wrong candidate.

[Oliveira, August 2018, Definition 6, Lemma 3, Theorem 6 and Appendix A](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/approximation-method-fusion-note.pdf#page=11), following Razborov, obtains the bound $`8n+8`$ for fixed probabilistic counting over arbitrary pairs of sets. The discussion on page 12 gives the candidate-dependent alternative explicitly. The [formalized cylinder sampler](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Fusion/Sampling.html) draws a full random truth table. Neither argument there charges a small circuit for realizing each sampled pair. The pair-cover characterization of [Cavalar and Oliveira, definitions and Theorem 3](https://arxiv.org/pdf/2503.14117) is a separate, integral comparison. We address the cost of the sampled gates and the amount of adaptation in counting.

## A compact sampler independent of the function

Pad the input by fixed zeros to a power of two $N$ between $n$ and $`2n`$. For sufficiently large $n$, take a linear binary code of length $`m=32N=64h`$ and relative distance at least $`1/8`$ encoded by $`O(n)`$ wires of XOR. This uses [Drucker and Li, v1, Corollary 3.14 and the text immediately after](https://arxiv.org/pdf/2402.00378v1#page=16). Split each high fan-in XOR into a tree, paying for its wires. Write $`c(z)\in\{-1,1\}^m`$ for the signed codeword, taking bit one to sign one. Set $`q=4m=256h`$. For a mask $`a\in G=(\mathbb Z/q)^m`$ use the high byte
```math
j_a(z)=\left\lfloor \frac{\langle a,c(z)\rangle\bmod q}{h}\right\rfloor.
```
At each of the two centres $`t\in\{0,64\}`$ take a test $T$ that includes bucket $t$ and is contained in the three buckets $`t-1,t,t+1`$, read cyclically. Denote the latter set by $`W_{a,t}`$. We also use $W$ for its trace when applying $F$.

For a fixed witness, call $a$ bad for survival if for some centre $`t=j_a(x)`$ either $`W_{a,t}\notin F`$ or $`Y\setminus W_{a,t}\in F`$. Crucially this definition precedes the choice of the implementation of $T$. On a bad mask, if the circuit contains the test and has no active loss, then $`[T]\in F`$. Consequently the second alternative holds and $`[\neg T]\in F`$ too. Call simultaneous acceptance of a trace and its complement a conflict. Paying for $`T\land\neg T`$ makes a conflict an ordinary loss.

**At least one mask in 512 is bad for each witness.** Translate $a$ to $`a+c(x)`$. At $x$ this adds exactly 64 buckets. At any $`y\in Y`$ the score change before reduction is
```math
\langle c(x),c(y)\rangle=m-2\,\mathrm{dist}(c(x),c(y))\in[-64h,48h].
```
Thus no $y$ can belong to both $`W_{a,0}`$ and $`W_{a+c(x),64}`$. If $`j_a(x)=0`$ and neither state is bad, acceptance of the first forces acceptance of the complement of the second, a contradiction. The score of $x$ is uniform since a single coefficient is a unit. Exactly $`1/256`$ of the starting states have bucket zero, and translation is a permutation. This proves the claim.

A fixed mask can be implemented in linear size. To see the cost, write $`c_i=2b_i-1`$. Subtract the hardwired constant sum of the weights and double the weighted bit sum. Split the binary expansions of the weights into blocks of $`\lfloor(\log_2 m)/2\rfloor`$ columns. There are boundedly many blocks. In each, group input bits by the block's constant value. Count each group by carry-save addition in linear total size. A full adder replaces three bits in a column by a bit and a carry, reducing the total number of bits by one until two words remain. The final ripple addition costs at most linear in that group's size. Multiply the resulting counts by their block constants, shift and add. This costs $`O(\sqrt m\log^2 m)`$ per block even by school arithmetic. Retain the low $`\log_2 q`$ bits. Taking the high byte and testing the two windows costs a constant more. Unary complements in this construction just use both rails.

A uniform mask followed by a uniform AND slot among a common $`O(n)`$ slots therefore hits every witness with probability $`\Omega(1/n)`$. Unused slots may count as misses. The distribution on circuit descriptions is independent of $f$. This gives an inverse-linear barrier with actual small gates. The exact constant of the unrestricted pair argument is not asserted.

## Reusing one computation through a long walk

Independent copies would pay linear size per trial. The following reuse makes the charge constant per visited mask once the initial circuit fits. All circuit choices here can be nonuniform. There is no efficiency assumption on a proof choosing its witness law.

**Generators.** Apply the same binary encoding theorem to $m$ input bits, obtaining $`32m`$ outputs. Replace each XOR by addition modulo $q$. Write the resulting integer row vectors modulo $q$ as $`v_j`$. Their reductions modulo two give the original binary matrix, including multiplicities along different paths. Choose a list $R$ of $`O(\log q)`$ residues with
```math
\left|\mathop{\mathrm{avg}}_{r\in R}\exp(2\pi i r b/q)\right|\le 1/2
\quad (b\ne 0\bmod q).
```
Independent uniform entries work with positive probability by bounded-variable concentration on both components and a union bound over the nonzero residues. We can choose the list size a power of two with $`D=32m|R|`$ a square, enlarging the sample bound by a constant factor. Use all $D$ labelled increments $`r v_j`$ with equal weights.

For a nonzero frequency vector modulo $q$, divide integer representatives by their largest common power of two. Some coordinate of the resulting vector is odd. The binary distance of the second code implies at least an eighth of the rows have odd product with that vector, hence have nonzero product modulo $q$ with the original frequency. It follows by the character basis that the mean translation operator $M$ on $G$ has norm at most $`15/16`$ off constants. This is the small-bias argument for abelian Cayley graphs. The lifting matters for the Boolean cost. On input $z$, *all* the generator scores are computed from $`c(z)`$ with $`O(m)`$ modular additions followed by $D$ constant multiplications, in $`O(n\log^3 n)`$ binary gates.

**Sampling.** Start with a uniform mask. Take $`T_0`$ increments labelled by successive vertices of a stationary walk on a constant-degree expander on these $D$ labels. Use the lazy version of [Hoory, Linial and Wigderson, Construction 8.1 and Theorem 8.2](https://www.math.ias.edu/~avi/TALKS/expander_course.pdf#page=65), with eight added loops. It has degree 16 and absolute nonconstant norm $`\lambda<1`$ bounded away from one.

For any fixed witness, let $P$ be diagonal on masks with value $`2^{-1/2}`$ on bad states and one elsewhere. Write $`U_i`$ for the translation by increment $i$. Each $`P U_i P`$ has norm at most one. Write $J$ for uniform averaging on masks. Since $`M=(15/16)K+(1/16)J`$ with $K$ a contraction, the average has norm
```math
\|PMP\| \le 15/16+(1/16)\|PJP\|
\le 1-1/(16\cdot1024)=\rho.
```
Indeed, $`\|PJP\|`$ is the mean square of the diagonal of $P$.

Use [Jeronimo, Mittal, Roy and Wigderson, v2, Theorem 3.6](https://arxiv.org/pdf/2209.07024v2#page=18) on these operators. For clarity, on the product of the label and mask spaces let $B$ be block diagonal with blocks $`PU_iP`$. The label walk $A$ decomposes as $`\lambda A'+(1-\lambda)J'`$, with $`A'`$ contractive and $`J'`$ averaging the labels. Since $`\|J'BJ'\|\le\rho`$, expansion of the three factors gives
```math
\|ABA\|\le 1-(1-\lambda)^2(1-\rho)=\theta<1.
```
In the average walk product there are $`\lfloor(T_0-1)/2\rfloor`$ disjoint triples of that form. Taking its matrix coefficient between constant unit vectors averages the product of the diagonal weights along the walk, with half weight in the exponent at each endpoint. If $`K_0`$ counts the bad visits among all $`T_0+1`$ states, including both endpoints, we get
```math
\mathbb E\,2^{-K_0}\le \theta^{\lfloor(T_0-1)/2\rfloor}.
```
Markov's inequality gives constants $`a_0,b_0>0`$ such that the chance of fewer than $`a_0T_0`$ bad visits is at most $`2^{-b_0T_0}`$ for sufficiently large $`T_0`$. This argument uses the walk on generator labels. The increments need not be independent.

**Circuit.** Split the walk into blocks of at most
```math
u=\left\lfloor \epsilon(\log_2 n)/8\right\rfloor
```
increments. There are at most $`D16^u`$ possible such walks, counting all prefix lengths by a geometric sum. Precompute the modular score displacement for each by adding its last generator to its parent's value, with fan-out to all extensions. Store the high byte at each prefix. The table costs $`O(n^{1+\epsilon/2}\log^2 n)`$ gates. The table entries are signals evaluated on $z$.

Within the actual hardwired walk, use one exact modular addition per block to carry the start score to the next block. For each visited mask add just the **high bytes** of the starting score and the appropriate table entry modulo 256. Ignoring the carry drops the exact byte by zero or one, including at wraparound. Accept approximate bytes $`t-1,t`$. This meets the small and large windows even though the implemented predicate can depend on the preceding walk. Every visit costs boundedly many new gates, and the exact additions cost $`O((1+T_0/u)\log n)`$ in total. The full count including initialization and the two tests per state is
```math
O_\epsilon(T_0)+O(n\log^3 n+n^{1+\epsilon/2}\log^2 n).
```
All tests can feed one output by a binary tree. A random walk fixes a circuit before seeing the witness. No random bits are supplied at its execution.

## Consequence for adaptation

Take $`s\ge n^{1+\epsilon}`$ and $`T_0=\lfloor c_\epsilon s\rfloor`$ for a sufficiently small positive constant. Use at most $`s/4`$ gates in the test part for all large $n$. For each witness, the probability of **no ordinary loss** in this part is at most $`2^{-\Omega_\epsilon(s)}`$. This holds separately for each witness even if the number of possible witnesses is doubly exponential. By averaging and a union bound, for any list of at most $`2^{c'_\epsilon s}`$ laws with $`c'_\epsilon>0`$ sufficiently small, some circuit leaves mass below $`1/4`$ with no loss for **every** listed law. At least one gate for each law has loss probability greater than $`1/s`$. The gate can depend on the law. The same proof works if one only requires a fixed positive mass of survivors, by changing the cutoff.

Equivalently, indexing a sufficient list takes $`\Omega_\epsilon(s)`$ bits. The sampler itself uses $`O(n\log n+T_0)=O_\epsilon(s)`$ random bits. Even a randomized selector whose conditional witness has constant probability of avoiding all losses must retain linear mutual information about the sampled circuit. Under the product of the two marginals its success is exponentially small. Applying data processing to the event of success bounds the mutual information below by $`p\log_2(1/q')-1`$, with $p$ the joint success probability and $`q'`$ the success probability under the product law.

The proof has a stronger form for active losses. Even if we leave out every final complementary AND, retain the tested traces as signals. With exponentially small exceptional probability, a witness with no active loss must accept **both signs at linearly many tested occurrences**. This follows from the bad-visit count. The same simultaneous conclusion for almost all of each law in a short list follows by Markov's inequality and the same union bound. A rule that insists on consistency on just these actual signal complements along with small active losses still faces the barrier. The ordinary term “semi-ultra-filter” in [Cavalar and Oliveira, Definition 44](https://wrap.warwick.ac.uk/id/eprint/191062/1/3718746.pdf#page=20) asks for at least one sign. It allows simultaneous acceptance.

## Keeping the affine decision and distinguishing the tests on SAT

Specialize to $`n=8\binom{v}{3}`$ permission bits. A zero requires the corresponding signed clause. Use exact literal consistency for this part. Take $s$ polynomial in $n$, eventually at least $`n^2`$. We give all test circuits the **same output function** $H$. It accepts only SAT positives, agrees with SAT on every union of complete ternary parity packets and accepts a simple cube of positives. Take all implied equations from complete packets. Use shared binary Gaussian elimination with zero free bits, and verify the resulting word on every original clause. A complete packet consists of the four forbidden corners of one parity on a triple. The other four permissions need not be one. This costs $`O(n v^2)=O(n^{5/3})`$ gates by conditional row reduction against at most $v$ stored pivot rows per equation. On the cube $E$ where every clause falsified by the all-zero word is released, only equations with right side zero can occur. The chosen word is zero, so $H$ accepts all of $E$. The [elimination replay](../experiments/sharing_boolean_elimination_under_the_affine_permission_guard.py) specializes this circuit to one layout.

Here is a way to avoid empty or repeated terminal tests. It also lets us exhibit an input at which changing the output of any one designated test changes the final answer.

* Reserve two subcubes $`P_0,P_1\subseteq Y`$ by fixing all eight permissions of one triple to zero and using one more bit to select a side. They are disjoint from $E$. Use $`2(T_0+1)`$ addresses, one per visit and centre. Round the number of visits down to a power of two, still $`\Theta_\epsilon(s)`$. Use a fresh address field and two more bits $`l,k`$, all free in $E$ and on both reserved subcubes. Let $`A_i`$ denote the address predicate for index $i$. A binary prefix tree supplies all address predicates for linear total cost.
* For a test at index $i$ on side $d$ (centres 0 and 64 respectively), alter the predicate on $`P_d`$ to $`A_i`$ and on the opposite reserved cube to false. Call the result $`T_i`$. The test at $x$ is unchanged. In the bad-mask argument enlarge the broad set on side $d$ by including $`P_d`$ and removing the opposite cube. The two translated broad sets are still disjoint on $Y$. The new definition of a bad mask is still independent of the walk and its history. The $`1/512`$ bound and amplification follow verbatim. Every marked trace is now nonempty, and all of them are distinct even up to complements. To check this, restrict to the two reserved cubes, where each trace occupies exactly one address on one side.
* Choose a small subcube $`E_0\subseteq E`$ with just the address field and $l$ free. Define $`b_i`$ to equal $k$ on both reserved cubes. On $`E_0`$ use the two hardwired values of $`T_i`$ there at address $i$, selected by $l$. Elsewhere use $`T_i`$ itself. The indicators of the three cubes are computed once and shared. There are only two hardwired bits per test.
* For each $`r\in\{0,1\}`$ compute the AND
```math
C_{i,r} = (T_i\lor ([l=r]\land\neg b_i))\land
          (\neg T_i\lor ([l=r]\land b_i)).
```
Here $`[l=r]`$ denotes an equality test. This AND says $`l=r`$ and $`T_i=b_i`$. A witness accepting both signs of $`T_i`$ pays an ordinary loss at $`C_{i,1-l(x)}`$. Both children are accepted by upward closure, and its output is contained in the rejected literal. Each such AND has nonempty trace on $Y$. These traces are pairwise distinct by varying $k$ on the reserved cubes.

The final output is
```math
H\land \bigvee_i \big(A_i\land(C_{i,0}\lor C_{i,1})\big).
```
It equals $H$ everywhere. On $`E_0`$ at address $i$ and $`l=r`$, changing just the value of $`C_{i,r}`$ changes the output, as does flipping $`T_i`$ before its uses with its separate hardwired comparison unchanged. One may supply its two rails from the same signal and its negation. With separate rails, change them consistently when comparing the two logical values of the test. The extra cost is $`O(n+T_0)`$. Take the constant in $`T_0`$ small enough that the full circuit still fits $`s/2`$. Thus even a list indexed after learning the entire semantic function of the candidate has the stated exponential requirement if it must handle these circuits. In the active version with no conflict prohibition, the conflicts forced by a short list occur on **distinct** traces of actual signals.

This sensitivity claim concerns the designated signals. Simultaneous simplification can erase the whole comparison and leave $H$. The result does not cover a rule restricted to minimum circuits, a rule that first rewrites the candidate by an unrestricted simplification, or an argument using some other semantic fact about a putative SAT decider. A list chosen only after demanding complete correctness, with nothing to test when no circuit is correct, is outside the quantifiers. The exponential list bound is a cost of the stated lower-bound method. The size of SAT remains open.

## Reproduction and limits

[CompactFusionMasks.lean](../lean/CompactFusionMasks.lean) proves propagation on named gates of arbitrary reuse, the need for an active loss on a correct computation, the rounding inclusions, and the density and confinement calculation from the stated distance of a signed code. The last theorem quantifies over the bad set before the circuit. Its paid tests use complementary ANDs. The guarded SAT modification, Boolean counts, walk argument and mutual information corollary are handwritten. Lean 4.19.0 checked the file with `--trust=0 -DwarningAsError=true` and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The printed dependencies are `propext`, `Classical.choice` and `Quot.sound`, with no extra axioms.

The comparisons used the names Fusion, semi-filter counting, approximation method barriers, anti-checkers, operator amplification, small bias, and linear-wire encoders. [Pich, Section 4.1](https://arxiv.org/pdf/2212.09285) discusses feasibility and anti-checkers. That reduction restricts the input support and supplies a family of semi-filters for hardness. Our test asks how many **choices of probability law** a gate-by-gate counting argument needs. The cited ingredients do not give this cost by themselves. Priority beyond these checks remains open. The [literal affine SAT audit](a-literal-and-size-audit-of-the-affine-sat-decision-lower.md) supplies the positive projection. No step uses a complexity-class equality.
