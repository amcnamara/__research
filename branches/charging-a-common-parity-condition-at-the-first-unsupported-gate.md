# Charging a common parity condition at the first unsupported gate

Consider all $`n=8\binom v3`$ permission bits for signed proper three-literal clauses on $v$ variables. A zero requires the clause and a one permits omitting it. Use any fixed polynomial budget for a shared circuit of binary AND and OR gates, with arbitrary depth, constants and both signs of input bits free. A **dead** name is false on every unsatisfiable input to this full catalogue. A proof of a true name visits both operands at an AND and one true operand at an OR.

There is one distribution on satisfiable inputs, independent of the circuit, with the following property. Except with probability tending to zero, **every proof of every true dead name** has the cost below. In particular this applies at every first dead conjunction in every unsupported proof of acceptance. If a cover has a failing proof on each positive, such a conjunction exists on every sample by the [fragment argument](charging-only-the-inputs-used-at-a-first-unsupported-conjunction.md). A competing supported proof at the same input is allowed.

* Choose an affine subspace $H$ of the binary permission cube through the sample. The equations, their number and the proof can all depend on the whole input. There is no bound on the number of possible choices.
* Stop the proof wherever the original name is true everywhere on $H$. This includes literals. Require that every remaining visited literal is positive. Even a whole subcircuit can be used for free in this way, without requiring its own proof to have support.

Then the rank of the equations must exceed
```math
r=\lfloor L-32\log_2 L\rfloor,\qquad L=\lceil\log_2 n\rceil.
```
In fact the bound holds for the rank **after** the substitution described below. One can even give away the negative literals of positions fixed by that substitution. If several subspaces are used, intersect them through the sample and charge the rank of all their equations together.

The [earlier information bound](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md) forces a long description of the chosen condition, which can happen even for one parity of unrestricted support. Here we bound the number of independent equations themselves. The statements use different distributions. A single expensive proof is compatible with an inexpensive shared circuit. The gain for [SIZE](../OBLIGATIONS.md) is a necessary cost at original signals, with the selection of the condition completely free.

## A list of larger spaces chosen before the sample

First work on $p$ free bits $z$ that feed original inputs by a projection consisting of constants and copies, allowing repetitions. We use no complemented copies in the projection. Take $S$ polynomial in $n$ large enough to bound all original names including sources and the size after adding a binary OR over all dead names. Let
```math
a=L^2,\qquad \tau=2^{-a-r-4}/S .
```

For each name $g$ let $`E_g`$ be its **original** zero set on the $p$ bits. All densities in this section are uniform on the indicated space. There is a list of at most
```math
(r+1)(2S\,4^r/\tau)^r                                            \qquad (1)
```
affine spaces $W$ of codimension at most $r$ such that for every nonempty affine $B$ of codimension at most $r$ there is a listed $`W\supseteq B`$ with
```math
B\cap E_g=\varnothing\quad\Longrightarrow\quad
\Pr[E_g\mid W]\le\tau\qquad\text{for all }g.                       \qquad (2)
```
The list depends on the original circuit and projection, before knowing which names or which $B$ the proof will use.

Start from the full space. Fix affine coordinates on each current $W$. For a zero set of density $`\mu\gt\tau`$ there, take its indicator and list every **nonconstant** binary character with normalized Fourier coefficient of absolute value at least $`\mu/2^r`$. Squared coefficients sum to $`\mu`$, so there are at most $`4^r/\mu`$ such characters. Branch on both signs of each listed character from each name. Each branch cuts the current dimension by one. Retain every node through depth $r$, giving (1).

To see coverage, maintain $`B\subseteq W`$. If (2) fails at $g$, write the relative indicator of $B$ in $W$ as an average of at most $`2^r`$ signed characters, using all combinations of its independent equations. The constant term inside this average is one. Multiplying by the indicator of $`E_g`$ and averaging gives zero. Thus a nonconstant coefficient of the latter has magnitude at least $`\mu/2^r`$, and the corresponding character has a prescribed sign on $B$. That child retains $B$. By the time the codimensions agree $`W=B`$, so the argument terminates.

[Lean](../lean/PickingAnEquationFromAnEmptyAffineSection.lean) proves `SectionMenu.Signs.charge` and `cost`. It uses an additive group of forms with separating signs, and a subgroup of equations separating every error from a fixed point of the hidden section. It proves the cancellation, the squared sum identity and the list bound in unnormalized counts. The choice of affine coordinates and the recursion over names above are by hand.

## A sparse satisfiable input on almost as many bits as the catalogue

Take $`k=8L^3`$. Choose a prime $p$ between $`\lfloor(v/(48k))^3\rfloor`$ and twice that integer by Bertrand's postulate. Thus
```math
\log_2 p=L-9\log_2 L+O(1),\qquad 2a\lt k\lt p
```
for large $v$. Take a polynomial over $`\mathbb F_p`$ of degree less than $`2a`$. Let $`F(z)`$ mean that **some** such polynomial takes $k$ distinct values at $`1,\ldots,k`$, all at positions allowed by $z$. We index $z$ by the field elements. For uniform $U$ the union bound gives
```math
\Pr[F(U)=1]\le p^{2a}2^{-k}.
```
For the positive sample $Y$ take the indicator of the image of a uniform such polynomial conditioned on distinct values. Evaluations at any $`2a`$ places are independent before conditioning by polynomial interpolation. The discarded probability is at most $`\binom k2/p=o(1)`$. For any given set of $j$ positions with $`1\le j\le 2a`$,
```math
\Pr[Y\text{ contains them}]\le 2(k/p)^j .                         \qquad (3)
```
Assign each required value a different argument and take the union bound.

Here is the projection $`\pi`$ of this problem to the original catalogue. Use three digits of radix $`b=\lceil p^{1/3}\rceil`$ for a value. Each of the $k$ arguments gets three disjoint banks of $b$ truth variables apiece. Require each bank to select exactly its computed digit. For each argument and each value $w$, take the single ternary clause negating the three indicators of those digits in those banks. Its permission is $`z_w`$. All $k$ copies of that permission change together. For that argument the only one of these clauses falsified is the one at the actual value.

The controls fit. Guess the $`2a`$ coefficients in binary, check their ranges and evaluate by repeated multiplication and addition modulo $p$. Check pairwise inequality of the results and compute the digits by binary division. These computations have polynomial size in $L$, using schoolbook binary arithmetic. Ordinary gate equations for an AND of two distinct wires $`u,w`$ with fresh output $t$ are
```math
(\neg u\lor\neg w\lor t),\quad (u\lor\neg t),\quad(w\lor\neg t).
```
A negation or copy takes two binary clauses. Use fresh zero pads, requiring seven of the eight signs on one triple. Pad shorter clauses by distinct false literals, simplifying repeated operands before padding. Generate a binary decoder tree per digit with fewer than $`4b`$ nodes, sharing negations of the binary digit bits. Both children of a nonroot prefix are conjunctions of its indicator with the next digit literal or its opposite. A length-one prefix is a copy or a negation. Use the bank variables as the leaves for valid digits. Each gate defining a leaf contains a wire outside the banks. Invalid digits cannot be selected because the computed range has already been checked. No control collides with a variable permission.

This uses at most $`12kb+\mathrm{poly}(L)\lt v`$ truth variables for large $v$. Give all control clauses permission zero, all remaining unassigned permissions one. Then $`\pi(z)`$ is satisfiable exactly when $`F(z)=1`$. We sample $`\pi(Y)`$.

## Which monotone circuits have to accept

For each listed $W$ form one monotone circuit $`M_W`$ on $p$ bits. Replace every original name with $`\Pr[E_g\mid W]\le\tau`$ by the constant one. Substitute the fixed inputs, keep positive variable inputs, set every remaining negated variable input to zero and keep the remaining AND and OR gates. Take the OR of the results for **all** original dead names. This comparison uses their original status even if a replacement changes the status of an earlier gate.

Suppose a proof of a true dead name can stop as claimed at rank at most $r$. Pull back the affine condition through $`\pi`$ to obtain $`B\ni Y`$. Include only equations independent after that substitution in the rank. By (2) there is a listed $`W\supseteq B`$ replacing all the stopped names. Induction up the proof gives $`M_W(Y)=1`$. The same argument allows stopping at a gate true just on the projection of $B$.

Conversely, on $`U\in W`$ outside the exceptional sets of all replacements, every value one in the modified circuit implies the original one, up to the extra OR. Thus if this OR accepts, some original dead name is true, which requires satisfiability. Under the unconditional uniform law,
```math
\Pr[U\in W,\ M_W(U)=1]\le S\tau+p^{2a}2^{-k}.                    \qquad (4)
```
In this step a union bound covers arbitrary overlaps among the used gates. We need no estimate on the acceptance probability outside $W$.

## The two error estimates have different scales

We use [Cavalar, Kumar and Rossman, version 2, Theorem 1.3](https://arxiv.org/pdf/2012.03883v2#page=4) with sampling rate one half. The polynomial image distribution follows their [Section 2](https://arxiv.org/pdf/2012.03883v2#page=5), with different parameters and a distinctness check. Their Theorem 2.19 alone would not suffice. We have many approximations to test on positives, while each has its own approximate soundness requirement on a subspace.

Take $`D=L^{4a}`$ and $`\epsilon=2^{-aL}`$. Approximate each value in a monotone circuit by a disjunction of at most $D$ positive terms of lengths at most $a$, including the usual representations of constants. Here the approximation is for the whole comparison circuit, regardless of the status of its original names. Combine by union at an OR and by pairwise term union at an AND. Discard terms of size greater than $a$. While more than $D$ distinct terms remain, replace a robust sunflower by its common intersection. Indeed, for some $`1\le j\le a`$ there are more than
```math
(2C\log(j/\epsilon))^j
```
terms of size $j$, with $C$ the absolute constant from Theorem 1.3. This follows by summing the threshold over $j$ and including the empty term, since $`\log(a/\epsilon)=O(L^3)`$. A replacement decreases the term count and costs at most $`\epsilon`$ in probability of adding a true point under $U$. Conditional on all core positions being one, some sunflower term was already true except with probability at most $`\epsilon`$. A discarded term costs at most $`2(k/p)^{a+1}`$ in probability of losing a true point under $Y$ by (3).

At most $`2D+D^2`$ terms are created at a gate, and at most as many compressions are possible there. The two error directions propagate separately by monotonicity, so with final approximation $A$ to $`M_W`$ the union bound over **gates** gives
```math
\begin{aligned}
\Pr[A(U)=1,\ M_W(U)=0]&\le S(2D+D^2)\epsilon,\\[0pt]
\Pr[A(Y)=0,\ M_W(Y)=1]&\le 2S(2D+D^2)(k/p)^{a+1}.
\end{aligned}
```
If any term of $A$ met $W$, that intersection would have uniform mass at least $`2^{-a-r}`$, since a consistent affine system is augmented by at most $a$ coordinate assignments. But (4) and the first error together give strictly less than this mass. In fact $`S\tau=2^{-a-r-4}`$ and the other two terms are $`2^{-\Omega(L^3)}`$. Thus $A$ vanishes throughout $W$.

It follows that $`Y\in W,\ M_W(Y)=1`$ costs at most the second error. In binary logarithms this is at most
```math
-aL+20a\log_2 L+O(a).
```
Here $`2\log_2 D=8a\log_2 L`$ and $`\log_2(k/p)=-L+12\log_2 L+O(1)`$. The binary logarithm of (1) is at most $`ra+O(L^2)`$. The union bound is therefore $`2^{-\Omega(L^2\log L)}`$. This is why the uniform error in (4) is paid **before** the union over listed spaces. No independence between a proof and its chosen affine condition has been used.

## Scope

[Jukna and Lingas, STACS 2019, Definition 1.3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol126-stacs2019/LIPIcs.STACS.2019.41/LIPIcs.STACS.2019.41.pdf#page=4) count negative variables in terms covering prime implicants. Here a dense parity has cost one and an entire subcomputation may disappear. Our positive need not be a minimal satisfiable permission word. The [parity decision tree argument](adaptive-parity-questions-with-a-shared-monotone-circuit-at-each-answer.md) can force a larger rank when following a fixed adaptive reader. Its reader determines the next question from the previous answers. Here there is no reader requirement and the choices for different proofs can be unrelated. Priority remains open.

The proof does require that the names come from a fixed polynomial circuit on the original permissions. With uncharged new names one could simply list all assignment terms. A single SAT decision signal may have high rank by this test even in a small circuit. We have no general upper bound on the rank available in a small shared circuit and no class separation.
