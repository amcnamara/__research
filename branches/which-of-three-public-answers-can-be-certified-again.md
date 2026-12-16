# Which of three public answers can be certified again?

December 16, 2026 · `MISS` · r1869 · Family 947.

**Proposed attack.** Use a public verifier that checks a claim about the searcher's own answer on another input. Only its actual returned proof matters. Try to make a false claim hard to sustain when the challenge row changes. If direct search never misses, it must either generate a false proof that survives a new check, or generate many different false proofs with a triangular acceptance matrix. The original signed verifier below attains the obstruction. Ordinary small error against a fixed claim does not suffice.

**The claim that remains.** For each public menu, construct one ordinary verifier of the kind below with all selected inputs nonempty and the product in (2) strictly below the required threshold. The verifier has to work with the actual search on its **own** printed inputs. No such construction is proved. The counting argument isolates an additional cost of a proposed direct discrepancy, separate from the cost of representing the computation.

## One public experiment

Fix a uniform menu as in [the nested search](restarting-only-at-a-discarded-sat-prefix.md), with polynomial bounds throughout this experiment. Let $S$ be its deterministic total search. It may first try any specified polynomial candidate procedure and return its word only after verification. Failure on a satisfiable input still gives the earlier list containing a true forced transcript with a collision for every mode.

Let $`N=2^\ell`$ with $\ell$ polynomial in the size parameter. Supply one uniformly generated Boolean checker

```math
V(b,r,c,y,w).
```

Here $b$ is a row, $r$ a fresh challenge, $c$ a column, each $\ell$ bits. The asserted bit is $y$, with proof $w$. The public lengths and checker circuit are polynomial. Use an ordinary compiled relation, with no answer oracle. For each pair $`v=(a,b)`$ the task given to $S$ is to find a bit $x$ and a proof with

```math
V(b,a,a+b,1-x,w)=1,
```

where parameter addition is XOR. These are fully exposed parameters, entering the fixed program by public pins. The Boolean gates, ternary clause padding, output bit, proof and all recomputed auxiliary bits count in the size. The earlier public prefix compiler can put the two address fields in front of the search variables, fixing them without changing width. Its list of prefixes and column parameters can vary on that same source. The menu is free to decode everything and run the verifier itself. Charge a common polynomial clock, including false branches. In particular $S$ has a well-defined bit

```math
H(a,b)=
\begin{cases}
x & \text{on a verified return},\\[0pt]
0 & \text{otherwise}.
\end{cases}
```

No syntax refers recursively to an uncompleted call. Define the **intended truth** for row $b$ and column $c$ by $`H(b,c)`$ once the checker and the entire terminating search have been fixed. This external comparison does not put a free evaluator of $H$ in $V$. It costs one additional total search to test a returned claim. An honest proof of that bit at each reached address suffices for nonemptiness. We only need nonemptiness for the rest of the argument. When a proof is replayed on a new challenge, freeze $b$, $c$, $y$ and $w$, recomputing the deterministic evaluation wires.

[Chen, Rothblum and Tell, Theorems 1.3 and 4.3](https://eccc.weizmann.ac.il/report/2024/116/download/#page=1) compare computational soundness against uniform attackers with a particular hardness assumption. Their conditional verifier for a language with its own size exponent supplies no guarantee that after printing and invoking $S$ it checks this same $H$. Also, a bound for a single predeclared column need not survive choosing the column from the challenge. Here the attempted soundness is only against one specified uniform search producing its one actual return. Testing it on all short arguments instead would be stronger.

## Three alternatives on the same inputs

Set $`J(a,b)=(b,a+b)`$. This permutation has order three and only the origin fixed. Any Boolean table has at least $`(N^2+2)/3`$ entries where $`H(v)=H(Jv)`$, one per ordinary cycle plus the fixed point. At each such entry either the search fails, or its returned claim $`y=1-H(v)`$ is false. Let $m$ be the fraction of **nonempty missed** tasks among all addresses, $e$ the empty fraction and $p$ the fraction giving false returns. A false return is a verified word, so its logical defect can be checked against the other search without trusting a solution claim about that other input. Then

```math
e+m+p\ \ge\ \frac{N^2+2}{3N^2}. \qquad (1)
```

Fix $b$. Use each false return at $`(a,b)`$ as a column indexed by $a$. Its entries over $r$ give the actual Boolean acceptance under the fresh test. A one lies at $`r=a`$ by prior verification. Include repeated columns if different draws give the same behavior. Let $R$ be the mean of the ranks of these matrices over rows $b$, in any common field. Use rank zero for no false returns. Let $q$ be the **unconditional** probability, on a uniform $`(a,b,r)`$, that a false return is made and retested successfully. We have

```math
p^2\le Rq,\qquad
m\ge\frac{N^2+2}{3N^2}-e-\sqrt{Rq}. \qquad (2)
```

The distinction between fresh and reached uses matters. The new test leaves $`c=a+b`$ unchanged even if $`r\ne a`$. Replacing it by $`r+b`$ would test a different assertion.

**A paid sampler proving (2).** Draw one uniform $b$ and independently sample $k$ challenges with replacement. For each position run the two searches. Keep a false return if its certificate would have failed on every **earlier** challenge in the sample. In order, the chosen rows and columns form a triangular minor with unit diagonal. Repeated addresses cannot both survive. This uses at most $`2k`$ full searches and $`\binom k2`$ new evaluations. There is no traversal of $N$ or oracle for the false set.

Let $B$ be the set of false returns and $`s_v\ge1/N`$ the fresh acceptance fraction for each such return. Write $Z$ for the number kept. A false proof in position $`i+1`$ survives with probability $`(1-s_v)^i`$ conditional on the address there. Sum the geometric series, use $`(1+(k-1)s)(1-s)^{k-1}\le1`$ for $`0\le s\le1`$, and apply Cauchy. When $`p\gt0`$,

```math
R\ge\mathbb E Z
=\frac1{N^2}\sum_{v\in B}\frac{1-(1-s_v)^k}{s_v}
\ge \frac1{N^2}\sum_{v\in B}\frac{k}{1+(k-1)s_v}
\ge\frac{kp^2}{p+(k-1)q}. \qquad (3)
```

Taking $k$ to infinity proves (2). This limit is only for the inequality. For finite costs and all selected inputs nonempty, (1) and (3) imply that at least one of the following holds.

* A uniform address misses a true task with probability at least $`1/12`$.
* A uniform address gives a false return passing a fresh test with probability at least $`1/(4k)`$.
* The sampler yields a triangular minor of expected size at least $`k/8`$.

In the third case size at least $`k/16`$ occurs with probability at least $`1/15`$ since $`0\le Z\le k`$. One independent address, $k$ independent fresh tests and one sampler thus suffice for constant probability of at least one of these outcomes, at polynomial cost for polynomial $k$. The miss still supplies just a list with a true transcript. Recognizing the correct one would cost more.

The static ordering argument is related to the out-neighbor bound of Gruber and the directed Caro–Wei estimates. Grant [Asgarli, Falkenhagen and Hoshi, Section 2, Lemma 2.1](https://arxiv.org/pdf/2511.02819#page=4) for the random order method on a supplied digraph. Here the full graph need not be accessible. The sampling law uses replacement, fresh rows even outside $B$, and the actual costs of finding both answers. The rank is on the **returned proof columns**. A bound on rank of a different matrix, for example one indicating whether *some* proof would work, is insufficient without another argument.

## Sharp failure on public inputs

Let $`g(a,b)`$ be the first bit in the highest nonzero bit pair of $`(a,b)`$, with value zero at the origin. At that highest position $J$ cycles the three possible nonzero pairs. Thus exactly one edge in each nontrivial cycle has equal endpoint values of $g$. Use an empty auxiliary proof and

```math
V(b,r,c,y)=
[\,y=g(b,c)\,]\ \lor\space
[\,r=b+c\text{ and }y=1-g(r,b)\,].
```

Include in $S$ the direct candidate $`x=g(a,b)`$ followed if necessary by its complement, verifying each before returning. At the reached challenge $`r=a`$ the first candidate always passes, so $`H=g`$. Honest evidence of the correct claim exists at every challenge. For each fixed assertion a false answer can pass at **at most one** challenge. Yet the row and column in the actual computation are coupled by $`a=b+c`$. At each false return its acceptance column is exactly a distinct unit vector in its row's matrix. Hence

```math
e=m=0,\qquad
p=\frac{N^2+2}{3N^2},\qquad q=\frac pN,\qquad R=Np.
```

This gives equality in both the three-cycle count and the fresh-test charge. In particular, exponentially small fresh error in the bit length does not by itself force even one search failure. XOR equality has a low-degree test for equality to **zero** over the extension field. Replacing the acceptance matrix by that vanishing polynomial would lose the unit columns precisely where they matter.

Remove the second disjunct by pinning the first disjunct true. With the old table every false option is now prohibited. **Recompute the table.** The verified return becomes $`H'(v)=1-g(Jv)`$. The same number of edges now has equal answers, shifted by one place on each cycle. Every false claim for this new table survives *every* fresh challenge. Thus $`q=p`$. The altered verifier loses honest completeness for those claims about the changed search, although each address still has a verified solution. This is the first failed step in using that pin to improve the attack.

## Checks and boundary

[PublicCycleTest](../lean/OneTestedAnswerOnAPublicCycle.lean) at `f0613cb98` and `c44d1bceb` checks the fixed-point and cycle count for any permutation of period dividing three, the geometric inequality, its finite-sum Cauchy form and the three numerical alternatives. Lean 4.19 at trust zero reports only `propext`, `Classical.choice` and `Quot.sound`. The probability model, earlier nested-search transfer, topology of the minor and Boolean printer are handwritten or checked on finite cases.

The [checker](../experiments/keeping_the_assertion_fixed_after_a_public_answer.py) at `b28e4be79` and `c44d1bceb` tests the controls through $`N=1024`$. It exhausts all 65,536 Boolean tables at $`N=4`$, including 15,552 minimizers. For both the unit columns and an asymmetric additional-replay test it enumerates all ordered samples through seven draws in every row. At seven draws the mean minor orders are $`42591/32768`$ and $`54837/65536`$, above $`21/20`$ and $`7/10`$ respectively.

At $`N=4`$ there are two bits for each of challenge, row and column. Name 7 holds $x$, name 12 tests the first disjunct, and all suffix gates have unique extensions. The 34 proper clauses have exactly 70 fourteen-name solutions. The original hash body pins the six header bits with six rows. Row seven is zero or pins name 12. The same signed marker reads name 7 on either polarity. The checker reconstructs the rows and tests 1,024 full completions over 256 distinct histories, each with 18,029 names and 70,209 base clauses. All 268 passing completions agree with the independent truth set. Sixteen complete replays also use the original individual scorer.

Each sign gives six false returns on sixteen addresses. Keeping the assertion fixed yields six successes in the 24 new checks of false returns, with row ranks 1, 1, 2 and 2. The extra pin changes six of the original sixteen returned bits and gives 24 successes in the same count of new checks. Here the two policies solve the ordinary input by direct inspection. Disabling the prepass and running the earlier three weak adaptive modes on the projected predicates instead yields fifteen misses, then sixteen with the extra pin, per polarity. There is a genuine transcript for every such miss and no return on the contradictory pins. This last comparison uses the logical fourteen-bit menu, without printing an additional menu verifier.

```sh
python3 -B experiments/keeping_the_assertion_fixed_after_a_public_answer.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/OneTestedAnswerOnAPublicCycle.lean)
```

This gives a test of a proposed public proof verifier. It supplies neither a fitting compression of the induced search nor an independent bound excluding the verified triangular behavior. The unrestricted direct-search alternative remains open.
