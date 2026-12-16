# One satisfiable input in any fixed space of permission changes

Use all $`n=8\binom v3`$ signs of proper three-variable clauses, with permission zero requiring the clause. An assignment $a$ falsifies a set $`F_a`$ of exactly $`m=\binom v3`$ signed clauses. It works on input $x$ precisely when $x$ is one throughout $`F_a`$. The direction space of the input cube is over $`\mathbb F_2`$.

**Sharp section lemma.** For all sufficiently large $v$, uniformly for **every** subspace $W$ of dimension $q$, there is a subspace $`U\subseteq W`$ of dimension $`\lceil q/8\rceil`$ and a satisfiable $x$ such that

```math
 \forall u\in U\setminus\{0\},\qquad x+u\text{ is unsatisfiable}.
```

Equivalently, given any fixed list of parity questions, some answer contains such a section for $q$ equal to the remaining dimension. We choose the answer. There is no efficient procedure here for finding $x$ from the questions. The embedded truth table has exactly one YES. Every other point is a real NO for the same SAT problem.

The factor eight and rounding are sharp. Take $W$ supported on $q$ coordinates in just $`\lceil q/8\rceil`$ triples. Through any YES, an assignment remains valid on the kernel of its at most one required permission per such triple. Any larger section therefore contains another YES.

## What this buys on the original names

In the [whole-proof problem](which-shared-gates-meet-every-accepting-proof.md), a cover is any circuit accepting every YES. Both signs of each input are free. A proof on a YES keeps both children at each AND and a true child at each OR. For each group of at most $t$ visited names we ask for **one genuine NO making the entire group true**, with the NO allowed to depend on the group. At $`t=1`$ this is the weak support operation with the [exact decision threshold](from-an-unsupported-proof-to-two-outputs-without-copying-a-gate.md).

Fix one parity map of rank $R$. Suppose **every original name** has algebraic degree at most $d$ over the binary field on **each** answer, in affine coordinates within that answer. The coefficients can change with the answer. Let $`d,t\ge1`$. If

```math
 R\lt n-8dt ,
```

then some YES has the required support for **every** proof. In fact on that YES one can reproduce any $t$ signal values jointly, including false values and even signals outside the proof. The same pool of $`2^{dt+1}-1`$ NOs suffices. On a section of dimension $`dt+1`$ from the lemma, multiply indicators of the desired values. A polynomial of degree at most $dt$ cannot be one just at the origin. Each multilinear monomial misses a coordinate, so its sum over this cube is even.

**The rank cutoff is exact if size is unrestricted.** Suppose $`dt\le m`$. Leave all eight signs of $dt$ whole triples free, fixing the other permissions as the parity answer. For each way $J$ to designate one falsified sign per free triple compute the bit $`V_J`$ saying that some assignment with these signs satisfies the exterior. This is a function solely of the answer. Group the designated signs into $t$ blocks of $d$. For each block $B$ form

```math
 g_{J,B}=V_J\land\bigwedge_{j\in B} x_j .
```

Conjoin the tests $`g_{J,B}\lor\neg g_{J,B}`$ over all orientations and blocks. Use separate dual gates for complements, with signed inputs. On each answer the entire viability calculation is constant, each test arm has degree at most $d$, and the joins of complete tests are constant. At any YES an actual assignment gives an orientation $J$ for which **every** proof must visit all $t$ positive arms. No NO supports these together. The orientation need only name signs of falsified clauses. Its witness is allowed to depend on the input. For $`dt\gt m`$ grouping all $m$ triples uses at most $t$ blocks and needs no sketch.

This upper construction permits unbounded tables and $`8^{dt}`$ orientations. For $`dt=O(\log v)`$ it is polynomial **conditional on** polynomial-size exact SAT circuits. One call per orientation suffices by requiring all seven other signs on each free triple and permitting the designated sign. Conversely a polynomial-size failure at $`t=1`$ would itself give polynomial-size SAT by the decision threshold. The finite rank statement alone does not decide SIZE.

### Charging the common questions to multiplication gates

Count binary products and allow free affine gates in a straight-line program. Express each operand as a raw affine part plus a linear combination of earlier products. Ask for both raw parts of every product in advance. At each answer all products are constant by induction, so all other names are affine there. For a product whose output is used only by affine operations downstream, one raw part suffices, since the other operand is affine on the answer. Thus with $s$ products of which $b$ are terminal in this sense, at most $`2s-b`$ questions suffice. Count rank if these are dependent. The actual values in an ordinary binary signed circuit are covered because an OR is the sum of its operands and their product. If extra gates implement a free XOR, include their own costs or check their degrees separately.

For example $`2s-b\lt n-8t`$ gives the simultaneous support test. Fixing only an initial segment this way and leaving $h$ arbitrary additional products also works when the rank fixed is less than $`n-8(h+t)`$. Indeed, in a product of $t$ value indicators, eliminate the $h$ product variables in reverse order. Multilinearize before each substitution. Each replacement adds at most one degree. This prices reuse on the same path.

There is a separate rule for the [ordered nonzero detectors](the-rank-at-which-genuine-sat-inputs-lose-their-common-responses.md). The one-YES section does **not** protect the NOs against prior one-sided deletions. For that rule ask both raw parts on the formal undecided continuation. With $`2s\le (7/8-\epsilon)n`$, the equal-span theorem at the resulting fixed answer protects both sides against every quadratic binary test. Every product is constant there, and every alias valid on the surviving rows is valid on the two samples by induction. In particular the general quadratic deletion procedure still needs at least $`(7/16-o(1))n`$ retained products. Its real-valued and other-field variants inherit the earlier bounds only with their stated limits on the names. The rank being fixed is essential. An answer-dependent decision tree need not admit one such kernel.

## Proof of the section lemma

Write $`k=\lceil q/8\rceil`$. The case $q=0$ is immediate. Choose $q$ pivot coordinates $Q$ of $W$, so that projection onto them is a bijection. Put

```math
 R(a)=|Q\cap F_a|,\qquad \mu=\mathbb E_a R(a)=q/8
```

under the uniform assignment. The letter $R$ in this proof denotes the score. It is a real polynomial of degree at most three in independent signs, since each falsified corner is specified by three literals.

As a quick proof when $`k\le\binom{v-1}2-v`$, take any $a$ of score at least $k$ and use $k$ of its falsified pivots as the only moving pivot positions. Permit all of $`F_a`$ at the origin. Give the other positions independent fair bits. Each nonzero shift spoils $a$. Every competing assignment $b$ needs all the permissions in $`F_b\setminus F_a`$, numbering at least $`\binom{v-1}2`$. The union bound over fewer than $`2^{v+k}`$ pairs of shifts and competitors suffices. This includes the dimension-two assertion at nine free directions for $`v\ge 6`$.

For larger $k$ the number of shifts can overwhelm this estimate. We give an argument uniform in $k$.

### Many extra pivots

If some $a$ has $`R(a)\ge k+7\lceil v/3\rceil`$, take the directions with just the pivots in $`Q\cap F_a`$ allowed to move. At the origin permit exactly $`F_a`$. Cover the variables by $`\lceil v/3\rceil`$ triples, using earlier variables to complete the last triple if needed. Keep the seven zeros in each of these triples fixed. This costs at most $`7\lceil v/3\rceil`$ dimensions. Any assignment still working must equal $a$, since any different local value would falsify a required clause. Every nonzero remaining shift spoils $a$ at a pivot. Take any $k$ remaining directions that are independent.

### Few extra pivots

Suppose instead that $`\max_a(R(a)-\mu)=O(v)`$. Put $`Z=R-\mu`$. Then $`\|Z\|_2=O(v)`$, and we can take an $a$ with both

```math
 R(a)\ge k,\qquad
 \sum_i (R(a)-R(a^{i}))^2=O(v^2),
```

where $`a^i`$ flips variable $i$.

Here are the moment details. For a multilinear polynomial of degree at most $j$ on independent signs, $`\|P\|_4^2\le3^j\|P\|_2^2`$. To see the usual fourth-moment bound, write $`P=A+xB`$ at the last sign $x$. Averaging the fourth power and using Cauchy on $`A^2B^2`$ gives $`\|P\|_4^2\le\|A\|_4^2+3\|B\|_4^2`$. Induct on the sign count with the degree of $B$ at most $`j-1`$. By interpolation $`\|Z\|_2^3\le\|Z\|_1\|Z\|_4^2`$, hence $`\|Z\|_2\le27\|Z\|_1`$. Since the mean is zero, $`\|Z\|_1=2\mathbb E Z_+\le O(v)`$. Unless $Z$ is zero, Cauchy now gives $`\Pr[Z\gt0]\ge 1/54^2`$. The expected sum of squared differences in the display is at most $`12\|Z\|_2^2`$, by orthogonality of the Walsh monomials, each involving at most three signs. Conditioning on positive $Z$ proves the choice. The constant case permits every $a$.

Compare this $a$ to any $b$ differing on a set $D$ of $p$ variables. Set $`M=|F_b\setminus F_a|`$. We have

```math
 M=\binom v3-\binom{v-p}3\ge p\binom{v-1}2/3,\qquad
 |R(a)-R(b)|=O(pv^{3/2}) .
```

The first estimate counts incidences with $D$. For the second, sum the $p$ single-coordinate drops at $a$. Their total absolute value is $`O(v\sqrt p)`$. For a Walsh monomial with signed value $w$ at $a$ and with $j$ changed variables, the actual drop is $`(1-(-1)^j)w`$, compared with $`2jw`$ in the sum. The discrepancy is zero for $`j=0,1`$ and exactly $`{-4w}`$ for $`j=2,3`$. Only $`O(p^2v)`$ possible monomials have at least two changed variables. Cauchy and the squared coefficient sum $`\|Z\|_2^2`$ bound the discrepancy by $`O(pv^{3/2})`$, as claimed. In particular the score drop is at most $`M/2`$ for all competitors at once for sufficiently large $v$.

### One fill of all the other coordinates

Pick $k$ pivots in $`Q\cap F_a`$, and take the $k$-dimensional space $U$ in which only those pivots may change among $Q$. Permit all of $`F_a`$, require every position of $`Q\setminus F_a`$, and fill the remaining positions by independent fair bits.

Every nonzero shift spoils $a$. If $`Q\cap(F_b\setminus F_a)`$ is nonempty, $b$ fails throughout the section. Otherwise

```math
 |Q\cap(F_a\setminus F_b)|=R(a)-R(b)\le M/2.
```

Any shift allowing $b$ must preserve all the selected pivots in $`F_a\cap F_b`$. Thus there are at most $`2^{M/2}`$ candidate shifts for $b$, however large $k$ is. For each fixed shift the other $M$ required permissions of $b$ are fresh independent bits. Its success probability is $`2^{-M}`$. Summing the failure risk of our construction over all competitors costs at most

```math
 2^{v-\binom{v-1}2/2}\lt1
```

for sufficiently large $v$. Fix a fill avoiding every competitor. This proves the lemma.

## A scalar check on the distinction between one and three YES corners

The least rank making the **exact SAT output** affine on every answer is $`n-1`$ for sufficiently large $v$. Leaving one bit free is sufficient. In fact take any two-dimensional direction space. If its projection on some $`F_a`$ has rank two, the quick proof produces one YES. Otherwise two independent coordinate functionals on it occur in $`F_a,F_b`$ respectively for some assignments. The functionals are constant zero on the intersection and span a line on each full set, meaning that each coordinate there induces either zero or that set's one nonzero functional.

Permit $`F_a\cup F_b`$ at the origin of the plane. Exactly one of the four shifts turns both of the nonzero functionals on. At each other shift one of $a,b$ works. Choose all coordinates outside the union to be zero at that fourth point. Any assignment $c$ distinct from $a,b$ differs from each on some variable. A triple containing these one or two variables witnesses $`F_c\not\subseteq F_a\cup F_b`$. Thus the fourth point is a genuine NO. Either plane has odd weight, impossible for an affine bit. This second case gives **three** YES rows, which does not yield the one-YES proof support test.

For an individual bit, the dimension of a largest direction space on all of whose translates it is affine is its linearity index. See [Polujan and Pott, Definition 1.5](https://arxiv.org/pdf/1908.11271#page=5) for the equivalent vanishing second derivatives. The calculation gives index one for this SAT encoding. [Braulov et al., Lemmas 3.1 and 3.4](https://arxiv.org/pdf/2612.22834v1#page=5) give affine restrictions of a multiplication circuit, including one through two prescribed points. Those restrictions can select their direction space after the points are given. Here one common direction is specified first and the bad translate is then chosen against it. Their directional disperser hypothesis for Theorem 1.1 is not supplied by this proof. A derivative of SAT can be identically zero on a large flat where all eight signs of some unaffected triple are required. No priority conclusion is drawn.

## Checks and limit

[Changing several variables](../lean/ChangingSeveralVariablesInACubicScore.lean) proves `CubicPivotLoss.residual`, the squared discrepancy bound for the changing Walsh coefficients. [The section test](../experiments/one_sat_row_on_a_dense_section_of_a_parity_kernel.py) intersected all 512, 1,024 or 2,048 actual assignment tests with 24 flats per size, up through dimension 165. It used 63 fills and nine planted sections. It solves for shifts by binary linear elimination and checks that only the origin can satisfy any assignment. [The small signed tests](../experiments/paying_for_both_affine_operands_of_one_sat_test.py) check 32,385 pairs of independent directions on the eight signs of one triple, 72 dense sections below the quick bound and 14,336 viability comparisons. The remaining proof, including the score selection and projection, is handwritten. These checks do not certify a general SAT solver.

The rank cap can be reached by a circuit that still has supported proofs. It is a sufficient test for the **unmodified** names. To infer the unrestricted result one would need to find a suitable family of supported signals even when no common kernel controls the original computation. The linear product bounds and this exact threshold leave [SIZE](../OBLIGATIONS.md) open.
