# One coherent bit can improve preparation even with every failed clause named

**Result.** Five sites and nine proper signed clauses give a unique satisfying word. With two targets the best raw verified probability using retained work is $`(66+2\sqrt{765})/128`$, about $0.94779115$. A single fair coherent bit choosing between two phase tables suffices. An arbitrary complex phase of the same full report gives at most $0.94742$. Even with a mixer chosen for each seed, a classical random choice of phase table obeys this upper bound. Giving the phase rule one extra raw control restores the optimum. The answer is easy to read directly from these five sites.

## Which probability is optimized

Use the [signed report comparison](preparing-a-signed-witness-from-the-failure-pattern-alone.md#which-operation-sees-the-controls). Start uniformly over all physical words. The first operation preserves the word and leaves a unit vector $`f(Y)`$, including phase, depending only on the complete ordered vector $Y$ of individually failed clauses. Uncompute any scratch used to evaluate it. Equal reports must leave identical vectors. The scalar case permits any complex phase of the report. The final unitary must commute with Pauli $X$ separately on each target. It can jointly manipulate every other site and the retained work, conditionally on the two target $X$ labels. Measure and verify **all** original clauses and any requested pin. Charge even failed attempts.

Here all accepted words agree on the same target value $w$. The four sector masses $`p_s`$ before mixing determine the sharp success

```math
 A(p)=\frac14\left(\sum_s\sqrt{p_s}\right)^2.
```

Projecting onto $w$ multiplies the norm of each sector by $1/2$. Apply the triangle inequality and then the remaining verification. For attainment pick a single accepted extension of $w$. In every occupied sector send the normalized vector of controls and work to that same extension and clean work, with phase $`(-1)^{s\cdot w}`$. This requires knowing an extension and implementing the normalized maps. Both costs are included below. The known [Abelian orbit readout formula, Ghadimi et al., preprint version 2, Proposition 1](https://arxiv.org/pdf/2607.13198v2#page=12) has the same dependence on Fourier weights for uniform translates of a pure state. Here the operation and verification above give the formula directly.

A first check used the seven triples on three sites excluding all words except $000$. Every word has a distinct report. Phases $`(-1)^{x+y}`$ separate both individual target flips maximally but concentrate all weight on the joint label. Success is $1/4$. Flipping phase only when both target bits are one distributes the weight uniformly and gives certainty. Thus charging the two flips independently misses the objective. The [one-target composition](testing-when-scalar-phases-suffice-for-independent-signed-reports.md) uses a different partition. The [count example](retaining-work-on-the-actual-count-of-failed-signed-clauses.md) identifies many individual failure patterns by their common total. The [graph objective comparison of E.-Nagy, Laurent and Varvitsiotis, Theorem 4.2](https://arxiv.org/pdf/1205.2040v2#page=19) alone does not supply reports or optimize this four-term expression.

## The signed list and the four probabilities

Use targets $x,y$ and controls $a,b,c$ in that order. Take the following rows.

* Two tests $`(a\lor b\lor\neg x)`$ and $`(a\lor b\lor\neg y)`$.
* Six monitors. For each nonzero assignment of $a,b$, take the two literals on these sites false there. Append $c$ for one clause and $`\neg c`$ for the other.
* A final clause $`(\neg c\lor x\lor y)`$.

The monitors force $`a=b=0`$. The tests then force both targets to zero and the final clause forces $`c=0`$. The optional eight-row control omits this last clause and accepts either value of $c$.

For each fixed triple of controls, write $`F_{xy}`$ for its four vectors, and let

```math
 d_s=\frac14\sum_{x,y}(-1)^{s\cdot(x,y)}F_{xy}.
```

The sector probabilities are the averages of $`\|d_s\|^2`$ over eight equally weighted control assignments. Their report structure in the nine-clause input is as follows.

| Controls | Number | Report pattern in order $00,10,01,11$ | Minimum constant mass |
|---|---:|---|---:|
| $`(a,b)\ne(0,0),\ c=0`$ | 3 | one common report | $1$ |
| $`(a,b)\ne(0,0),\ c=1`$ | 3 | a singleton at $00$ and three copies of a second report | $1/4$ |
| $`(a,b)=(0,0)`$ | 2 | four different reports sharing the last three across $c$ | $0$ |

In the middle row the constant coefficient is a quarter of three copies of a unit vector plus a fourth unit vector, so its squared norm is at least $1/4$. Each other coefficient has squared norm at most $1/4$. This yields $`p_{00}\ge15/32`$. Cauchy gives

```math
 A(p)\le\frac14\left(\sqrt{p_{00}}+\sqrt{3(1-p_{00})}\right)^2.
```

The right side decreases for $`p_{00}\ge1/4`$. Equality at the best bound requires all three nonconstant masses equal and each local minimum attained.

## Two phases with a coherent choice

Initialize the retained qubit with equal positive amplitudes. When any monitor fails, apply to both entries a sign negative exactly when the ninth clause fails. Otherwise the first two report bits give $x,y$. From these bits form $`u=(-1)^x`$ and $`v=(-1)^y`$. Apply the following two phases, one to each entry.

```math
 z_0=\frac{u+i\sqrt2\,v}{\sqrt3},\qquad
 z_1=\frac{u+i\sqrt2\,uv}{\sqrt3}.
```

They have modulus one. The coherent vector is $`(z_0,z_1)/\sqrt2`$. Each of the last two control settings in the table gives local probabilities $`(0,1/3,1/3,1/3)`$. The other rows hit their constant minima with the remaining mass split equally. This gives the required total $`(45,17,17,17)/96`$. Keeping just the first phase gives $`(45,17,25,9)/96`$. The second interchanges the last two entries. Even when the optimal erasure uses the observed coin value, measuring the bit before the mixer gives only $0.923484947067$ with those tables. In a separate control, allow the first operation to read $c$ in addition to the report. Using just $`z_c`$ then averages the two local profiles in the amplitudes' squared norms and attains the coherent optimum. Neither the nine clauses nor the accepted word changed.

On eight rows the first two control classes in the table both give constant mass one. The two active settings have identical reports at all four target positions. The same coherent choice and the scalar rule supplied with $c$ both attain $`(72,8,8,8)/96`$, giving success $3/4$.

## A deficit against every scalar phase

In the nine-row example let $`e,h,j,k`$ be the scalar coefficients at the two zero controls $`a=b=0`$ when $`c=0`$, in constant, first, second and joint order. Use primes at $`c=1`$. Only the report at target $00$ can differ. Hence all four differences equal $`e'-e`$. Expanding the four unit squared moduli in the inverse transform gives

```math
 |e|^2+|h|^2+|j|^2+|k|^2=1,\qquad
 h\cdot j=-e\cdot k,\qquad
 h\cdot k=-e\cdot j,\qquad
 j\cdot k=-e\cdot h.
```

The dots are real inner products in the complex plane. These identities already rule out equality. Zero constants force the two quadruples to agree, and the other six settings at their minima contribute equally to the three nonconstant labels. The remaining contribution would require three nonzero mutually orthogonal vectors in the real plane. The same argument gives strict inequality on eight clauses by compactness of the phase torus.

For a quantitative bound on nine clauses, if either constant has magnitude at least $1/12$, its squared contribution gives $`p_{00}\ge541/1152`$. Otherwise the three real inner products among $h,j,k$ have absolute value at most $1/12$. Some squared length is at most $1/6$, since otherwise the Gram matrix is strictly diagonally dominant and invertible despite having rank at most two. Relabel that coefficient $h$. We obtain

```math
 |h'|\le |h|+|e|+|e'|\le 5/12+2/12=7/12.
```

The corresponding sector has probability $`q\le 3/32+(1/6+49/144)/8=181/1152`$. Use the inequality $`2t\sqrt{z}\le z+t^2`$ for each probability $z$. For the first case use $`t=(685,420,420,420)/1000`$ in sector order with the constant first. For the second use $`t=(685,396,433,433)/1000`$ with the small sector second. The sum of the four probabilities is one, and the constant is at least $15/32$. Substitution in either case bounds the sum of square roots by $1.9467$. Hence

```math
 A(p)\le0.94742\lt\frac{66+2\sqrt{765}}{128}-\frac1{3000}.
```

The [Lean calculation](../lean/TwoTargetSignedReports.lean) checks the Walsh identities, inner product estimates, planar determinant with its small-direction consequence, shared-three estimate and both final inequalities. The translation from the signed clauses to these hypotheses and the unitary construction are mathematical arguments with finite checks.

## Costs and checks on the original names

The [signed checker](../experiments/testing_retained_work_on_the_full_failure_report_for_two_targets.py) takes the shuffled rows and the two actual target names. It tries at most $`3!\,2^5`$ signed control permutations and orientations of the five names, matching all eight or nine rows. This obtains an accepted word. Even $32$ direct tests of the input suffice. The first operation can compute and uncompute at most nine Boolean failure bits, apply a Hadamard on one work qubit and a conditional phase, and retain only that bit besides the word. The checker keys the operation by the entire original report and checks agreement at all $32$ addresses. Only the extra-control comparison includes the additional bit in its key.

Two Hadamards on either side of the mixer expose and restore the physical targets. Each of the four blocks acts on $16$ coordinates. For normalized sector vector $v$ and signed goal $g$, choose $`\lambda`$ as the phase of $`\langle g,v\rangle`$, taking one at zero overlap. Reflect about the orthogonal complement of $`v+\lambda g`$ and multiply by $`-\bar\lambda`$. Empty sectors use identity. This sends $v$ to $g$. The checker constructs the matrices, tests unitarity, applies the inverse of every operation, and scores all words with both pins on each target. The inverse therefore costs another pass with the conjugate phases and reversed gates. This is a fixed-size construction with algebraic entries. In a finite gate approximation, total operator norm error $`\eta`$ in a preparation changes verification by at most $`2\eta`$. Taking $`\eta\le10^{-5}`$ leaves a strict gap even charging both preparations.

Four target orientations, two list sizes and four choices of phase and work gave $32$ full trials. Opposite pins gave zero. The earlier [four-time-bin check](preparing-a-verified-witness-from-the-signed-public-input.md) gives $0.426946741602$ on the nine-row coherent trial, counting all bins. The longest bin uses four preparations, three inverses and three verifier reflections before the final check. The theorem concerns raw success. It gives no optimality for a different amplification schedule and no SAT speedup.

Run `python3 experiments/testing_retained_work_on_the_full_failure_report_for_two_targets.py` with NumPy and NetworkX. The signed replay and Lean 4.19 at trust zero checked the finite computation and the seven named algebraic lemmas. Only the standard axioms occurred.
