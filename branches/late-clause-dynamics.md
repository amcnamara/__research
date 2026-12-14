# Final-word probabilities for tilted clause measurements

There are two ways to use a tilted measurement of a printed parity check. Discarding its failure and retaining its failure with a correcting Pauli have different **final** word probabilities, even on the same uniquely satisfiable expander systems. The statements below count every discarded run in the cost of obtaining a verified word. At the end, the physical word is measured in the Boolean $X$ basis. [Tilted clauses and the expanding family](coherent-clause-response.md) · [Projectors after eliminating affine equations](affine-clause-projections.md)

## Losing an independent parity direction

Take consistent binary rows $`e\cdot x=b_e`$ of rank $r$ on $n$ sites. A three-site row is printed as four proper ternaries, and one wrong row costs exactly one raw failure. A *packet measurement* is the orthogonal two-outcome measurement of the common passing subspace of its tilted ternaries at tilt $`0\lt t\le1`$. The passing projector $`P_e(t)`$ acts separately on each computational pair $`S,S'=S\triangle e`$, where $S$ is a subset of sites. On this pair the unit passing vector is
```math
             g_S=c_S|S\rangle+(-1)^{b_e}s_S|S'\rangle,\qquad
  c_S=\frac{t^{|S|}}{\sqrt{t^{2|S|}+t^{2|S'|}}},\quad
  s_S=\frac{t^{|S'|}}{\sqrt{t^{2|S|}+t^{2|S'|}}}.
```
The tilted products for a passing assignment have precisely this relative phase and magnitude. The other pair vector is orthogonal. Applying this projector is a bounded-site operation for every printed triple, even though it differs from sequentially postselecting its four noncommuting individual clause measurements.

Start from $`|0^n\rangle`$. Apply any sequence of packet measurements, stopping unsuccessfully on the first failure. The order, repetitions, and tilts can vary. Let $`e_1,\ldots,e_{r'}`$ be the rows that increase the rank of the previously applied rows, in their order of first independent use, with corresponding tilts $`t_i`$. The support after any passing prefix is contained in the span of the rows used so far. At a rank increase, each new pair meets that span at most once. A passing measurement at such a step retains at most a fraction $`1/(1+t_i^{2|e_i|})`$ of the squared norm, since $`||S'|-|S||\le |e_i|`$. Subsequent projections are contractions. The final support has size at most $`2^{r'}`$, so its squared overlap with **any particular $X$-word** is at most $`2^{r'-n}`$ times its squared norm by Cauchy–Schwarz. Summing over the $`2^{n-r}`$ solutions gives
```math
 \Pr[\text{all pass and final word satisfies}]
       \ \le\ 2^{-(r-r')}\prod_{i=1}^{r'}(1+t_i^{2|e_i|})^{-1}.
```
The same bound holds for mixtures of schedules independent of the unknown measurement outcomes, and for schedules adaptive to pass/fail results, by considering the all-pass history. Arbitrarily many later repetitions cannot restore norm lost at rank increases. For ternaries at $`t_i\ge\tau>0`$ the upper bound is $`(1+\tau^6)^{-r}`$. More generally, inverse-polynomial success requires both $`r-r'=O(\log N)`$ and $`\sum_i t_i^{2|e_i|}=O(\log N)`$ for a fixed schedule on input length $N$.

### Skipping the intermediate tilts can miss the original gap threshold

Start with a bounded-occurrence gap-3SAT image of $m$ clauses and absolute NO budget $`B_0=\gamma m`$. Use the [deterministic expanding-block construction](coherent-clause-response.md#raw-passing-measurements-can-miss-the-early-solution-state), selecting $k$ independent rows in each $k$-bit block to make its parity matrix square. Here $`k=\Theta(\log m/\log\log m)`$ and every block has a unique solution; the true signing can be arbitrary. Append disjoint copies on a total of $`M=\Theta_\tau(m)`$ new bits, choosing the fixed multiplicative constant below. Each old satisfying word still has exactly one satisfying extension. Write $`n_{\rm tot}=\Theta(M)`$ for the total used bits. Consider the following restricted but polynomially long schedules:

1. Start at $`|0^{n_{\rm tot}}\rangle`$. Apply any polynomial number of the **raw individual** clause pass measurements at nondecreasing tilts at most $`A/\sqrt{n_{\rm tot}}`$, for fixed $`0\lt A\le1/8`$.
2. At tilts in $`[\tau,1]`$, apply any number of the **whole-packet** pass tests on the disjoint appended blocks. The old register may be tested separately. Measure the actual word and score the original raw loss. A failed test rejects the trial.

On a $k$-site appended block the first stage's unnormalized passing state is $`O(k/n_{\rm tot})+m^{-\omega(1)}`$ in norm from $`|0^k\rangle`$. Indeed in the cited early-tracking proof the restricted path contains no singleton, so its length, and its final distance from the origin, are each $`O(kt_{\rm end}^2)`$. Its raw clause energies at the global tilt are $`m^{-\Omega(k)}`$. Contractivity controls the accumulated error for every polynomially long early history. In the second stage, if only $l$ independent packet rows are used in a block, its all-pass probability for any specified measured $X$-word from the origin is at most $`2^{l-k}(1+\tau^6)^{-l}\le(1+\tau^6)^{-k}`$. The amplitude error from the actual first stage is at most its initial norm error. Since $`k=o(\log m)`$, this error is $`o((1+\tau^6)^{-k/2})`$. Thus every specified block word has joint all-pass probability at most $`(1+\tau^6)^{-k}(1+o(1))`$.

On a fixed all-pass history the blocks factor; the old block contributes at most one. Each $M$-bit appended tuple therefore costs at most $`\exp[-M\log(1+\tau^6)+o(M)]`$. The square syndrome map is invertible, so at most $`\sum_{j\le B_0}\binom Mj`$ tuples lose at most $`B_0`$ raw clauses. Choose $M/m$ large enough that $`B_0/M<1/2`$ and $`H_2(B_0/M)<\tfrac12\log_2(1+\tau^6)`$, where $`H_2`$ is binary entropy. Consequently **every YES of this fixed complete padded gap image** has probability $`\exp[-\Omega_\tau(m)]`$ of an all-pass run returning a word even below the inherited rejection threshold. Polynomially many restarts retain this upper bound. This is an endpoint statement for schedules skipping the intermediate tilt window; measurements or corrective actions outside the stated two stages need separate analysis.

## Estimating the endpoint through classical paths at arbitrary tilts

There is also an exact trajectory expression for schedules that include the intermediate window. Gauge a consistent parity source by a solution in the proof only. For a transition along $`S,S'=S\triangle e`$, the absolute passing entry, including the possible diagonal transition, is $`\sqrt{T_e(S,Y)T_e(Y,S)}`$, where $`T_e`$ resamples $Y$ from this pair with probabilities proportional to $`t^{2|Y|}`$. Let $F$ be the law of this classical heat-bath sequence in forward order from the empty subset. Let $R$ start uniformly on the span of the used rows and run the same updates in reverse chronological order, reading its path in forward orientation for comparison. Tilts are the actual scheduled tilts of the corresponding steps. In the positive gauge every true word has the same amplitude on this span. Expanding the product and the two endpoint vectors gives the exact identity
```math
 \Pr[\text{all pass and final word satisfies}]
      =2^{-(r-r')}\left(\sum_{\text{paths }z}\sqrt{F(z)R(z)}\right)^2 .
```
In particular the squared affinity is at most the probability that the reverse heat bath reaches the empty subset, by Cauchy–Schwarz on the support of $F$. One can estimate the affinity without reconstructing a typical coherent state: sample the mixture $(F+R)/2$ and average $`2\sqrt{F R}/(F+R)`$, a number in $`[0,1]`$. A sampled path has positive mixture probability. Computing the two path probabilities only needs the local resampling tables. This identifies a classical diagnostic for the exact quantum yield for any polynomial schedule, irrespective of a small gap.

**All unnormalized final parity observables.** The same construction with phases retained is a special case of Stahlke's two-path Monte Carlo simulation. Suppose each retained operator $`K_j`$ is a direct sum of orthogonal rank-one projectors on disjoint computational index blocks. For each current word the containing block and its normalized entries must be classically accessible, with polynomial sampling and evaluation costs. A projector block $`u u^\dagger`$ supplies the heat bath choosing the next index $y$ with probability $`|u_y|^2`$. Vanishing blocks can be treated as killing. A deterministic reversible permutation has the corresponding deterministic forward and backward transitions. For the parity $`\chi_b(w)`$ of the eventual Boolean $X$-basis word, the unconditional signed mass of the all-pass run is
```math
 \mathbb E[{\bf1}_{\rm all\,pass}\chi_b(w)]
       =\langle0|K_1\cdots K_T X^b K_T\cdots K_1|0\rangle .
```
Sample forward or backward through this displayed palindrome with the middle subset translation $X^b$, both laws now started at the empty endpoint. On each path the modulus of the product of matrix entries, with both endpoints fixed, is exactly $`\sqrt{F R}`$. Evaluate its computable complex phase and multiply the preceding bounded mixture score by that phase, taking the real part. No agreement of the local signs with a global gauge is required. Zero-probability paths or paths failing the other endpoint test contribute zero. For substochastic kernels include a rejection outcome and return zero on killing. Standard bounded averaging gives inverse-polynomial additive accuracy with high confidence. For exact rational tables of polynomial bit length all products have polynomial bit length; for circuit approximations the implementation needs inverse-polynomial total-variation accuracy of the sampled path and additive accuracy of the bounded score. The tilted parity pairs at rational inverse-polynomial tilts allow stable polynomial-bit evaluation. [Stahlke, *Quantum interference as a resource for quantum speedup*](https://doi.org/10.1103/PhysRevA.90.022302)

Consequently every affine prefix of the decoded word can be estimated at the same scale by averaging over the Walsh masks of its constraints. For local lookups of shift parities, the logarithmic marginals used in the native test walk are likewise available. The estimates count rejection as zero mass; on NO the walk's upper bound holds after this subprobability weighting. A uniform constructor using only this retained class and obtaining inverse-polynomial probability of constant slack on every YES of a complete gap image would therefore give SAT in RP by the walk decision and verified self-reduction. For exact ordinary SAT, a uniform affine output readout with inverse-polynomial exact-word success on every isolated YES also suffices for RP by listing heavy projected prefixes after isolation. These are consequences of final verified success, not merely of preparing a large postselected branch. A rank-two forbidden color flat has a **rank-three passing block**, outside this rank-one simulation argument. Outcome-dependent corrections with exponentially many retained histories are also outside the fixed-sequence conclusion. [Native marginal transfer](verifier-walk-marginals.md) · [Isolated-word prefix search](quantum-source-fingerprint.md#estimating-a-decoded-marginal-from-derivatives-of-the-dual)

## Keeping the failed syndrome

For an independent list of rows $`e_j`$, compute $`v_j`$ by binary elimination so that $`v_j\cdot e_j=1`$ and $`v_j`$ annihilates all earlier rows. On a failed packet measurement apply $`X^{e_j}Z^{v_j}`$ in computational subset coordinates, and retain both outcomes. The procedure uses only the printed row masks and signs. At $t=1$, $`P_e=(I+(-1)^{b_e}X^e)/2`$. The correction flips the observed syndrome and preserves every earlier one. From **any incoming state**, checking each row of a basis once with this feedback ends inside the common passing subspace, provided all right-hand sides are consistent. The measured word then passes every dependent row as well. This repairs an unsuccessful early preparation without postselection. Gaussian elimination on the same rows is an independent deterministic word solver.

There is a quantitative finite-tilt statement for a sweep started at $`|0^n\rangle`$. Orient every new pair from its member $S$ in the old row span; then $`v_j\cdot S=0`$. Its failing vector is $`s_S|S\rangle-(-1)^{b_e}c_S|S'\rangle`$. The correction maps it to $`(-1)^{b_e}g_S`$, up to that common sign. Conjugate the state for the proof by the diagonal signs $`(-1)^{w\cdot S}`$ of any solution $w$. The pass and corrected-fail Kraus operators on the old span have respective columns $`c_S g_S^+`$ and $`s_S g_S^+`$, up to common signs, where $`g_S^+=c_S|S\rangle+s_S|S'\rangle`$. Discarding the outcome preserves an entrywise nonnegative density matrix in this gauge. Its sum of entries changes by multiplying each old entry $`\rho_{ST}`$ by
```math
             (c_S c_T+s_S s_T)(c_S+s_S)(c_T+s_T).
```
Put $`\eta_j=|e_j||\log t_j|`$. The angles $`\arctan(s_S/c_S)`$ lie between $`\arctan(e^{-\eta_j})`$ and its complement in $`\pi/2`$. The first factor is at least $`\mathop{\mathrm{sech}}\nolimits\eta_j`$, and each of the last factors at least $`\sqrt{1+\mathop{\mathrm{sech}}\nolimits\eta_j}`$. At the end each satisfying $X$-word has exactly $`2^{-n}`$ times the sum of entries as its probability, because the gauge phases agree on the final span for all solutions. There are $`2^{n-r}`$ satisfying words. Hence the unconditional final success satisfies
```math
       \Pr[\text{final word satisfies}]
          \ \ge\ \prod_{j=1}^r
          \frac{\mathop{\mathrm{sech}}\nolimits\eta_j(1+\mathop{\mathrm{sech}}\nolimits\eta_j)}{2}
          \ \ge\ \exp\!\left[-\sum_j\eta_j^2\right].
```
The last inequality follows from $`(1+s)/2\ge s`$ for $`0\le s\le1`$ and $`\cosh u\le e^{u^2/2}`$. In particular one sweep at $`t=e^{-c/\sqrt r}`$ has constant final success for bounded-arity rows, on the very same shared expanding systems that obstructed early tracking. A sum of squared log-tilts $`O(\log N)`$ already gives inverse-polynomial success. The failure Pauli is essential to this bound.

A randomized variant starts from **any** density matrix at finite tilt. Before each corrected test, apply a uniform Pauli $X^z$ in subset coordinates and forget $z$; the resulting state is diagonal in the Boolean word basis. On a single incoming word $w$, the ideal $t=1$ instrument has one certain branch and a deterministic next word $`w'=w+(e_j\cdot w+b_{e_j})v_j`$. On each subset pair the principal angle between the finite-tilt and ideal passing lines is at most $`\pi/4-\arctan(e^{-\eta_j})`$. Thus $`\|P_e(t)-P_e(1)\|^2\le(1-\mathop{\mathrm{sech}}\nolimits\eta_j)/2`$. In the ideally certain branch the amplitude leaking orthogonally to $w'$ is at most this operator norm, since the same branch correction is unitary. The entire other branch has norm at most the same quantity. Consequently the probability of returning $w'$ is at least $`\mathop{\mathrm{sech}}\nolimits\eta_j`$. Dephasing before the next test gives a classical transition law on words. Coupling to the all-ideal correction trajectory proves
```math
                 \Pr[\text{final word satisfies}]
                    \ \ge\ \prod_j\mathop{\mathrm{sech}}\nolimits\eta_j
                    \ \ge\ \exp\!\left[-\tfrac12\sum_j\eta_j^2\right]
```
from any initial word distribution, including the diagonal of an unsuccessful early state. This probability uses all physical outcomes. It needs a basis of the printed parity equations and the indicated outcome-dependent operations.

## Tilted color comparisons on fresh copies

The nonlinear rank-two coloring residual has another response to failure. Each site carries one of the three nonzero two-bit colors. The equality violation projector on edge $uv$ is the tensor product of the two single-coordinate equality violation projectors, since the two sets of sites are disjoint and the forbidden flat tests both equalities. This also follows directly from the tensor product of the rank-one coset vectors. On $X$-basis words the visibility of a single-coordinate equality test is
```math
       \eta(t)=\tfrac12\!\left(1+\frac{2t^2}{1+t^4}\right)\ \ge\ \tfrac12 .
```
In the computational pairs $00,11$ and $01,10$, the doubled off-diagonal products of the normalized violating vector are $2t^2/(1+t^4)$ and 1. Their average is $`\eta`$. The click probabilities for equal and unequal bits are respectively $`u=(1+\eta)/2`$ and $`v=(1-\eta)/2`$. For the four-bit edge projector, equal colors click with probability $`u^2\ge9/16`$, and different colors with probability at most $`uv\le3/16`$. This gap holds uniformly in **every positive tilt**, including at the small start where low energy need not separate YES and NO.

Make fresh copies of the four Boolean-basis bits onto local probes by CNOTs in that basis, and apply the rank-two measurement to the probes. For a definite Boolean word the data are untouched and independent repetitions on fresh probes estimate equality, using threshold $3/8$. $`O(\log((|E|+1)/\delta))`$ repetitions per edge call bound total error by $`\delta`$ over $`O(|E|)`$ adaptively selected calls, by Hoeffding and a union bound. This operation copies a specified orthogonal basis. Direct measurements on the data may disturb the candidate word and do not obey this repeated-probe argument. [Rank-two color projectors](affine-clause-projections.md#a-projector-with-at-most-eight-amplitudes-per-fourier-block)

For a constructive final word, initialize sites to legal colors, and process vertices in an order with at most two already used neighbor colors whenever a vertex is reached. Try its current color and then cycle through the other two via the permutation of the three legal labels, leaving zero fixed. Keep the first color passing every comparison to earlier neighbors. A 2-degeneracy order suffices. A connected graph of maximum degree three also suffices if it has a vertex $v$ with two nonadjacent neighbors $a,b$ for which $`G-\{a,b\}`$ is connected. Find such a triple by enumeration and graph traversal. Initialize $a,b$ to the same legal color, then process the remaining vertices in reverse tree order of a spanning tree rooted at $v$. Each nonroot has an uncolored parent. At the last vertex two neighbors share the same color. Thus the order works, including on triangle-free 3-connected cubic graphs with no degree-two elimination. This is the constructive Brooks coloring argument. On the event all probe decisions are correct, the resulting measured word passes every vertex and edge test. Complete parity or padding wires by their printed gates and verify. The graph ordering and noiseless color comparisons also give a classical solver on this family. A complete SAT-image constructor would have to handle color graphs outside this condition. [Lovász, *Three short proofs in graph theory*](https://www.ime.usp.br/~yw/2017/grafoes/material/Lovasz-3-ShortProofs-in-GT-JCTB75.pdf) · [Exact late-dynamics controls](../experiments/late_clause_dynamics.py)

## A classical sampler for late all-pass word tests

Consider a polynomial sequence of ordinary local orthogonal pass projectors, specified along its all-pass history. Work in the Boolean word basis that is measured at the end. On each support of dimension $B=2^k$, write $P$ for the diagonal projector on the passing words $G$ at the endpoint. Let $A$ be the actual projector, of any rank, and take a known upper bound $`d\ge\|A-P\|`$. The same-side off-diagonal entries of $A$ have size at most $d^2$, while opposite-side entries have size at most $d$. Indeed,
```math
 \|P(I-A)P\|=\|(I-A)P\|^2\le d^2,\qquad
 \|(I-P)A(I-P)\|=\|A(I-P)\|^2\le d^2 .
```
This bounds the entire bad-to-bad block by $d^2$. The good diagonal entries lie in $`[0,1]`$.

Give each good word weight $`v_x=1`$ and each bad word weight $`v_x=Bd`$. When $d=0$, take all weights one. Write $`|A|`$ for entrywise absolute value and choose
```math
 \gamma=\max\!\left(1,\max_x \frac{(|A|v)_x}{v_x}\right)
       \ \le\ 1+B(B+1)d^2 .
```
For a good row, the other good entries cost at most $Bd^2$ and the bad entries at most $B^2d^2$. For a bad row, the good entries after division cost at most one and the bad entries at most $Bd^2$. These bounds work even if $`Bd>1`$. Define the transition
```math
 T(y\mid x)=\frac{|A_{yx}|v_y}{\gamma v_x}
```
on the active bits, leaving the others fixed. Abort with the missing probability $`1-\sum_y T(y\mid x)`$. Hermiticity gives $`|A_{yx}|=\gamma\sqrt{T(y\mid x)T(x\mid y)}`$.

For step $j$ use its own weights and kernel. Start the classical trajectory from the Boolean word law of the actual input, $`p_0(x)=\|\alpha_x\|^2`$, where $`\sum_x|x\rangle\alpha_x`$ is a purification and the projectors act trivially on the unmeasured environment. Let $`p_{\rm cl}(y)`$ be the probability of surviving and returning $y$. Write $`D=\prod_j\gamma_j^2`$. Expanding the unnormalized all-pass output at a fixed word $y$ and applying the triangle inequality gives
```math
 \frac{\|(A_T\cdots A_1\alpha)_y\|}{\sqrt D}
 \le \sum_{z_T=y}
   \sqrt{p_0(z_0)\prod_j T_j(z_j\mid z_{j-1})}\,
   \sqrt{\prod_j T_j(z_{j-1}\mid z_j)}
 \le \sqrt{p_{\rm cl}(y)}.
```
The sum of squared first factors is $`p_{\rm cl}(y)`$, and the sum of squared second factors is the survival probability of a reverse run from $y$, at most one. This proves pointwise domination. In particular, for any direct verifier, classical unconditional verified success is at least quantum unconditional verified success divided by $D$. Both quantities include the probability of surviving all tests. The comparison gives no lower bound determined solely by success conditioned on all measurements passing.

For the usual tilted projectors on a fixed local predicate, the passing subspace is $`L_t\mathop{\mathrm{im}}\nolimits P`$, where in the word basis
```math
 L_t=H^{\otimes k}\mathop{\mathrm{diag}}\nolimits(t^{|S|})_S H^{\otimes k},
 \qquad 0\lt t\le1 .
```
Normalization of the tilted columns leaves their span unchanged. Every unit passing endpoint vector $u$ is within $1-t^k$ of $`L_tu`$, since $`\|I-L_t\|=1-t^k`$. Invertibility gives equal ranks, so by the principal-angle formula $`\|A-P\|=\|(I-A)P\|\le 1-t^k\le k(1-t)`$, with the zero and full projectors immediate. At bounded arity, $`D\le\exp(O(\sum_j(1-t_j)^2))`$. Thus logarithmic total squared displacement from the endpoint suffices for polynomial loss. The actual product $D$ can also be used when the coarse tilt budget is larger. This covers raw clause passes of rank seven, overlapping clauses, and nonmonotone choices along the retained schedule.

The classical procedure needs an efficient sampler for the input's measured word law, the printed local kernels along the all-pass history, and an efficient final check. In particular a hard-to-sample earlier quantum preparation must be accounted for separately. At positive rational tilts of polynomial bit length and fixed arity, form the rational matrix of tilted passing columns $`V=L_t[:,G]`$. Then $`A=V(V^*V)^{-1}V^*`$ has polynomial-bit entries, and the displayed weights with $d=1-t^k$ give exact rational transition tables. Empty passing sets give immediate rejection. Approximate sampling suffices with worst-case per-step total-variation errors $`\epsilon_j`$, including the abort outcome. Coupling the runs costs at most $`\epsilon_0+\sum_j\epsilon_j`$, where $`\epsilon_0`$ is the initialization error. Dyadic rounding of the constant-size tables can make this error smaller than half the guaranteed inverse-polynomial classical success in polynomial time. Thus a uniform procedure of this type achieving inverse-polynomial *joint* success on every YES with polynomial $D$ and sound word verification on every NO gives an RP algorithm for the underlying promise decision problem.

The quadratic scale already occurs for the single raw ternary OR clause. If its forbidden row is $f$, its failing unit vector in word coordinates has entries of modulus $`a^{3-h}b^h`$, where $`h=|x\oplus f|`$, $`a=(1+t)/\sqrt{2(1+t^2)}`$, and $`b=(1-t)/\sqrt{2(1+t^2)}`$. Put $g=a^2b$. On the three one-bit neighbors of $f$, the absolute pass matrix has diagonal $1-g^2$ and off-diagonal $g^2$. Its uniform Rayleigh quotient is $1+g^2$, so any positive weights satisfying $`|A|v\le\gamma v`$ require $`\gamma\ge1+g^2=1+\Theta((1-t)^2)`$ as $`t\uparrow1`$. This concerns the local comparison factor. The exact control multiplies the genuine rank-seven signed projectors on four overlapping ternaries, checks every output word after each projection, and verifies the full original conjunction at the end, including for a mixed word input. [Exact late-dynamics controls](../experiments/late_clause_dynamics.py)
