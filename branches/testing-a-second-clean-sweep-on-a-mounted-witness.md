# Two clean sweeps over the same mounted SAT witness

A second pass can make the **first measured bit** encode a Forrelation test, already with one shared intermediate bit. Nonetheless a classical algorithm can **list all heavy complete words** when the controls on the intermediate string admit two small reversible summaries. The list uses the prefix probabilities of a different, explicitly constructed circuit that keeps enough mass on every desired answer.

The original circuit has no discarded records. On a connected comparison run, reading the intermediate word increased success at six variables and decreased it at ten variables for the same two-solution rule. An ordinary signed count on that family reproduces the full clean law.

## Two orders of information in the same sweep order

Write $x,u,y$ for the initial, intermediate and final source words, each on $n$ bits. Both passes process the bits from one to $n$ in the same order. At site $j$ the two gates are

```math
   U_j(l_{j-1},x_{\gt j})_{u_j,x_j},
       \qquad V_j(r_j,y_{\lt j})_{y_j,u_j}.
```

Each is a two-dimensional unitary for every fixed context. All dependence on the still original suffix in the first pass and the already finalized prefix in the second can be arbitrary and efficiently computed. Dependence on the intermediate word goes through

```math
              l_j=F_{j,u_j}(l_{j-1}),\qquad
              r_{j-1}=G_{j,u_j}(r_j),
```

with known boundary values $`l_0,r_n`$. The state sets have sizes $L,R$. Each update is a public permutation on the corresponding state set. Require polynomial size and time bounds for the two sets, the tables or update algorithms and their inverses, and the ordinary gates including precision. The rotations and updates can use the public formula. The gate controls and their reversals in the original circuit use only the other bits, so all scratch can return to zero. The given initial state is computationally tractable with efficient point evaluation and sampling of its diagonal.

For fixed $x,y$, let $W_{yx}$ be the sum over $u$ of the product of the two displayed entries at every site. This is the transition matrix. Keeping a label $u$ in the final environment changes the probability by discarding all interference between different $u$. In the first test, unequal rotations on six bits followed by their exact inverse returned the zero input to itself. Reading the middle reduced the return probability to $0.0655834355$. With a uniform superposed input, the zero probability moved from $1/64$ to $0.0068766830$. The inverse itself offers an immediate classical shortcut. We next consider arbitrary rotations, including noncommuting ones.

## A single pass that covers the answer

Use registers of sizes $L,R$ initialized at $`l_0`$ and in the uniform superposition of possible right seeds. Process the sites in order. At site $j$ apply $`U_j`$, then update the left register by $`F_{j,u_j}`$ and the right by $`G_{j,u_j}^{-1}`$, controlled by the current bit. Apply $`V_j`$ using that new right state. This is a unitary on the site and two registers for fixed outer bits. The initial state enlarged by these two independent registers remains computationally tractable. The construction is a classical description for the estimator. If the state sets are not powers of two, one can embed them in binary registers of the next larger size, extend the permutations by identity, and use exact uniform support on the original sets in the calculation.

Consider projecting the final left state onto its uniform superposition and the final right state onto $`r_n`$. For each intermediate word exactly one seed passes the right projection. The left projection prices the final left state the same way for every word. The submatrix between the stated initial and projected memory states is therefore

```math
                              W/\sqrt{LR}.
```

This is a matrix equality, including the phases, before averaging over any source. A wrong seed can affect which outputs are reached. On the selected branch every gate uses the correct right context. Orthogonality of the complementary memory subspace gives for every set $S$ of measured words

```math
    \Pr_{\rm auxiliary}[S]\ \ge\ \Pr_{\rm original}[S]/(LR).
```

Here the auxiliary measurement ignores both final registers. No projection has to succeed in an experiment on the unknown input. The [Lean checks](../lean/OrderedSweepProjection.lean) separate uniqueness of the seed from the squared-amplitude inequality. The latter uses the sum over left outcomes at the specified right state and then keeps all remaining mass.

Apply [the single pass with unobserved quantum memory](estimating-mounted-witness-prefixes-with-a-shared-quantum-register.md) at dimension $D=LR$. The auxiliary step preserves identity and the backwards estimator has second moment at most $D$. At desired original mass $`\rho`$, list auxiliary words using threshold $`\rho/D`$. With failure probability at most $`\delta`$, all the desired words appear. Cap a level at $`\lfloor2D/\rho\rfloor`$. With independent estimates to additive error $`\rho/(4D)`$, a sufficient total number of trials is

```math
          O\!\left(nD^4\rho^{-3}\log\frac{2nD}{\rho\delta}\right).
```

Indeed there are at most $`1+4nD/\rho`$ queries and $`O(D^3/\rho^2)`$ trials per constant-confidence estimate. One trial takes polynomial work for the reverse memory transfers, the input and gate evaluations, and the bounded score. The list may include spurious words. Check every proposed assignment on the original source. The [one-pass transfer](testing-connected-witness-moves-across-mounted-copy-cycles.md#what-the-list-proves) then gives SAT in RP **if** there is such a uniform preparation with polynomial $D$ and inverse-polynomial verified mass on every unique formula, after fresh isolation and reconstruction. There is a single measured source representation, and the cap applies on all trials, including NO. That preparation remains unknown. The external assumption $`\mathrm P=\mathrm{BQP}`$ would turn the resulting RP algorithm into a proof of $`\mathrm P=\mathrm{NP}`$.

This comparison uses the small interface in a different way from [Peng, Harrow, Ozols and Wu](https://arxiv.org/abs/1904.00102), who simulate clustered circuits using smaller quantum machines. Here the auxiliary calculation uses ordinary random bits. A dense context function may read all remaining old inputs in the first pass. Small circuit treewidth and a product decomposition of the controls are unnecessary. Grant [the conditional Walsh list](listing-witnesses-after-two-formula-derived-sat-phase-tables.md), [the forward projection](listing-projected-sat-witnesses-from-forward-phase-tables.md) and [the two-phase sampler](the-two-phase-walsh-return-on-a-public-sat-word.md). They have different restrictions on signs and spectra. The nonflat source test below uses rotations of unequal magnitudes controlled by signed clause counts.

## A whole output row is accessible

Fix a complete $y$. Start the adjoint calculation at its projected memory state, with a normalized vector on the $D$ coordinates. At each step from right to left apply the conjugate transpose of the site unitary to the fixed final bit and the vector. Each old bit choice gives one new vector. Their squared norms sum to one. Select by those norms and normalize, or retain unnormalized vectors throughout and use ratios to the parent mass. All outer controls are known from $y$ and the already selected old suffix.

At the end test the memory vector against the original initial register state. With no normalization the amplitude on a given old word $x$ is exactly $`\overline{W_{yx}}/\sqrt D`$. The branch probability including this last test is $`|W_{yx}|^2/D`$. Since $W$ is unitary, the sum over $x$ is $1/D$ for every fixed $y$. Thus rejection here is cheap, with at most $`\lceil D\log(1/\delta)\rceil`$ trials to leave failure probability $`\delta`$. This postselection is on a classical simulation from a **known output**, independently of the initial amplitude array. The same vector product with all bits specified evaluates each complex entry in polynomial time. One may also see this as multiplying $n$ matrices on $D$ coordinates. The ordinary overlap estimate from [Van den Nest, Lemma 3](https://arxiv.org/pdf/0911.1624#page=11) therefore evaluates individual original amplitude estimates at additive inverse-polynomial accuracy, including to filter the auxiliary list. The sum of polynomially many such probabilities is accessible by splitting the error budget.

With polynomial-bit rational site entries, the unnormalized vectors have polynomial bit complexity. Clear common denominators locally across the polynomial number of entries and multiply those denominators along the chain. Arbitrarily accurate computable gates can use the [small-trace cutoff](estimating-mounted-witness-prefixes-with-a-shared-quantum-register.md#access-error-and-transfer) with the parent weight now the squared norm of the vector. Over a bounded number $T_0$ of trials and $`n+1`$ levels per trial, removing branches of weight below $`\delta/(4T_0(n+1)2^n)`$ costs at most $`\delta/4`$ in probability. The unnormalized updates are contractions. Request enough additive accuracy for each denominator and numerator to be below that cutoff times $`\delta/(100T_0(n+1))`$ in error. Cap all trials, clip and round each binary conditional and the final projection to the same variation budget. Only polynomial precision is needed. For an entry evaluation account also for the factor $`\sqrt D`$. These are ideal-law statements up to the chosen truncation and arithmetic error.

### The domination factor is attainable

On two halves of $k$ bits, start at zero. The first pass applies Hadamards on the left half and copies its result into the right half. In the second pass XOR the right half into the left and apply Hadamards on the right half. Clean output is certainly zero. Take $`L=R=2^k`$, with updates by XOR of the left intermediate bits into the left summary and of the right ones into the right summary. The auxiliary calculation with a guessed right value $r$ and intermediate left half $b$ outputs $`(b\oplus r,c)`$ with phase $`(-1)^{b\cdot c}`$. Its final registers distinguish $b$ and $`r\oplus b`$. Ignoring them produces the uniform output. Thus the original point of mass one has auxiliary mass exactly $1/(LR)$. Append idle bits to work at logarithmic $k$. This is sharp for the indicated registers and order. A classical Bell-pair calculation solves this case directly.

### A prefix estimate need not follow

Use the first source bit as a coherent control, initialized in $`|+\rangle`$. The remaining $h$ bits have flat magnitudes, with arbitrary signs $f$ in control zero and $g$ in control one. The first pass retains the first bit and applies Walsh gates to the rest only under control one. The second applies a Hadamard to the first bit and identities elsewhere. This has $L=2$ and $R=1$. Both visits are clean. No site was reset. The first measured bit is zero with probability

```math
 \frac{1+\Phi(f,g)}2,\qquad
 \Phi(f,g)=2^{-3h/2}\sum_{u,v} f(u)(-1)^{u\cdot v}g(v).
```

In the auxiliary calculation a copy of the first bit in the left summary survives unobserved, giving a fair bit. Grant the [Forrelation comparison for the reset calculation](listing-mounted-prefixes-after-overwrites-with-mixed-parity-records.md#how-much-sign-access-actually-suffices) and [Aaronson and Ambainis, Theorem 1](https://arxiv.org/pdf/1411.5729#page=3). Estimating this one original marginal to $0.1$ with bounded error needs $`\Omega(2^{h/2}/h)`$ classical queries in the oracle promise model. That cost applies even with the ordinary uniform diagonal sampler. A formula evaluator who can inspect the signs is outside this lower bound. In particular a truthful estimate for every original prefix would be a stronger requirement than a heavy list with individual point checks.

## A nonlinear control from signed clause counts

Use the [connected family](testing-connected-witness-moves-across-mounted-copy-cycles.md#connected-example) at `938d3185`. Let $n=2m$ for odd $`m\ge3`$. Define $K(x)$ to be the number of false clauses of the original signed input. Prepare uniform magnitudes and sign $`(-1)^{[K(x)\bmod3=2]}`$. Computing $K$ reversibly, signing and uncomputing suffices. Use XOR summaries of the intermediate prefix and suffix, each starting at zero.

At a target position of the first pass evaluate $K$ on the string with the prefix filled with copies of the current left parity, the current bit zero, and the original suffix. At the second use the actual final prefix, a zero and copies of the right parity. Let $`s=(-1)^{[K\bmod3=1]}`$ from the respective evaluation. The rotation is

```math
    \frac{1}{\sqrt{p^2+q^2}}
    \begin{pmatrix}p&-sq\\[0pt]sq&p\end{pmatrix},
    \qquad (p,q)=(3,4)\ \text{then}\ (5,12).
```

All source-dependent controls involve only the other bits. The signed initial state and test formulas are public. No satisfying assignment is supplied. Work is erased before measuring. These unequal entries act in both passes, and neither is the inverse of the other.

| Variables | Solutions | Clean success | Measure the middle | Ignore auxiliary summaries |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 1 | 0.000335586 | 0.007628728 | 0.021705585 |
| 6 | 2 | 0.027391527 | 0.092796792 | 0.112644637 |
| 6 | 0 | 0 | 0 | 0 |
| 10 | 1 | 0.000380707 | 0.000717003 | 0.000421563 |
| 10 | 2 | 0.006955145 | 0.002002859 | 0.002197633 |
| 10 | 0 | 0 | 0 | 0 |

These are terminal probabilities, rounded after exact arithmetic. With the sign alone and no sweeps use $`A/2^n`$ for $A$ solutions. On both measured sizes this exceeds the clean success in the unique case. Realize each source update by [clearing and remounting its canonical stations](testing-connected-witness-moves-across-mounted-copy-cycles.md#the-register-and-the-physical-controls). The [two time laws](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#preparation-clock-and-costs) multiply the columns respectively by $1/T$ and $1/2$. Here $T$ is common padded clock length at the given input length. Include all writer work, both scans, preparation, routing and the full clause checks at every trial. The indexed circuit uses $`O(n)`$ scans of the whole formula for the signs and polynomial extra work for routing. At desired absolute gate-induced event error $`\epsilon`$, the sum of the unitary norm errors need be at most $`\epsilon`$ by telescoping. For a fixed universal gate set closed under inverses the [Solovay–Kitaev algorithm](https://arxiv.org/abs/quant-ph/0505030) suffices at polynomial cost. In this instance conjugating each fixed real rotation by a sign changes the direction, so the controlled choice also has an ordinary gate description. Repeated preparations to attain constant probability at positive success $p$ cost order $1/p$ trials including time loss. There is no all-input lower bound on success here.

### A separate classical sampler for this family

Return to zero-based site indices as in the connected input. Replace bit $`x_i`$ in the counting rule by its discrepancy with $`[3\mid i]\oplus(i\bmod2)`$. Let $a,b$ count discrepancies on even and odd positions. Then

```math
 K(x)=m(a+b)-2ab
    +2[\text{pin present}](1-x_0)
    +[\text{reversed edge}](1-2(x_0\oplus x_1)).
```

The first term counts cross pairs with unequal discrepancies. The other terms are the duplicate pin and the reversal of a pair normally requiring equality. Modulo three the required data form a 36-element additive group, with two ternary counts and two binary special bits. Sum the contributions of any subset of positions. This computes each trial control by adding the artificial constant part and the actual part.

Fix an output $y$. A left-to-right signed sum guesses the group total of the old word and its initial sign, and the initial right parity. Begin at left parity zero. At each site sum over the two old and two intermediate bit choices. Subtract the old contribution from the guessed remaining total. This gives the old suffix for the first control. For the other control the running group sum on $y$ gives its prefix. Update both parities by the intermediate bit, using the left before and the right after that operation. Multiply by the two rotation numerators. Finish only at zero remaining total and zero right parity, summing both left outcomes. Every history gets one consistent guess. Divide the result by $`2^{n/2}65^n`$.

For probabilities of arbitrary output prefixes use **two copies** of this signed sum. Keep the same final bit in both at each step. Sum both possible common bits once past the requested prefix. Track one common output group value. This uses at most $`36(4\cdot36)^2`$ states per position. The denominator is $`2^n65^{2n}`$ and numerators have $`O(n)`$ bits since each step has bounded branching and bounded integer coefficients. Direct prefix self-reduction therefore samples the law in polynomial expected time by exact integer draws, or to prescribed variation error with a polynomial cap by rounding each conditional to the desired error divided by $n$. On the promised signed family, direct path propagation with both first bits and verification is cheaper for finding a satisfying word. The general listing proof does not assume that either group calculation is possible.

## Evidence

Run `python3 -B experiments/reversing_a_second_sweep_on_a_mounted_witness.py --physical` at `23919dbcb`. The [checker](../experiments/reversing_a_second_sweep_on_a_mounted_witness.py) in a clean archive scored all 192 six-bit words on the three 577,080-clause streams, with the `6c3ed0f0` writer hashes. It contracted every original six-bit output and every auxiliary probability again by the independent 36-state group calculation. For ten bits it checked nine such entries including every solution, with source verification only. The 195 full reverse rows have the claimed memory success and agree on the signed input amplitude. The checker verified the sharp examples through $L=R=32$ and all 256 four-address sign pairs. The initial inverse control took 45 seconds. At 215 seconds the signed comparison had matched every six-bit amplitude after projection.

At `../math` revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` with Lean 4.19.0 run

```sh
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/OrderedSweepProjection.lean
```

The signed archive reports `propext`, `Classical.choice` and `Quot.sound` for `path_sum` and `projected_coverage`. The latter uses the unnormalized vector of path sums before dividing by the square root of the number of guesses. The circuit implementation, probability estimates and cost are separate arguments. [Initial obligation](../metrics/lean-search-benchmark/captures/bounding-the-projection-of-a-guessed-right-summary.json)
