# Listing heavy words through many globally controlled pairs of sweeps

A classical randomized algorithm can still list **every heavy complete source word** after an arbitrary number of disjoint groups undergo two sweeps each. A group may read every earlier final bit and every later original bit. Group lengths can grow. The ordered intermediate summaries must be small and reversible, as in [the single pair of sweeps](testing-a-second-clean-sweep-on-a-mounted-witness.md).

The price of projecting the two summaries is paid only at the group straddling a prefix boundary. All completed groups can be reversed by separate local retries. Crucially **the auxiliary distribution can change at every depth of the list**. Applying the same replacement to every group at once can give exponentially small mass to an answer with probability one quarter.

## What the input supplies

Partition the $n$ bits in order into $b$ consecutive nonempty groups. A group finishes both sweeps before the next begins. The exterior controls are read unchanged by the entire group. At group $j$ call them $p$ and $t$, the earlier completed output and later untouched input. Both may influence all gates and reversible summary updates. In this section local subscripts within a group start at one. With fixed $p,t$ take the following gates and intermediate states on a group of length $h$.

```math
\begin{aligned}
 U_i(l_{i-1},x_{\gt i})_{u_i,x_i},\qquad
 &V_i(r_i,y_{\lt i})_{y_i,u_i},\\[0pt]
 l_i=F_{i,u_i}(l_{i-1}),\qquad
 &r_{i-1}=G_{i,u_i}(r_i).
\end{aligned}
```

Here $x,u,y$ are local old, intermediate and final words. For each context the gates are unitary on one bit. The updates are permutations, with public boundaries $`l_0,r_h`$. Use public padded state counts $`L_j,R_j`$ independent of the actual context, and write $`D_j=L_jR_j`$ and $`D_*=\max_j D_j`$. Require polynomial bounds on these counts and on computing the operations, their inverses, controls and amplitudes to requested bit precision. All intermediate workspace returns to zero. The original circuit measures the source alone.

The initial normalized source has efficiently computable amplitudes $a$ and efficient sampling from $`|a|^2`$, in the sense of [Van den Nest](https://arxiv.org/pdf/0911.1624#page=11). It can be entangled between groups. A quantum algorithm must independently account for its preparation.

### Two uses of the local projection

Grant the [whole-row calculation](testing-a-second-clean-sweep-on-a-mounted-witness.md#a-whole-output-row-is-accessible) at `23919dbcb`. For fixed $p,t$ it gives the following operations.

1. The local transition matrix $W$ is a submatrix of a single sweep $A$ on enlarged memory. Start at $`l_0`$ with uniform right seed. After each $`U_i`$ update the left by $F$ and the right by inverse $G$, then apply $`V_i`$. Project the final left state onto uniform and the right state onto $`r_h`$. Between these two normalized memory vectors the matrix is $`W/\sqrt{D_j}`$. The boundary vectors may be controlled by $p,t$ using clean changes of basis. In that case use a **common final projected vector** after the controlled change of basis. The right projection and left uniform vector after alignment have no context label.
2. For a complete local output $y$, start in the final projected vector. Move backwards through the enlarged sweep. Each old-bit choice supplies a memory vector, with probabilities given by squared norms. Project onto the initial memory vector at the end. Acceptance is exactly $`1/D_j`$ for every $p,t,y$, by the matrix identity and row normalization of $W$. Upon acceptance the law is $`|W_{yx}|^2`$. Evaluating this one entry, including its phase, uses the same transfers along a specified $x$, with a final factor $`\sqrt{D_j}`$.

If any boundary values vary with $p,t$, absorb the initial change of basis at the start of the enlarged group. When only part of that group is run, its exterior is known in the adjoint calculation. Its eventual final alignment also leaves the prefix unchanged. The controlled blocks require no conditioning of the **initial source sampler**.

## One normalized comparison at each depth

At a depth $k$ exactly between groups take the true prefix law and set $D=1$. Inside group $j$, keep every other operation unchanged and replace just that group by $A$ with memory ignored. Use $`D=D_j`$. Call the resulting probability of prefix $z$ at this depth $`q_k(z)`$. Projection of the entire enlarged computation on the single final memory direction gives the true state divided by $`\sqrt D`$, since later operations never touch this memory. The equality holds on coherent superpositions of all contexts. The two orthogonal memory directions contribute nonnegative probabilities after tracing out memory. Consequently for the original word distribution $P$,

```math
   P[\text{prefix }z]\le D q_k(z), \qquad
   \sum_{z\in\{0,1\}^k} q_k(z)=1 .
```

Stop the calculation of $`q_k`$ exactly at the cut. Every subsequent operation preserves the prefix. This last step is essential inside a group. It applies to the enlarged single sweep even though the original two-sweep prefix is generally unfinished.

### Adjoint draw

Fix $z$ and the old suffix $s$ after it. The suffix includes the unvisited part of the current group. Use $i$ for the old prefix together with the initial memory basis index. Write $`R_{mi}`$ for the row to the observed prefix and final memory basis state $m$, at this $s$. These rows are orthonormal. They arise from a unitary on prefix and memory with $s$ fixed, before substituting a particular initial memory state. At a boundary use trivial memory.

* Draw $m$ uniformly among the $D$ possibilities. Reverse the unfinished group up to the cut, using normalized squared norms for each old-bit branch and then the old memory index. The earlier exterior is given by $z$ and the later one by $s$. If the initial memory preparation needs those exterior controls, reverse it before drawing the index.
* Visit the completed groups backwards. At each group the earlier output is still part of $z$. Its later **old** exterior is precisely the bits drawn so far followed by $s$. Use the complete local row sampler. Retry only the current group on rejection. Conditional on all previously drawn bits its successful distribution is normalized. In particular one saves the old bits already drawn.

For specified $i,m$ the row entry is the product of the partial row entry and these conditional whole-group entries. Indeed at an interface every earlier group already has its specified final bits, and every later group still has its specified old bits. Thus the product is an amplitude with no sum over an unspecified interface. Its squared magnitude is exactly the probability of the successive successful choices given $m$. With $`E=R^\dagger R`$ and $`p_i=E_{ii}`$, mixing over $m$ therefore gives $`p_i/D`$. Compute any $`E_{iu}`$ by summing the $D$ row products at the same suffix. Apart from evaluating the controls, dense transfers for a specified row require $`O(nD_*^2)`$ arithmetic operations.

### Score, clock and accuracy

Take $`(i,s)`$ by the initial diagonal sampler, including the fixed independent memory input if present. Absorb the memory preparation in the circuit, so this extra input can be zero. At this very $s$ draw $u$ by the adjoint procedure. Use the [shared-memory score and second moment](estimating-mounted-witness-prefixes-with-a-shared-quantum-register.md#estimator-and-sharp-second-moment) with $`a_i=a(i,s)`$ and charge $D$.

```math
 H=D\,\frac{2\Re(\overline{a_i} E_{iu}a_u)}
                  {|a_i|^2p_u+|a_u|^2p_i},
 \qquad
 \mathbb E H=q_k(z),\quad |H|\le D,\quad \mathbb E H^2\le D .
```

Assign zero at denominator zero. The proposal probability is the first denominator term divided by $D$. Symmetry in $i,u$ yields the expectation. The second moment follows from $`E^2=E`$ and the harmonic-mean bound of the cited calculation. All suffixes are averaged with their true unconditional contribution, even when individual suffixes are extremely rare.

For requested original mass $`0\lt\rho\le1`$, estimate each tested $`q_k(z)`$ to $`\rho/(4D)`$. Extend a prefix when its estimate reaches $`3\rho/(4D)`$. Each original word of mass at least $`\rho`$ survives. Every retained prefix has comparison mass at least $`\rho/(2D)`$ at this level. Abort a trial that would retain more than $`\lfloor 2D/\rho\rfloor`$ prefixes. This count uses normalization within just that depth. It needs no relation between the comparison laws at consecutive depths.

With fresh independent draws conditional on each query, medians of means and a union bound suffice for overall failure at most $`\delta`$. Reserve one third of this allowance each for ideal estimates, retries and numerical accuracy. A sufficient total draw bound $M$ from at most $`1+4nD_*/\rho`$ queries is

```math
 M=O\!\left(n D_*^4 \rho^{-3}
            \log\frac{6nD_*}{\rho\delta}\right).
```

One draw uses at most $`\sum_j D_j`$ expected whole-group attempts. Cap group $j$ per draw at $`\lceil D_j\ln(3Mb/\delta)\rceil`$ attempts, since the conditional probability of failing all is at most $`\delta/(3Mb)`$. Bounded clocks apply even when the input has no solution. Retrying all groups together could cost $`\prod_j D_j`$.

For clarity, the precision requirement is polynomial even without lower bounds on individual path probabilities. To implement a whole local draw before rejection, compute squared norms of **unnormalized** branch vectors. They are the probabilities of old suffixes reached in that local attempt. For the final projection include an accept and reject outcome. At most $`(n+2)2^n(D_*+2)`$ branch nodes occur in one such tree, a bound used only in the error estimate. Let $B$ bound the total number of attempts, partial draws and initial samples in the capped algorithm. Set the local tiny-mass cutoff so that this node count times the cutoff is below $`\delta/(100B)`$. Continuing arbitrarily at smaller masses changes the total law within that allowance per tree. Away from them, compute norms to error less than the cutoff times $`\delta/(100B(n+2)(D_*+2))`$ with extra constant slack. Normalize nonnegative approximations and round coins to the same conditional precision. Coupling the resulting draws and calling the initial sampler to the same total error budget costs at most the reserved accuracy allowance after reducing these constants if needed.

For a score there are at most $`2^{2n}D_*^2`$ triples $`(s,i,u)`$. Their proposal probabilities are bounded by the score denominator. Treat denominators below $`\delta/(100M2^{2n}D_*^2)`$ the same way. Use a guard interval of a factor two around each cutoff, with accurate comparison outside that interval. On the remaining events, errors smaller than the cutoff times $`\rho/(100D_*^2)`$ in numerator before the $D$ factor and denominator give score error below $`\rho/(8D_*)`$. Use the other half of the estimation tolerance in the ideal median bound. The transfer matrices along fixed output and input paths are contractions. Their products, the polynomially many row terms and normalization by at most $`\sqrt{D_*}`$ per whole group take polynomial bit precision by ordinary telescoping, evaluating each complete entry before multiplying them. Thus the bit costs include $n$ and logarithms of all capped counts and inverse tolerances. The argument never constructs the full branch trees.

### Scope of this transfer

A whole group of logarithmic length would already admit elementary unitary tables. Here groups may be much longer. Even the first enlarged group can contain the [Forrelation marginal](testing-a-second-clean-sweep-on-a-mounted-witness.md#a-whole-output-row-is-accessible) with exponentially many data settings and two memory states. In that oracle comparison a general true first-prefix estimator cannot be supplied by elementary regrouping in this order. No oracle lower bound is being inferred for publicly inspectable clauses.

For a SAT consequence measure the source itself, clearing all other work and remounting only the canonical station lift. A unique source witness then gives one measured word. If a uniform construction of this kind puts inverse-polynomial verified mass on every unique positive formula, use the [isolation and list reduction](testing-connected-witness-moves-across-mounted-copy-cycles.md#what-the-list-proves). Build the circuit and the controlled groups afresh for each isolated formula, verify the original assignment recovered from every listed word and retain both clocks. This would give SAT in RP and thus $P=NP$ under the external premise $`\mathrm P=\mathrm{BQP}`$. The needed universal construction remains open. A decision encoded in a marginal with no heavy complete words lies outside this inference.

## Controlled examples and cheaper samplers

### Bell pairs

A block starts with $a,b$. Write $d,g$ for two bits computed from the exterior. Use a Hadamard on $a$ with intermediate result $t$, then XOR $t$ into $b$. XOR the new second bit and $d$ into $t$ in the second sweep, then apply a Hadamard on the second bit and flip its output by $g$. The output is $`(b\oplus d,a\oplus g)`$ with phase $`(-1)^{ab}`$. Thus a classical sampler draws the original diagonal and follows a permutation. Use independent blocks by setting both controls to zero, or let $d$ be the parity of the past XOR the indicator of at least two future ones and $g$ the parity of the future XOR the indicator of at least two past ones.

A fixed basis input with both auxiliary registers ignored gives all four local outcomes uniformly. Indeed for a fixed output, the two choices of $t$ leave distinct left states and each fixes the guessed right seed. At five groups the cost of conditioning on all projections is 1,024 expected independent attempts, while an unfinished first bit in one replacement is fair on a basis word. This contrast was observed within 194 seconds, on every basis input at one, three and five groups. Each block here has only two sites.

### Growing groups with a public signed calibration

Use even $`m\ge2`$ groups of $h+1$ bits. The first bit in a group is the control, followed by $h$ data bits. Start each group in

```math
  \frac{|0\rangle|0\rangle^{\otimes h}
             + |1\rangle|+\rangle^{\otimes h}}{\sqrt2}.
```

This takes one Hadamard and $h$ controlled Hadamards per group. Its diagonal and amplitudes are immediate. Number groups from zero. Let $c$ be the original control word. In the first sweep of group $j$, sign its control by the parity of all later controls on the opposite parity of index, meaning multiply by

```math
             (-1)^{c_j\sum_{r\gt j,\ r-j\ {\rm odd}}c_r}.
```

Save the control as the reversible left summary by XOR. Apply Hadamards to each data bit just when this control is one. Both branches now have all data zero. In the original sweep the summary is computed from the control as needed and cleared. An enlarged single sweep instead retains that control coherently in its memory.

In the second sweep apply a Hadamard to the control and flip its output by the indicator that the earlier final controls start with one and end with zero. The empty prefix has indicator zero. If the new control equals one, apply a Hadamard to every data bit. Right memory has size one. The first sweep thus reads future inputs, and the second really depends on earlier outputs starting at three groups.

Without the output flips the combined phase is $`(-1)^{AB}`$, where $A,B$ are the parities on the even and odd groups respectively. Each cross pair contributes once. The later-input signs commute past earlier Hadamards on other controls, and the flips only relabel the final outcomes by an invertible triangular map. For the Walsh sum, any frequency nonconstant on either shore cancels by toggling two controls there. On shore-constant frequencies the absolute normalized sum is $1/2$, by summing over $A,B$. Consequently the true distribution is sampled exactly by two fair independent shore bits, the triangular relabeling, and fresh fair data only on groups whose new control is one.

Ignoring every enlarged memory, or dephasing after each first sweep, removes all off-diagonal terms between different control words. Each original control word then gives uniform measured controls. At the all-zero target the two laws have respective masses $1/4$ and $`2^{-m}`$. Dephasing just one control averages the clean Walsh law with its translation by the corresponding unit vector before the triangular relabeling. At two groups this gives the same probability. At four or more the translated shore-constant set is disjoint and the new zero mass is $1/8$. The first two-group check rejected a proposed universal halving, and the checker retains that exception.

For the signed family take $`m\equiv2\pmod4`$ and $h$ even, with $`n=m(h+1)\ge6`$. At the end XOR bit $i$ with $`[3\mid i]\oplus(i\bmod 2)`$ using zero-based indices. These are the public [connected parity formulas](testing-connected-witness-moves-across-mounted-copy-cycles.md#connected-example). The gauge is deliberately a known solution of the positive examples. Direct propagation and verification on the two roots is cheaper again. The unflipped all-zero and all-one controls survive the triangular relabeling. Only the latter require all $mh$ data coins to match the complementary solution. Terminal success is therefore as follows.

| Source | Clean | All enlarged memories ignored |
| --- | ---: | ---: |
| Unique | $1/4$ | $`2^{-m}`$ |
| Both roots | $`(1+2^{-mh})/4`$ | $`(1+2^{-mh})2^{-m}`$ |
| Reversed edge | 0 | 0 |

At six source bits with two groups the columns tie at $1/4$, $17/64$ and zero. At 18 bits with six groups the first two pairs are $1/4$ versus $1/64$ and $4097/16384$ versus $4097/262144$. The larger signed check enumerates all source words. The full data-register check at four groups uses 12 sites, outside this odd-shore formula family.

### Unequal rotations and the actual verifier

On the same six-bit signs also use groups of lengths one, three and two. Apply [the unequal rotations](testing-a-second-clean-sweep-on-a-mounted-witness.md#a-nonlinear-control-from-signed-clause-counts) and initial sign of the earlier experiment. Fill only the **current group's** local prefix or suffix with the corresponding intermediate parity, leaving the full exterior in its actual context. No output calibration is used here. Direct reversible evaluation uses a linear number of signed clause scans in the number of sites, plus the ordinary parity and routing work. The classical 36-state discrepancy calculation of the parent still works on the promised family. Retain the global count total, subtract the old contribution as each site is visited and carry the common output count. At each group boundary start the left parity anew and sum the two choices of local right seed, keeping only paths ending at zero right parity. For a true prefix probability take two copies with common outputs and then sample by conditional probabilities. The constant local state counts and linear-size integer numerators are unchanged.

| Source | Clean terminal success | Largest second moment among all tested cuts |
| --- | ---: | ---: |
| Unique | 0.045111155 | 2.575109 |
| Both roots | 0.047358486 | 2.575109 |
| Reversed edge | 0 | 2.575109 |

The second moments use $D=4$ inside a group and $D=1$ between groups. The checker compares all prefix scores by exact integer or rational operations. It independently expands the original evolution with signed amplitudes and no auxiliary memory, tests every local adjoint normalization and every product row, and checks all six levels for all three inputs.

Use [the mounted source move](testing-connected-witness-moves-across-mounted-copy-cycles.md#the-register-and-the-physical-controls) and [the two clock laws](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#preparation-clock-and-costs). Extract the source, clear the canonical stations, compute and erase all gate controls, remount and clear the extraction. For the growing calibration even direct recomputation of all controlled parities needs only quadratic Boolean work before routing. The initial state, gate synthesis, tape movement, clock and full literal checks count on each trial. Uniform history on a common padded length $T$ gives terminal verified mass divided by $T$ and the second time law gives half. For positive trial probability $p$, charge order $1/p$ independent trials for constant confidence. A unitary synthesis error budget guarantees the same additive event error by summing gate norm errors. The auxiliary draws and their retries are classical computations, separate from physical preparation.

## Reproduction

At `069571a0b` run

```sh
python3 -B experiments/listing_prefixes_through_controlled_pairs_of_sweeps.py --physical
```

The [signed checker](../experiments/listing_prefixes_through_controlled_pairs_of_sweeps.py) in the clean archive rescored every one of the 192 six-bit words on the three 577,080-clause files with the archived byte digests. Its 1,024 adjoint rows per formula include distinct suffixes and terminal memory choices, with 64 empty-prefix base cases. It also checked every data-register word at six and twelve bits and the source-level 18-bit result. The 50-group line is analytic arithmetic only.

The [Lean file](../lean/OneAlternativeLawPerPrefixLength.lean) checks conditional row normalization, heavy-prefix survival, retention and the level cap. It uses no consistency premise between successive levels. At the sibling `../math` revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` run

```sh
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/OneAlternativeLawPerPrefixLength.lean
```

All four results passed with Lean 4.19 and `propext`, `Classical.choice` and `Quot.sound`. [Initial obligation](../metrics/lean-search-benchmark/captures/charging-the-list-of-prefixes-to-one-auxiliary-law-at-each-depth.json). The circuit identities and runtime analysis are separate arguments.
