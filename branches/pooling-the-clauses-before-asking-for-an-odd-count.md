# Pooling the clauses before asking for an odd count

December 17, 2026. BIAS, family 947, r1878.

The [six sign test](six-terms-that-would-force-a-genuine-address-gap.md) would recover a genuine old word if we could reprint the constraints with the indicated fresh singleton and pair terms. Could a clause now be justified by a global random parity of **all** old violations, with the coefficients chosen from the address row itself? Boundedly many such tests of low-degree wires still cannot supply that reprint. The following obstruction allows arbitrary global justifications of bounded proof degree. With no residual clauses it even permits wires of unrestricted degree.

The obstruction concerns a way of **producing** the signed gap on the actual first affine measurement. It leaves general readers open. For example the genuine old word of the test family below is easy to find by inspection of the construction. The limitation is requiring the reprint to have a simple verification even on an impossible branch.

## A connected old source with two choices per added pair

Take the [three-matching graph](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance) with one extra pigeon. Keep the connected component containing that pigeon. Every omitted component is matched by the identity. A refutation on the retained component would use a subset of the original clauses. Write $G$ for its functional pigeonhole system on $r$ edge bits $y$, with no onto requirement. It has no polynomial calculus refutation through degree $K$ linear in $r$, by the same [Mikša–Nordström theorem, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38) and the expansion of the original graphs. The retained component grows since a bounded component with more pigeons than holes would itself admit a bounded-degree exhaustive refutation.

Adjoin $f$ pairs of new pigeons. For each pair use two fresh holes, join both pigeons to both holes and give each a third edge to a different hole of the previous pair. For the first link use two original holes of degree three. Only three original holes have the extra pigeon incident. Thus every pigeon has three choices and no hole degree exceeds four. There are no unconstrained filler names. Print demands of at least one incident edge per pigeon and at most one per pigeon and per hole.

Let $a$ be the activation. Release the unique old collision in the identity assignment with the extra pigeon at hole zero by adding $a$ to that negative pair. Require every edge to take the indicated identity value when $a=1$, choosing the straight matching in each new pair. Use the same proper three-literal padding of short clauses, with both signs of a distinct spare bit. At $a=0$ the original graph alone is impossible. At $a=1$ the prescribed word is valid and forced. Hence the source has one word. Take the usual [genuine pair generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) with these old inputs, padding with known zeros where needed.

For the proof only, set $a=0$, delete the new third edges by giving them value zero, and take either perfect matching independently on each new pair. Write $u$ for those $f$ choices. We get an injective affine old payload

```math
                          \Psi(y,u), \qquad
               (y,u)\in\mathbb F_2^r\times\mathbb F_2^f.
```

Every old clause becomes identically true, a clause of $G$, or one of its sign paddings. A padded violation is a multiple of the shorter violation through degree three. In particular $u$ varies freely for purposes of this substitution. No actual solution on this branch is asserted.

## What the attempted reprint has to certify

Keep the [genuine-word hypotheses](six-terms-that-would-force-a-genuine-address-gap.md#what-to-construct), including the sampler conditioned on the proposed first row, activation costs and a fixed remainder per term. Use $M$ clause slots, with at most one of the two demand types at each slot on a given seed. In addition assume an affine readout that gives one on any satisfying reprint, for the old activation $a$. For each seed $`\omega`$ let $`W_\omega(y,u)`$ be formal reprinted wires on the substituted input. For the next tests fix $u$ and work with Boolean functions of $y$ over the binary field. Cost $D$ means derivable from $G$ by polynomial calculus through degree $D$ on the Boolean cube.

Use the predicted bit of an accessible term on this branch, whether or not it is the actual substituted term,

```math
            P_\omega (1,\Psi(y,u))+b_\omega+c(\Psi(y,u)).
```

Use the same maps as at the real word and extend the remainder once across seeds. A tied term uses no row. Denote the three predicted literal truths by $`A,B,C`$. In the tied case take $B$ to be $A$ plus the predicted tied pair.

Require these checks for each $u$ and active seed.

1. The sum of each two predicted literals with their predicted pair, for the pairs used by the test, has cost $D$. For the tied type the only fresh pair needed is $`A+C`$.
2. The predicted violation $`(1+A)(1+B)(1+C)`$ has cost $D$. The difference of the predicted demand discrepancy and the actual discrepancy at $W$ has cost $D$. The discrepancies are $`1+A+B+C`$ and $`1+A+B`$, respectively.
3. The readout at $W$ has cost $D$, as does every set-aside clause violation at $W$. Only the wires of set-aside clauses need degree at most $d$ in $y$. With no such clauses take $d=0$.

Exact identities on formal payloads suffice for the corresponding difference checks. For example, suppose a clause holds whenever $l$ arbitrary linear combinations of old violations vanish. The combinations may depend arbitrarily on the seed, including its measured row. Call their substituted values $`H_i`$. They have cost three. If the substituted violation $V$ has degree $v$, its cost is at most $`v+3l`$. Indeed,

```math
       V=V\left(1+\prod_{i=1}^l(1+H_i)\right)
```

as Boolean functions. Expand the parentheses and multiply each nonempty term starting from one proved $`H_i`$. This example uses exact predicted literals. No rank or independence of the checks is needed.

## The bound

Let $H$ be the allowed dimension of the projection onto residual names. Put $`L=(H+2)d`$ and $`T=\sum_{j=0}^{\min(r,L)}\binom rj`$. If $`D+L\le K`$, the probability that the demanded affine system is inconsistent or has residual dimension at most $H$ is at most

```math
             2M\sqrt{24}\,T\,2^{(3r+3-f)/2}.                    \qquad (1)
```

Taking $`f=6r+3`$ reduces this to at most $`2M\sqrt{24}\,2^{-r/2}`$. This rules out the inverse-polynomial coverage needed by that [sufficient comparison](six-terms-that-would-force-a-genuine-address-gap.md#demands-on-clauses) for polynomially many slots. The graph size stays linear in $r$.

Choose a binary linear functional $`\Phi`$ on Boolean functions of $y$ with $`\Phi(1)=1`$ and zero on all consequences through degree $`D+L`$. This exists by the absence of the refutation. Fix a squarefree monomial $m$ in $y$ of degree at most $L$ and use the trace $`\phi(v)=\Phi(mv)`$. Every function of cost $D$ has zero trace by multiplying by the variables in $m$. Neither this functional nor a false setting is handed to the algorithm.

### Fresh rows after substitution

Fix one slot and one type. Its predicted literal bits have affine graph parts including constant terms, row parts in $u$, and remainders fixed across active seeds. For the first type denote the three row parts in $u$ by $`p_1,p_2,p_3`$. For the tied type take just the two from $`A,C`$. Let $`\theta`$ collect the graph coefficients and the extra constants, including the tied offset when present. There are at most $`2^{3r+3}`$ choices.

The row on the $u$ coordinates induced by a fresh row is uniform before activity, by injectivity on the $u$ directions. Hence the **unconditional** probability of activity with any prescribed induced row is at most $`2^{-f}`$. This bound also applies to each sum of two fresh singleton rows with a tested pair. To see this, add the first checks for two arbitrary active seeds. All fixed remainders cancel. The result is an affine function of $`y,u`$ of cost $D$ for each $u$. A nonzero $u$ coefficient would give two settings of $u$ whose proved functions sum to one for the same $G$. Thus the difference of the pair's row and the sum of the singleton rows on $u$ is fixed across active seeds. Translate the bound for the fresh pair by that fixed vector. The argument allows unequal laws conditional on activity.

### One trace on a random matching

Fix $`\theta`$ and $u$ and replace the two or three row values on $u$ by a string $s$, keeping the affine graph parts and the fixed remainders. In the tied case the first shift changes both $A$ and $B$. Denote the predicted violation after replacement by $`V_s`$. Form a table of **integer** zeros and ones

```math
                          t(s)=\phi(V_s).
```

At the actual row values $`s_*= (p_i\cdot u)_i`$ this table is zero by the second check. Take $E$ to be the four even shifts on three bits, or all four shifts on two bits in the tied case. The XOR of the four translated violations is the predicted demand discrepancy. Indeed an even shift reaches the all-false corner exactly once from each even input and never from an odd one. The tied shifts reach it exactly once if and only if $A=B$. By linearity and the second check the trace $e$ of the actual discrepancy is therefore the parity of the integer sum of $`t(s_*+v)`$ over $`v\in E`$.

Use the normalized real Walsh transform of $t$. Let $J$ consist of the six singleton and pair indices, or the three nonempty indices on two bits. The coset sum retains only the constant and possibly the full triple character. Since $`t(s_*)=0`$, we have

```math
 0\le e \le \sum_{v\in E} t(s_*+v)
      = -4\sum_{j\in J}\widehat t(j)(-1)^{j\cdot s_*}.          \qquad (2)
```

Write $`\tau_{\theta,j}(u)=\widehat t(j)`$. These functions are fixed independently of the remaining row choices. Their pointwise sum of squares over $J$ is at most $1/4$ by Parseval and the variance of a zero-one function. For a fixed active seed average (2) over uniform $u$. The summands become the normalized Walsh coefficients of $`\tau_{\theta,j}`$ at $`p(j)=\sum_i j_i p_i`$. Square and apply Cauchy–Schwarz. With $e$ defined as zero on inactive seeds,

```math
\begin{aligned}
  (\mathbb E_{\omega,u} e)^2
  &\le 16 |J| \sum_{j\in J}
      \mathbb E_\omega {\bf1}_{\rm active}
          \widehat{\tau}_{\theta,j}(p(j))^2 \\[0pt]
  &\le 16 |J|\, 2^{-f}
      \sum_{\theta,j}\mathbb E_u \tau_{\theta,j}(u)^2
   \le 24\cdot 2^{3r+3-f}.
\end{aligned}
```

The second line uses the unconditional row bound even after intersecting with a fixed choice of $`\theta`$, then Parseval. No pair of rows needs to be independent.

### Why one trace must detect failure

If every tested trace kills every discrepancy for a given seed and $u$, the affine demands are consistent, since their inconsistency would give a linear combination equal to one, detected by $m=1$. Suppose the residual dimension is $`h\le H`$. Use $h$ independent residual names as coordinates $Z$ on that projection. For each setting $z$ let $`I_z`$ indicate $`Z(W)=z`$, of degree at most $hd$.

On the corresponding affine slice all residual names are fixed. If their clauses are true, the readout must be one there, so the readout plus one is a linear combination of the demands and the equations for $Z$. After substitution multiply by $`I_z`$ and apply $`\Phi`$. The coordinate errors vanish, the demand terms have zero trace against every monomial of the multiplier, and the readout has cost $D$. Hence $`\Phi(I_z)=0`$.

If some residual clause fails, all three of its false-literal indicators are one on the slice. Each indicator minus one is a linear combination of the same affine equations. Telescope one minus their product, multiply by $`I_z`$ and apply $`\Phi`$. The extra multipliers involve at most two residual wires, so the total degree of each multiplier is at most $L$. The product representing the violation has cost $D$ before the slice multiplier. Again $`\Phi(I_z)=0`$. Summing over slices contradicts $`\Phi(1)=1`$. This proves that for **every** $u$ on a qualifying seed one tested trace must be nonzero. The union bound over monomials, slots and types gives (1).

## Checks and scope

The [checker](../experiments/checking_pooled_clause_signs_on_two_matching_choices.py) at f1cc7f607 checks every zero-one table with a specified zero, 1,024 cases on three bits and 32 on two. Dropping the pair hypothesis fails even on three identical uniform shifts. The table supported on $001$ is zero at both observed points $000$ and $111$ but has an odd coset sum half the time.

With `--full` the reduced [signed address fixture](what-the-old-clauses-still-allow-at-every-measured-address.md#two-signed-checks-and-their-scope) uses a connected graph on eight initial holes and 36 added pairs. The 247 old positions include three fixed padding bits. Both true words satisfy all 7,134,480 signed clauses on 1,740,700 names, with address 26. The raw guard is $-1403944$. All 32 proposed addresses under explicit affine substitutions leave exactly the 69 graph clauses on 27 variables. Dynamic binary closure at degree three has rank 2,930 on 3,304 columns and does not contain one. These finite controls test the signed projection. They are below the asymptotic matching count in (1).

[Lean 4.19 at trust zero](../lean/TracingAnOddDemandAcrossFourShifts.lean) checks both XOR identities without axioms, the coset price given the character kernel and the averaging inequality given the energy cap with standard axioms. The proof-system dual, fresh row bound, graph family and search comparison are handwritten. A term identity required only on the genuine word need not have any such proof on the false branch. Producing a useful signed measurement outside these assumptions remains open.
