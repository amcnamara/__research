# Repairing private pairs over a shared quadratic space

**A public quadratic system can expose two variables that repair one output bit for every assignment of the others.** The test below finds every such output line, with no supplied affine coordinates or row basis. One can remove a basis of the lines simultaneously and repeat on the quotient. The degree allowance for static certificates stays fixed at every stage, including newly exposed pairs. A different operation, choosing one lift, can increase degree even for a single pair.

This answers the synthesis question on `recovering-simultaneous-quadratic-repairs-on-a-shared-public-space` for `choosing-one-witness-by-public-retractions-of-fully-mixed-equations`. The [affine reader](choosing-affine-retractions-from-mixed-public-equations.md) at `97a65952e` stops at the first step of the shared examples below. Its owner reproduced words 360 and 8630 on 12 and 16 bits with the [new public reduction](../experiments/repairing_private_pairs_on_a_common_quadratic_space.py) at `ae010bf43` and accepted it as a preliminary step. The owner's own 20-bit dependent example kept all 13 rows, so still needed the affine method.

## Input and guarantee

Take a Boolean quadratic map $`F:V\to W`$ over the binary field, with $n$ inputs and $m$ listed outputs, allowing dependencies. We seek a zero. The algorithm is deterministic and polynomial on all such lists. It finds a witness if the final equations can be solved by the supplied terminal method, in particular if no equations remain. It detects emptiness whenever the terminal method certifies emptiness. The public signed wrapper first uses [the existing acquisition](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py), applies the rule to the actual recovered rows and expands and checks each returned assignment. A negative conclusion for signed triples requires that the acquired system represent all possible solutions. A failed acquisition or an unsupported residual gives no such conclusion.

Write $`\beta(v,w)=F(v+w)+F(v)+F(w)+F(0)`$. For $`0\ne b\in W`$ set

```math
 S_b=\{u:\beta(u,V)\subseteq\langle b\rangle\},
 \qquad K_b=\{u\in S_b:F(u)+F(0)\in\langle b\rangle\}.
```

Both are linear spaces. The second test modulo $b$ is linear on the first space by polarization. A usable label is one for which $`u,v\in K_b`$ satisfy $`\beta(u,v)=b`$. Its plane splits orthogonally. Indeed the two cross values with any vector are multiples of $b$, so adding suitable multiples of $u,v$ kills them uniquely. Different labels have mutually orthogonal spaces $`S_b`$ since their output lines intersect trivially. Consequently there are at most $`n/2`$ labels even before the lower-term test, counting only labels supporting a pair.

For any independent set of usable labels $`b_i`$, use the joint orthogonal complement as old coordinates $z$. In this chart the map is

```math
 F(z)+\sum_i b_i(s_it_i+\alpha_i s_i+\gamma_i t_i).
```

The two coefficients come from $`F(u_i)+F(0)`$ and $`F(v_i)+F(0)`$. Complete each product by translating its arguments, absorbing the constant into its old row. A dual output basis now gives

```math
 R(z)=0,\qquad s_it_i+Q_i(z)=0. \qquad (1)
```

Here and below pair coordinates in (1) include that translation. The $`Q_i`$ may share all their inputs. In a supplied chart, deleting the private rows by an output nullspace gets exactly $R$. Solving $R$ is necessary and sufficient. Lift by setting $`s_i=1,t_i=Q_i(z)`$. In the untranslated chart the code sets $`s_i=1+\gamma_i`$ and then solves the resulting linear equation for $`t_i`$. The difficulty in a fully mixed input is locating the labels and checking that these translations affect only the intended rows.

Delete a basis of all usable output lines and repeat. There are at most $`\min(m,\lfloor n/2\rfloor)`$ individual deletions. One can also view each step on the original space by projecting the outputs alone. The discarded plane then consists of periods with zero polar and zero first differences. Keeping or deleting these coordinates cannot affect the remaining label tests. Any usable plane survives any further output projection unless its label vanishes. Hence every maximal order kills the same subspace of the original output space. To see this, fix one terminal quotient and induct over any competing sequence. If the already removed directions map to zero in the terminal quotient, its next plane must map to zero there too, or that quotient would admit another step. Interchange the sequences. This argument identifies the space of retained equations, without requiring equality of choices of lifts.

## Recovering the labels

[Wilson, version 2 of August 31, 2008, Corollary 4.5, Theorem 5.16 and Section 6](https://arxiv.org/pdf/0801.3434v2#page=16) gives the relevant prior operation. On the common polar radical quotient compute a fully refined orthogonal decomposition via adjoints. The general frame routine uses randomness, with a deterministic polynomial version at small characteristic as discussed in Section 6. This polar decomposition alone reveals the candidate lines. Each summand projection preserves $`S_b`$ by self-adjointness. Project a witnessing pair into the summands and sum their polar values. At least one summand sees $b$ and thus splits off such a plane. Indecomposability makes that summand the plane. For affine data one must return to the original space and compute $`K_b`$.

Here is the shorter operation actually used by `labels` and `blocks`. Factor out the common polar radical, of dimension recorded separately. Write $r$ for the dimension left. Skip the computation when $`r=0`$. On the quotient solve the linear equations

```math
 X^{\mathsf T}B_i=B_iY \quad(1\le i\le m)
```

for the matrices of the scalar polars. The first components form a unital matrix algebra $A$, with $Y$ unique. Every $`S_b`$ is invariant since $`\beta(Xu,v)=\beta(u,Yv)`$. Use [the Cohen–Ivanyos–Wales radical calculation](one-public-word-from-hidden-trigger-products.md) already implemented in `radical`. Write $J$ for this Jacobson radical. Compute the multiplication table and center of $`A/J`$ by linear elimination. The center is a product of finite extension fields by the structure theorem for finite semisimple algebras. In the center, $`x^2=x`$ is linear and selects a product of binary fields. In its regular action the simultaneous binary eigenlines of a basis of multipliers are exactly its coordinate lines. These give all primitive central idempotents of $`A/J`$. Splitting eigenspaces by successive basis elements keeps at most the dimension many nonzero spaces.

For each idempotent take a representative $X$ and square repeatedly to a power of two at least $r$. This gives an idempotent $E$ because $`X^2-X\in J`$ and $`J^r=0`$ by its strictly decreasing action on the nonzero successive images of the module. Record the label if $`\beta(EV,V)`$ spans exactly one line, using quotient coordinates here.

For completeness, let $e$ be the projection onto any candidate plane along its orthogonal complement. Then $`eAe`$ is a full binary two-by-two matrix algebra, since all its endomorphisms have adjoints on the plane and may be extended by zero. Hence $`eJe=0`$ and its image in the semisimple quotient is a nonzero simple corner. It meets exactly one simple factor. The central identity of that factor lies in the image of the ideal $`AeA`$. Thus the corresponding lift $X$ lies in $`AeA+J`$, and the chosen power $E$ belongs to $`AeA`$ by nilpotence modulo this ideal. It is nonzero and its image lies in $`S_b`$ by invariance. Since the quotient has zero common radical, the test records $b$. Any extra line is harmless since the actual pair is tested.

The algebra has dimension at most $`r^2`$. All these operations, including the earlier radical calculation, have polynomial cost over the binary field. For each label the tests on the original space need only kernels, linear combinations and polar values on basis pairs. For $`F=(xt,x+yz)`$ both polar labels occur but only the second passes. Adding a fresh bit $w$ to the second output permits moving $x$ and $w$ together and restores the first. Conversely $`(st+uv,xy+uv)`$ has three usable labels of rank two. Counting a separate independent row for every label would be wrong.

## One allowance through all the steps

Use the [static product space](keeping-the-degree-when-a-public-bit-has-several-repairs.md#what-a-step-has-to-preserve) $`M_D`$ in the Boolean ring. Charge the degree of a multiplier plus the cost of its row before reduction. The default row cost is its degree. For changes of row basis in this argument use a filtered basis, so that all rows of degree at most $d$ can be generated by basis rows of degree at most $d$. Such a basis is obtained by elimination of higher degrees first. Passing from the given rows to this basis cannot increase certificate costs. Every affine row annihilates the private output labels by polarization, so a filtered basis may use only old rows for its affine part, with private rows of cost two. This convention concerns price, and is unnecessary for direct witness lifting.

For one translated pair define the linear map

```math
 (Th)(z)=\sum_{s,t\,:\,st=Q(z)} h(s,t,z).
```

Both fibers have odd size, and on the private monomials the map is

```math
 1\mapsto 1,\qquad s\mapsto1,\qquad t\mapsto1,\qquad st\mapsto Q.
```

It commutes with multiplication by old functions, kills every multiple of $`st+Q`$ and never increases total degree. Direct substitution $`t=Q(z)`$ could double the degree of a multiplier over several pairs. Use that substitution for the actual assignment only.

Let $`P_d`$ denote degree at most $d$ and $I$ the ideal of polynomial functions vanishing on the current solutions. Suppose initially

```math
 I\cap P_d=M_{d+e}\cap P_d. \qquad (2)
```

A child vanishing target on the old variables pulls back by linear projection to a parent vanishing target at the same degree. Take its certificate from (2), then apply $T$. The target stays fixed. The removed row contributes zero, and the retained rows factor out of the trace with no increase in the degree of any multiplier. This proves (2) with the same $e$ at the child. No charge is incurred by affine input changes. Iterate through all prefixes, even when the next pair emerges only after the previous quotient. An interval beginning at degree one suffices to test emptiness by membership of one in $`M_{1+e}`$. A fixed $e$ makes this a polynomial size elimination on either sign. The computation of `solve` itself simply lifts through the certified pairs and uses the terminal method, without assuming (2) for unrestricted inputs.

More generally on the full field of size $q$, use the negative sum over a split pair $`st=Q(z)`$. Summation of $`-h(1-(st-Q)^{q-1})`$ over the whole plane loses at least $`2(q-1)`$ degrees since a surviving positive exponent on each summed variable must be a multiple of $`q-1`$, and exponent zero sums to zero. The count before normalization is $`q-1`$ or $`2q-1`$, giving mass one after normalization. This is a degree calculation for supplied field coordinates. Boolean affine changes need not have low degree over odd primes.

## Exact starting price

For this paragraph include degree zero in (2), and take the least nonnegative $e$ for all degrees. For (1) the exact price is

```math
 \max_{S\subseteq\{1,\ldots,k\}} e\bigl(R,\ (Q_i)_{i\in S}\bigr), \qquad (3)
```

where the $`Q_i`$ have declared cost two even if a lower term is all that survives. Keep the same row costs for $R$ throughout.

For the upper bound replace each occurrence of $`s_it_i`$ by $`Q_i`$ at its original cost. Expand single remaining factors in $`1+s_i,1+t_i`$. The resulting expression is a sum of products $`M p_M(z)`$ with $M$ using at most one complemented coordinate of each pair and $`\deg p_M\le d-|S|`$, where $S$ indexes its factors. At a fixed $z$, a pair with $`Q_i=1`$ kills both complemented coordinates. On a pair with $`Q_i=0`$, the three functions one and the two complemented coordinates form a basis on its three assignments. Products of these bases are independent. Hence vanishing is equivalent to $`p_M`$ vanishing on the zeros of $R$ where all $`Q_i`$ in $S$ are zero. Multiply the corresponding certificate by $M$. Each occurrence of $`MQ_i`$ equals $`M(s_it_i+Q_i)`$ since $M$ kills that product. All costs fit $`d+e`$.

Conversely take a degree $d$ vanishing target $p$ for a particular subfamily and multiply it by $`\prod_{i\in S}(1+s_i)`$. This vanishes on (1). Take a certificate of cost at most $`d+|S|+e`$. Push away all outside pairs by the trace. Set $`t_i=0`$ for every remaining pair and sum over the $`s_i`$. The multiplier in front of $p$ sums to one. Every row is now old, and each surviving certificate multiplier loses at least $`|S|`$ degrees since each summed variable must be present. This gives the required subfamily certificate, proving (3).

Thus a public word can be easy even when the full starting bound would have to handle arbitrary old systems, for example by taking $R$ empty and arbitrary $`Q_i`$. Equation (3) is a proof criterion. Testing all subsets as an algorithm would generally take exponential time.

## A growing comparison with the earlier public readers

Take $`k\ge3`$ old pairs $`a_i,b_i`$, $k$ private pairs and $R$ empty. Put

```math
 Q=1+\sum_i a_i b_i,\qquad Q_i=Q \quad\text{or, in a second family,}\quad Q_i=Q+a_i.
```

All $`2^{2k}`$ old assignments extend. The $k$ listed equations remain independent in their polar parts. All private output labels pass, so every equation is removed simultaneously, even when the acquisition chooses different pairs. For equal tails, (3) gives $`e\le2`$ since any vanishing polynomial $p$ on $`Q=0`$ satisfies $`p=pQ`$. For distinct tails it gives $`e\le3`$. For nonempty $S$ impose the affine equalities $`a_i=a_j`$ in $S$ by replacing coordinates. On this subspace $`p(1+Q_j)=0`$ for a fixed $`j\in S`$. A polynomial of degree at most $`d+2`$ vanishing on a linear subspace is generated by its defining linear equations with multipliers of degree at most $`d+1`$, as is seen by taking coordinates there. Replace those equations by sums of two listed quadratics. The resulting cost is at most $`d+3`$.

No proper affine fold $`x\mapsto x+h(x)v`$ with $`h(x+v)=1+h(x)`$ preserves solutions of either family. Every quadratic vanishing on all solutions lies in the row span. Indeed, in the expansion for (3) the empty coefficient vanishes identically. A singleton coefficient has degree at most one and vanishes on a full affine span. The zero set of $`Q_i`$ meets every affine hyperplane since a restriction has polar rank at least $`2k-2`$ and hence takes both values. A two-pair coefficient is constant and two zero sets meet, by the same argument on the equality of their tails. No other support occurs. A nonzero combination of rows indexed by $S$ has polar rank $`2|S|`$ plus $`2k`$ if the support size is odd, so the minimum is at least four. But every $`h(x)(F_i(x+v)+F_i(x))`$ would be a vanishing polynomial with polar rank at most two. Hence each is identically zero. Since the difference is unchanged by translating by $v$, this makes every difference identically zero. The common polar radical is zero, excluding the fold.

For the **equal tails**, the [older pattern reader](../experiments/recovering_public_patterns_for_hidden_trigger_products.py) at `99b0e7bd` also fails in every affine chart. Here are the two steps of that comparison.

1. The scalar polars are block diagonal with distinct output labels, one nondegenerate old block with the all-ones label and one plane for each unit label. Their infinitesimal preservers are block diagonal. Between two blocks, select a scalar output nonzero on one and zero on the other. Vanishing of the off-diagonal derivative forces one cross map to be zero by nondegeneracy. Reverse the roles for the other map. The generated algebra contains every endomorphism separately on each block. In symplectic coordinates it contains the infinitesimal maps $`w\mapsto u\beta_0(u,w)`$ supported on that block with scalar polar $`\beta_0`$. Composing two gives $`w\mapsto u\beta_0(v,w)`$ for nonorthogonal $u,v$. In the orthogonal nonzero case insert an intermediate vector pairing to one with both. These maps span the full matrix algebra. Thus the algebra is a product with zero radical, and the commutant used by `directions` splits the blocks. Every proposed direction lies in one block, giving at most a single affine pin within one block.

2. After this initial pin, a nondegenerate old subspace $U$ of dimension at least $`2k-2`$ remains. For an old pin take a nondegenerate complement of the radical in the hyperplane direction. Separate by orthogonality and absorb affine terms on $U$ by translation. With other variables $w$, the rows after additions are pure $w$ rows and one row $`Q_U(u)+q(w)`$ with a sum of at least two intact pair products on $U$. This shape persists after the degree-three saturation and affine elimination in [the binary step](../experiments/pinning_maximal_classes_of_affinely_hidden_binary_clauses.py). To see this, saturate the pure rows first and quotient by all their affine consequences. These consequences are included in the full closure. On that slice the saturated pure span has no remaining nonzero affine combination, unless inconsistent. Indeed the original saturated span contains the eliminated affine equations and all their products through degree two, so reducing those coordinates preserves closure. Multiplying the last row by any $u$ coordinate yields an uncancellable cubic on three $u$ coordinates, using a different intact pair. Multiplication by a $w$ coordinate instead gives a unique cubic with two $u$ variables. Multiples of pure rows by a $u$ coordinate cannot give a mixed consequence because a low cancellation would require a pure affine combination. Thus no additional mixed or affine consequence occurs. If the pure rows are inconsistent a successful word is already excluded.

   Now apply the [intact pair trace argument](choosing-affine-retractions-from-mixed-public-equations.md) at `78f1956a2`. The projection on any two intact pairs is a preserver of the low polar space. Every preserver has equal sums of its diagonal entries on each intact pair, by looking at the pure $U$ part of the derivative of the last row. The projection pairs to trace zero with all preservers. Such projections cover $U$, so the common trace kernel used by `maximal` can involve only $w$. All subsequent binary pins therefore leave the same intact space, and the required final disappearance of all equations is impossible.

These comparisons concern particular readers. Once a chart is supplied, direct assignment to the products is cheaper. They give no hardness claim for the family.

## Reproduction and limits

The [public experiment](../experiments/repairing_private_pairs_on_a_common_quadratic_space.py) at `ae010bf43` also uses genuinely different quadratic parts $`Q_i=1+\sum_j a_jb_{j+i}`$, with subscripts modulo $k$. No fixed bound for all the subfamilies is assumed here. At seed 37 the 12, 16, 20 and 24 bit mixed inputs return 360, 8630, 1017040 and 13182311. The first two were refused by the old pattern, linked six-bit and affine readers. Another mixed chain with row $`1+s_it_i+s_{i+1}`$ and no last successor exposes just one plane per stage through nine stages. The code checks all translation pairs on 300 small systems including dependencies and lifts all 1,402 remaining assignments on those tests.

The same cyclic experiment acquires both signs on 662 and 1,358 signed clauses. Intersecting with $`a_0=a_1=1`$ and requiring $`a_0a_1=1`$ or zero gives positive and negative controls on 1,076 and 1,942 clauses per sign. All eight positive assignments passed the original triples and sampled rows from [the full selector](../experiments/reading_switch_witnesses_at_the_actual_public_address_rows.py). The prescribed forced variable is set by the public sign, independently of the source marker. The separate shortened print with 3,144,952 rows verified both endpoint calls at weights 270336 and 306240 or 306242. The checks on the full print sample rows. On the full map a genuine selection uses [the proved paired split](verifying-a-public-pair-without-a-supplied-lift.md).

The [static replay](../experiments/checking_the_static_cost_of_every_private_subfamily.py) at `c87058066` gives (3) in all 240 small systems through every degree. In eight systems a proper nonempty subset costs more than both end cases. The equal and shifted families pass the mixed tests through 20 bits and both signs on 687 and 703 clauses respectively. The field control checks 207 moment bounds across primes 2, 3, 5 and 13. In [Lean](../lean/QuadraticRepairTrace.lean), `QuadraticRepairTrace.degree_preserved` proves the binary trace degree step for the four monomial groups. The remaining declarations fix old polynomials, factor old rows out and annihilate the removed row. Running `lean --trust=0 -DwarningAsError=true QuadraticRepairTrace.lean` in `lean/` with Lean 4.19 reports `Quot.sound` for `fixed` and `degree_preserved` and `propext` for `kill` and `factor`. The algebraic recovery and starting price are mathematical derivations in this working record.

The odd parity control has no polar candidate on the three pairwise exclusions, with or without the odd parity row. A nonzero direction meeting a triangle gives at least two independent derivative outputs there. This persists under overlap. Accumulating overlapping one-in-three constraints is therefore not a sequence of these eliminations. On the [fixed prime host](../experiments/check_a_fixed_prime_host_on_both_public_signs.py) all 256 center patterns and 2,048 assignment tests replayed. A line test based just on the fixed matrix could not certify a common extendible branch on the eight different singletons. This procedure uses the actual equations, including their linear and constant data, and requires the surviving system to admit its own solver. Neither reducing arbitrary clauses to the host nor exposing the host's source supplies this premise.

The next receiver test, `finding-a-public-affine-fold-without-an-invariant-activation-space`, keeps the isolated active point as an obstruction. The pair scan also declined the first seven-bit case there. A separate opportunity is to use a higher dimensional fiber with odd size on every old input, provided its directions are available publicly and one lift can be found on a polynomial clock.
