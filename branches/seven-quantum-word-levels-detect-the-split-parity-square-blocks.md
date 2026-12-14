# Seven quantum word levels detect the split parity-square blocks

A direct argument on three unit vectors sharpens the detecting level to two and gives $k/(547560000M)$ rejection there. The formal refutation below supplies a separate certificate in the classical clause variables with an explicit coefficient budget. [Sharp detecting level](the-second-quantum-moment-level-detects-the-printed-parity-square.md)

In the connected $M=240q$-clause print with $k$ contradictory parity squares, every level-seven three-device singleton moment solution has

```math
   \frac{k}{M\cdot4442233455253289582405281035076644}
       \ \le\ \delta\ \le\ 1-(1-8k/(15M))^3
```

when $`\delta`$ denotes the **minimum** rejection at that level. The lower bound holds for every feasible solution, and a deterministic classical table attains the displayed upper bound as its own rejection. In particular at $k=q$ the level-seven rejection exceeds $`2^{-120}`$, uniformly in the total print size. Allowing arbitrary mixtures of contradictory and even squares gives sharp order $k/M$. The other expanding guarded family needs linear word level to detect any rejection at all. Both families have explicit perfect two-device Pauli strategies when all their squares are the original contradictory ones. [Fractional packing and the literal upper strategy](quantum-rejection-from-a-supplied-short-classical-clause-refutation.md) · [Expanding family with linear detecting level](the-first-detecting-quantum-moment-level-for-singleton-clause-answers.md)

The certificate is a refutation $`-1=\sum hR`$ using only one contradictory square's 168 private printed clauses. Each $R$ is one legal-clause completeness, idempotence, orthogonality or named conflict relation. Its maximum formal degree is 14. The executable construction gives an upper bound $B=2696855312167$ on its sum of absolute coefficient costs after expansion. Its straight-line circuit has 11,727 nodes, including 4,032 distinct literal conflict leaves. All $q$ private supports are disjoint in their row addresses. Substituting $d=7$ and $B$ into the supplied-refutation bound proves the formula. It suffices to use just the $k$ contradictory supports. [Construct the refutation circuit from numbered rows](../experiments/refuting_one_split_parity_square_in_classical_clause_variables.py)

## Moving a bit between actual occurrences

Let $`P_r=\sum_a p_{r,a}`$ and $`X_{r,v}^b=\sum_{a:a(v)=b}p_{r,a}`$ for a named site $v$ of row $r$. For another row $s$ containing that very name, the formal identity

```math
 X_{r,v}^b-X_{s,v}^b
 = X_{r,v}^b(1-P_s)-X_{s,v}^b(1-P_r)
   +\sum_{a,c}(\mathbf1_{a(v)=b}-\mathbf1_{c(v)=b})p_{r,a}p_{s,c}
```

uses only legal conflict terms whenever the coefficient is nonzero. It has degree two. In one row the product of several bit indicators can be replaced by the sum of the labels matching all those bits. Intersect the answer sets one bit at a time and use $`p_{r,a}p_{r,c}-\mathbf1_{a=c}p_{r,a}`$. The formal proof has degree at most the number of factors when there are at least two.

Each of the nine unsplit square variables has eight occurrence clones in a directed cycle. For each clone $u$, use its unique original primary row to define $`U_u^b`$. On an edge $`u\to v`$, the two private guard rows $g,h$ have signed clauses $`(\neg u,v,z)`$ and $`(\neg u,v,\neg z)`$. Transfer the two indicators in $`U_u^1 U_v^0`$ separately to row $g$ by the preceding identity. In row $g$, their product reduces to the only legal label $a$ with $u=1,v=0$. Every legal label of $h$ conflicts with $a$ on one of the three named sites. Thus

```math
        p_{g,a}=p_{g,a}(1-P_h)+\sum_c p_{g,a}p_{h,c}
```

is a representation in the allowed relations. This proves $`U_u^1U_v^0=0`$ with formal degree at most three. For a directed path of length $`L>1`$, bisect at a middle clone $z$. Write the product as

```math
  (U_u^1 U_z^0)\,U_v^0+U_u^1\,(U_z^1 U_v^0)
                    +U_u^1 U_v^0(1-P_{r(z)}).
```

The two shorter implications supply its first two terms. As $`L\le7`$, the path proof has degree at most six. The paths in the two directions give, for either $b$, a proof of

```math
 U_u^b-U_v^b
 =U_u^b(1-P_{r(v)})-U_v^b(1-P_{r(u)})
       +U_u^b U_v^{1-b}-U_u^{1-b}U_v^b
```

at the same degree. All referenced guard rows stay in this square.

## The constant identity

Choose the first clone for each of the nine original variables. For each of the 512 possible bit words $z$, form the degree-nine product $`m_z`$ of its nine chosen bit indicators. Some original parity check fails, by multiplying the six parity signs, and one of its four ternary exclusions is false. Replace its three factors in $`m_z`$ by the corresponding bits of that particular primary row. Each replacement multiplies a degree-six copy proof by eight other linear bit indicators. The three bits now specify the unique forbidden pattern of that row, so their product collapses to the empty sum. Multiplying this last identity by the other six factors proves an ideal representation of $`m_z`$ of degree at most 14.

Summing the $`m_z`$ as formal polynomials gives the product of the nine completeness sums at the roots. The difference between one and that product telescopes with one completeness relation at each root. Add these identities and change sign to get the constant $-1$. This derivation proves the full polynomial identity in independent formal row indicators. Its multipliers do not assume that different clones are already equal.

For the coefficient calculation, a variable leaf costs one. A completeness relation costs eight, a diagonal row product costs two, and an off-diagonal or conflict product costs one. An addition adds costs and a product multiplies costs. Only one factor of any product contains a relation. Thus these rules upper-bound the normalized mass even when the circuit reuses a subproof. The checker verifies each basic relation against its received row labels and tracks the maximum degree and coefficient bound at every gate. Three distinct placements gave the same degree and mass. On each placement, 15 field evaluations checked all coefficients after restricting the degree-14 output to one affine line of arbitrary formal label values. The general identity is the derivation above. [Independent literal-address and coefficient audit](../experiments/check_the_degree_fourteen_refutation_of_the_split_parity_square.py)
