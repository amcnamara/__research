# The best exact NAE optimum can miss the original SAT cutoff

There are connected satisfiable signed OR formulas on $9k$ names and $15k$ clauses in which **every** assignment minimizing the number of monochromatic signed triples violates at least $k$ original clauses. The best tie, including both orientations, attains exactly $k$. All clauses use three distinct names, every name occurs exactly five times, and all signed clauses are distinct. Four clauses per packet share an unsigned scope. The resulting fraction $1/15$ exceeds the original strict $1/16$ cutoff. A signed-majority word computed from the very same input satisfies every row. [Constructor, exact tie census and native scores](../experiments/check_best_nae_optima_on_satisfiable_five_use_sat.py)

## Fifteen signed rows on nine names

For each $(a,b,c)$ in $(1,2,3),(4,5,6),(7,8,9)$, take the four OR clauses

```math
(-a,b,c),\quad(-a,b,-c),\quad(-a,-b,c),\quad(-a,-b,-c).
```

Append $(-1,-4,-7),(2,-5,-8),(3,-6,-9)$. Minus denotes a negated literal. The all-zero word satisfies the original formula. Each four-row packet always has exactly one monochromatic triple, since precisely one choice of signs on its tail entries agrees with its head on both entries. Its OR loss is exactly the unsigned head bit. These two identities hold for every value of the tail bits.

Write $H(x)$ for the signed NAE loss and $V(x)$ for original OR loss. The identity $`H(x)=V(x)+V(\bar x)`$ counts the all-false and all-true rows. The minimum $H$ is 3. Here is the entire tie census from the 512 words.

| Minimum NAE loss | OR losses $`V(x),V(\bar x)`$ | Number of oriented words |
|---|---|---:|
| 3 | 1, 2 | 108 |
| 3 | 2, 1 | 108 |

## All ties and the first passing relaxation

Take $k$ copies in a ring. In each row of the form $(2,-5,-8)$, use name 8 from the following copy, with indices modulo $k$. All names still occur five times and the resulting incidence graph is connected. The $3k$ appended triples are disjoint in their names and cover all $9k$ sites. The $3k$ packets contribute the same $3k$ monochromatic rows at every word. Thus $H=3k$ exactly when every appended triple is nonmonochromatic. Each appended head triple then has one or two set bits, and each set head pays one original packet row. Every appended triple passes OR at such a word.

Each of the $2k$ tail triples has six choices. A head triple has three choices with one set head and three with two. Consequently the exact number of optimizers with $V=k+j$ and $`V(\bar x)=2k-j`$ is $`108^k\binom{k}{j}`$, for $`0\le j\le k`$. In particular all $216^k$ optimizers miss the original threshold, even when the output procedure knows the original loss of every tie.

At an arbitrary word, each all-zero head triple pays one extra NAE failure. Every other head triple contains a set head and pays at least one OR failure in its packets. Therefore

```math
H(x)\ge3k,\qquad H(x)+V(x)\ge4k .
```

For every $`s=0,\ldots,k`$, set all three heads to zero in $s$ cells and just the first head to one in the rest. All tail bits can be zero. This gives $(H,V)=(3k+s,k-s)$, so the minimum NAE excess permitting $`V<15k/16`$ is exactly $`\lfloor k/16\rfloor+1`$. On the Pareto boundary it takes $k$ extra monochromatic rows to reach perfect OR. The signed-majority rule also reaches perfect OR from a shuffled, switched input. Each head occurs with only its preferred sign, and the two positive and two negative packet occurrences of each tail leave its sole appended occurrence decisive.

## Complete printed words and related results

The checker permutes the site labels, flips arbitrary site signs, reorders the clauses and reorders their literals. It counts every word at $k=1,2$, verifies every boundary point at $k=1,2,3,16,64$, and emits complete private assignments at both anchor values using the published bare and decorated printers. At $k=64$ the source has 960 clauses and strict cutoff 60. The best exact optimizer, its complement, the first strictly passing boundary word and the received majority word have absolute losses $64,128,59,0$, respectively, on both the 18,240-row bare print and the 24,000-row decorated print. The obstruction uses the **source** denominator $15k$. The private completions preserve the absolute loss, so normalizing anew by the larger printed row counts gives different fractions. [Private-completion score identity](sat-loss-at-five-row-private-junctions.md)

Brakensiek, Huang, Potechin and Zwick obtain an approximately 0.9089 approximation ratio for MAX NAE-3-SAT. The example here grants an exact maximizer of that objective and tests a second predicate on its word. A procedure allowed to return an inexact maximizer can pass on this family, with the exact minimum relaxation given above. [On the Mysteries of MAX NAE-SAT, v2](https://arxiv.org/abs/2009.10677v2)

The signed rainbow promise implies a simultaneously NAE-satisfying assignment, on which the existing Gram receiver yields a deterministic strict OR pass. The earlier linear NAE core concerns triangle choices made by a particular optimal Gram and admits a satisfying NAE assignment. The construction here treats actual Boolean optimizers on satisfiable OR inputs and uses repeated unsigned scopes. The case of distinct unsigned scopes, general SAT witness acquisition, and the project implications remain open under this argument. [Rainbow receiver](a-passing-sat-word-without-the-promised-literal-colors.md) · [Strict Gram control on a linear core](a-strict-gram-obstruction-on-a-linear-nae-core.md)
