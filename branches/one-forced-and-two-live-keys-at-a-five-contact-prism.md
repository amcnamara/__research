# One forced and two live keys at a five-contact prism

This checks the denominator in [the five-contact estimate](one-inactive-distribution-at-five-closed-prism-contacts.md). It grants the ordered vacancy intervals and calibrated heat. The independent tests use signed marker positions in the indexed triple program.

## Why forced keys retain their weight

Let $v$ be the marked closed orbit in the surviving graph $G$. For an inactive marked path position, group suffix keys by the deleted set $D$ after also pinning $v$ vacant. Let $`n_D`$ be their count and $`l_D`$ the number that allow $v$ to turn on. Write $Z$ for the number of independent sets and $N(v)$ for the neighbors of $v$. The contributions to the vacant and occupied bins are exactly
```math
 B_D=n_D Z(G-D),\qquad
 C_D=l_D Z(G-D-N(v)).
```
Every key gives the same choices after pinning $v$ vacant. For a live key, adjoining $v$ to an independent set avoiding its neighbors gives each occupied choice once. A forced key has no such choices. Thus the odds multiplying the common vacant weight are scaled by $`l_D/n_D`$, even when $`l_D=0`$.

Let $A$ count choices with the path position active, which force $v$ off. Set $M=A$ if positive and otherwise take the all-off key's vacant count. With $m=A/M$, $`w_D=B_D/M`$ and $`q_D=C_D/B_D`$, the joint absence probability is
```math
 \frac{\sum_D w_D}{m+\sum_D w_D(1+q_D)}.
```
The all-off key keeps the denominator positive even at $m=0$. Holding every other coordinate fixed makes this expression a ratio of affine functions with positive denominator. Its derivative has constant sign or vanishes, so some corner attains each extreme on the independent interval box. This gives a small exhaustive check of the implemented optimizer.

## A repeated orbit and a blocked path

Use the wheel with hub zero and rim $1,2,3,4$ in cyclic order. The path lists are $(0,1,2,3,4)$, $(1)$ and $(3,0,1)$, with returns $(1,0,2)$. Mark the first position of the first path against the hub. Enumerate the empty or singleton exceptional choice and all three suffix lengths. Selecting a start requires the entire corresponding path. A nonempty suffix requires a selected start other than its return slot. Test each of the 32 closed subsets against the rim, spokes and contacts.

Nine keys survive. Four active keys each have one completion. The inactive contributions are as follows.

| Deleted orbits | Keys | Live | Vacant per key | Occupied total |
| --- | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 7 | 1 |
| 0, 1 | 3 | 2 | 5 | 2 |
| 0, 1, 3 | 1 | 0 | 4 | 0 |

This gives $(A,B,C)=(4,26,3)$ and joint absence $26/33$. Removing the forced key from the middle row gives $21/28=3/4$. Keeping its vacant choices but letting it turn on gives $26/34=13/17$. Both erroneous probabilities fall below the valid lower endpoint $185/241$.

Next use returns $(0,2,1)$ and insert a pair of positions from one extra fixed triangle immediately after the first and second positions of the first path. They cannot both turn on. The full first path is now forbidden. Thirteen keys give $(0,31,7)$ and joint absence $31/38$. The full deletion occurs six times with three live keys. Deleting $0,1,3,4$ occurs three times with one live key.

## Independent replay

[The checker](../experiments/check_shared_inactive_weights_by_signed_prism_selections.py) also solves the three families of indexed exact-cover constraints directly, blocking each returned selection. It verifies every reported set against all three original name columns. The two opposite slots give counts $(26,7)$ on 972 triples and $(31,7)$ on 1,026 triples, including the all-off choice. No extra multiplicity appeared.

Using only the earlier single-vertex vacancy oracle, the replay builds the normalized weight intervals by separate ordered deletion products and sums over the ungrouped active keys. The 64 and 4,096 corner choices respectively give
```math
 \left[\frac{185}{241},\frac{50204684}{58506131}\right],
 \qquad
 \left[\frac{551282038263}{763648989427},\frac{659963984425}{754395248374}\right].
```
The receiver returns these intervals and their exact reflections at the opposite slots. This verifies the mixed denominator before the prior width lemma. The calculation concerns five contacts at a single marker and uses no new microscopic print.
