# A sharp dimension bound for erroneous torus products

Use the [tracial torus model](dimension-of-masked-loop-representations.md) with exact star equations, central wire shares and jointly commuting horizontal loop unitaries. In a classical seed and share sector $s$ of dimension $`d_s`$, let $`b_s`$ count boxes whose decoded product is wrong. Their two loop unitaries anticommute by the [torus identity](masked-torus-holonomies.md). Write $`b=\mathbb E_s b_s`$, $`Q=\mathbb E_s\log_2 d_s`$ and
```math
 E=\tfrac12\sum_{i\ne j}\left(\mathbb E_s\|[V_i,H_j]\|_{2,s}^2\right)^{1/2},
```
where each norm uses the normalized sector trace. Then
```math
              b^2\le Q(b+E).
```
This improves the independent-subset estimate $`b\le Q/t+tE`$. For example $Q=2,E=24$ permits at most eight expected errors, attained with actual product boxes. The bound applies to arbitrary vertical unitaries satisfying the same-box identity, regardless of how they commute with each other.

## Proof by revealing a random order

Fix a sector with $`k=b_s>0`$ and take a common eigenbasis of its bad horizontal loops. Independently choose a uniform diameter of the unit circle for each loop. The half-circle signs on a uniform basis index form a word $Y$ of entropy at most $`\log_2 d_s`$ for every fixed choice of diameters. Ties have probability zero.

For each bad $i$ separately, apply $`V_i`$ to the uniform basis index and measure in this basis. Squared unitary entries define a doubly stochastic transition. Its output word $Y'$ has the same law as $Y$ and the opposite sign at $i$, since $`V_i`$ sends each $`H_i`$ eigenspace to the antipodal one. Fix any set $A$ of earlier coordinates excluding $i$. The two words $`(Y_A,1-Y_i)`$ and $`(Y'_A,Y'_i)`$ disagree precisely when some earlier sign changes. Hence the total variation between the law of $`(Y_A,Y_i)`$ and its $i$-flip is at most that change probability. Conditional on $`Y_A=a`$ the bit entropy satisfies $`h_2(p_a)\ge1-|1-2p_a|`$ by concavity. Averaging over $a$ gives
```math
 H(Y_i\mid Y_A)\ge\Pr(Y'_A=Y_A).
```

Choose a uniform reveal order independent of the diameters and all transitions. For a fixed $i$-transition let $`D_i`$ count the **other bad** signs that change. The earlier coordinates all agree exactly when $i$ is first among itself and these $`D_i`$ signs, an event of probability $`1/(1+D_i)`$. Sum the preceding inequality by the entropy chain rule, then average over reveal orders, transitions and diameters. Convexity of $1/x$ gives
```math
 \log_2 d_s\ \ge\sum_i\mathbb E\frac1{1+D_i}
      \ \ge\ \frac{k^2}{k+\sum_i\mathbb E D_i}.
```

If two eigenvalues of $`H_j`$ are at angular distance $`a\le\pi`$, the chance that a random diameter separates them is $`a/\pi\le\sin(a/2)`$, half their chord length. The expected squared chord over the $i$-transition is $`\|[V_i,H_j]\|_{2,s}^2`$ by expansion in the eigenbasis. Thus $`\sum_i\mathbb E D_i\le E_s`$, where $`E_s=\tfrac12\sum_{i\ne j}\|[V_i,H_j]\|_{2,s}`$ includes all boxes. The resulting inequality $`b_s\le\sqrt{(\log_2 d_s)(b_s+E_s)}`$ also holds for $`b_s=0`$. Cauchy–Schwarz across sectors and $`\mathbb E_s E_s\le E`$ give the claim.

## Equality on routed torus boxes

Fix a raw word with $b=ru$ false clauses for integers $`r\ge2`$, $`u\ge1`$. Using its correct first products leaves one wrong product box per false clause. Allocate $r$ qubits total. Place $u$ bad boxes in each of $r$ groups. For group $j$, run the [routed two-qubit magic square](masked-torus-holonomies.md) on qubits $j$ and $j+1$ cyclically. Its two loop Paulis anticommute. After scalar phase removal they are Hermitian involutions. Choose a basis of the first one's positive eigenspace and use the second one to pair it with a basis of the negative eigenspace. Conjugating all edge observables in this basis makes the loops phase multiples of $`Z_j`$ and $`X_j`$, acting trivially on the auxiliary qubit. Scalar edge gauges realize each requested odd charge pattern. Use scalar edges on the even boxes.

The auxiliary qubit can be another group's main qubit. Star equations and agreement on a common edge are internal to a box. Independent classical circulation masks in each box average every fixed star projector to a scalar conditional on shares. This gives the prescribed cross-box pair traces even when two boxes' edge operators share qubits. Within a box, normalized pair traces agree with the original four-dimensional realization. These are precisely the pair-moment tests of the tracial model.

All horizontal loops commute. The ordered cross commutator costs one unit in $E$ exactly for different boxes of the same group. Thus $Q=r$, $E=ru(u-1)$ and $Q(b+E)=b^2$. In particular the theorem is sharp on infinitely many integer parameter pairs. The construction takes a prescribed raw word and works for false words too.

## Consequence for search

If an image has a NO gap of $`\gamma m`$ failed clauses and $`L=(\gamma-\delta)m`$ for $`0<\delta<\gamma`$, then $`0\lt Q\le L`$ and $`E\le L^2/Q-L`$ imply $`b\le L`$ by the positive quadratic root. With $Q=0$ the theorem already forces $b=0$. Each failed old clause costs a bad box. Under the prior [uniform preparation and measurement assumptions](dimension-of-masked-loop-representations.md), an efficient YES constructor obeying this bound would allow direct share decoding below the NO threshold with probability at least $`\delta/\gamma`$. Inverse-polynomial slack would suffice for SAT in BQP, hence for P = NP under the external premise P = BQP. Producing such a model from the source instance remains open. The equality examples put a limit on further improvement from the two aggregate parameters alone.

The [independent calculation](../experiments/random_order_loop_entropy.py) checks the prefix-entropy inequality and exact survival probability on 81 non-permutation rotation ensembles and 1,944 reveal orders. It embeds actual side-four torus edge Paulis into overlapping pairs of qubits, verifies each star charge and loop, and attains equality on 84 allocations with two to eight qubits.
