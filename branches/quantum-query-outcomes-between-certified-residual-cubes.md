# Quantum query outcomes between certified residual cubes

On the connected ordinary high-girth gap-NO and either native print, a shared refutation needs exponentially many distinct retained cubes even if an edge may coherently query several named bits and infer **fresh pins** on entry to its successor. The condition on an inference is local: a degree-bounded relaxation with any one successor pin reversed must assign that edge zero probability. The predecessor may have arbitrarily many outgoing outcomes and the successor may discard or add arbitrarily many pins.

Write $2k$ for the feasible degree of the hard input, $q$ for its raw site count, $2d$ for the leaf degree, and $2a$ for the degree allowed to justify an edge. If the local amplitude degree is at most $`g\le a`$, put $`r=k-\max(a,d-1)`$. For $`r\ge2`$ the number of distinct projected residual cubes is at least

```math
       \exp\!\left[(1-2^{-7/15})\,\lfloor r^2/4\rfloor/q\right].
```

This gives the previous exponent in full when $`a\le d-1`$. For $`\max(a,d)\le(1-\delta)k`$ it is exponential in the ordinary source size. The particular representation is part of the statement. Only the classical proof node survives a transition. Its declared literal pins are the assumptions available to subsequent local certificates. [Base model, hard-source restriction and tree bound](distinct-residual-cubes-in-named-bit-sos-refutations.md)

## An exact local inference rule

At state $J$, fix outcome weights $`w_e=\sum_i p_{ei}^2`$ on the printed spin cube. The $`p_{ei}`$ are real multilinear polynomials of degree at most $g$, and $`\sum_e w_e=1`$ identically on that cube. Real and imaginary amplitude parts may be listed as separate squares. For every edge $e$ with successor $K$, and each named literal $`\ell`$ in $K$, require

```math
   N(w_e)=0 \quad\text{for every normalized degree-}2a\text{ feasible }N
   \text{ on the input with }J\text{ and the opposite of }\ell\text{ pinned}.
```

The condition also holds if the indicated relaxation is infeasible. A leaf under $J$ must refute the input with that cube at degree $2d$. The rule allows ordinary bit tests, data-dependent local choices and any valid derivation of fresh pins at the stated degree. Its cost measure grants these local justifications without charging for finding them.

A fresh quantum circuit making at most $g$ ordinary bit-oracle queries to the named word has outcome weights of the required form. Each final computational-basis amplitude has multilinear degree at most $g$. An oracle query increases the degree by at most one, and an input-independent unitary linearly combines amplitudes. Grouping measurement outcomes and taking real and imaginary parts gives the displayed squares. This is the polynomial method of Beals, Buhrman, Cleve, Mosca and de Wolf, Lemma 4.1, preprint 1998, published in *JACM* 48 (2001). The local circuit may depend on the entire **formula** and node. The query bound concerns access to the putative satisfying **word**. Coherent memory carried from different incoming paths would require a different state description. [Authors' published paper](https://homepages.cwi.nl/~rdewolf/publ/qc/polynomials.pdf)

## How a positive outcome reaches its successor

Take $`t=\lfloor r/2\rfloor`$, $h=r-t$. Use the same random restriction on $t$ raw sites as in the literal-bit proof. If all projected cubes of width at least $h$ are incompatible with it, we derive a contradiction. Condition the genuine degree-$`2k`$ source functional on this positive restriction and call the resulting raw functional $M$, feasible through degree $2R$ with $R=k-t$. Substituting a signed raw bit or constant for each printed name preserves the degree of each amplitude. For a narrow current raw cube $J$, write $`I_J`$ for its Boolean indicator and assume $`M(I_J)>0`$.

The identity $`\sum_e w_e=1`$ gives a summand $`p=p_{ei}`$ with $`M(I_J p^2)>0`$. Each summand is nonnegative by positivity on the square of $`I_Jp`$, since $`|J|+g\le R`$. For any wrong successor literal with indicator $B$, we claim

```math
                        M(I_J B p^2)=0 .
```

If the raw cube $J$ with that wrong bit has positive mass, condition on it. Its size is at most $h$ and $`R-h\ge a`$, so this gives a feasible degree-$`2a`$ functional on the named input with the required pins. The rule gives zero expectation to the sum of squares on this edge, hence to this summand. Multiplying back proves the claim. If instead $`M(I_J B)=0`$, then $`I_J B`$ is a zero-norm Gram vector. For each spin monomial $A$ of $p$, the vector of $`I_JBA`$ also has zero norm because $A^2=1$ and $`|J|+1+g\le R`$. Summing gives the claim. Constant and conflicting pin indicators satisfy the same identities.

A successor contradictory on the raw section cannot receive this positive summand. A false constant would make $B=1$, and two opposite requirements for the same bit would make their wrong indicators sum to one. Likewise no successor pin can contradict the sampled restriction. Thus the assumption killing all wide cubes makes $K$ narrow and internally consistent.

Order the distinct raw literals of $K$. Write $`I_{\lt j}`$ for the indicator of those preceding literal $j$, and $`B_j`$ for its wrong indicator. The vector of $`I_J B_j p`$ has squared norm $`M(I_J B_jp^2)=0`$. Pairing it with $`I_{\lt j}p`$ gives zero. Both have degree at most $R$. Telescoping $`1-I_K=\sum_j I_{\lt j}B_j`$ yields

```math
                M(I_J I_K p^2)=M(I_Jp^2)>0 .
```

If $`M(I_K)=0`$, all vectors of $`I_K A`$ for monomials $A$ of $p$ have zero norm by the same square identity, since $`|K|+g\le R`$. The left side, the inner product of $`I_Jp`$ and $`I_Kp`$, would vanish. Thus $`M(I_K)>0`$. This proves the transition even if the two cubes together with the query support are too large for a single local probability table. Different histories need no common posterior.

At a positive narrow leaf, $`t+h-1+d\le k`$ still supplies a degree-$`2d`$ feasible model. The contradiction along the finite acyclic proof shows that every restriction is compatible with some wide state. Applying the fixed-cube survival estimate gives the bound stated above. This proof uses exact local edge validity. A positive probability of taking an invalid edge requires accounting for the accumulated error and the number of outcomes.

## Finite one-query proof with new raw pins

For length $m$, make ordinary parity rows $`s_i=a_i\mathbin{\mathrm{xor}}b_i`$, $`u_{i+1}=u_i\mathbin{\mathrm{xor}}s_i`$ and $`v_{i+1}=v_i\mathbin{\mathrm{xor}}s_i`$ with four proper ternary clauses per gate. Use padded endpoint comparisons requiring $`u_0=v_0`$ and $`u_m\ne v_m`$. This negative has $12m+8$ clauses, and changing the last test to equality gives $`2^{2m+3}`$ satisfying raw words.

The root queries $`u_0`$ and infers the matching initial pair. At state $`u_i=v_i=c`$ a phase query on an equal superposition of the two names $`a_i,b_i`$ followed by a Hadamard gives amplitudes $`(X_{a_i}+X_{b_i})/2`$ and $`(X_{a_i}-X_{b_i})/2`$. The measured parity $e$ points directly to the two new pins $`u_{i+1}=v_{i+1}=c\mathbin{\mathrm{xor}}e`$. Neither new accumulator was queried. For each wrong pin the corresponding five raw bits have an actual local law at level five; zero source loss in the two XOR gates forces $`a_i\mathbin{\mathrm{xor}}b_i\ne e`$, where the amplitude vanishes. The root and final comparisons follow from their opposite padding clauses. On the native formula $a=d=20$ suffices. Each actual clause block then has a genuine local law and passes its ordinary row almost surely by the pointwise minimum identity. The common raw marginals give the same five-bit test. This is an explicit $2m+3$-state proof at retained width two on this separate control family. [Native loss theorem](../lean/FiveRowLoss.lean)

Unequal rotations supply a genuinely probabilistic test. Preparing amplitudes $(3/5,4/5)$, applying the same single phase query and rotating back produces $(9X+16Y)/25$ and $12(Y-X)/25$ up to outcome signs. The second outcome, when observed, certifies mismatch; on a mismatched pair the first outcome still has probability $49/625$. Treating the first outcome as an equality certificate fails on that actual word. The finite tests also use an inconsistent Petersen source with a feasible non-global quartic table: conditioning an amplitude on the opposite fresh row pin gives exactly zero in all tested cases.

## What an unchecked union of cubes would grant

There is a two-state counterexample on **every** ordinary or native NO to allowing a successor union of cubes by semantic implication alone. Take the root and one leaf whose state is the union of the failed-row cubes of the *entire input*. Both answers of any root query lead there. Each component of the leaf is locally refuted by its own original clause at constant degree. Validity of the two incoming covers on all full words together is exactly unsatisfiability of the input. Verifying such unrestricted polynomial lists as a tautological cover is coNP-complete, even for width-three components, by complementing an arbitrary proper 3-CNF. The procedure supplies no efficient certificate of the two incoming implications. Under the base theorem's componentwise rule, one must specify a valid target cube for the current component and answer.

Similarly, a bound on error **per outgoing edge** without accounting for its number does not give a sound approximate proof. From the root of a satisfiable formula with a clause, split uniform probability among $B$ parallel outcomes, all targeting the failed cube of that clause. Each edge has weight $1/B$ in every model, hence also in every wrong-pin model. The leaf is locally contradictory while the entire probability goes to a wrong cube on a satisfying word. Counting outcomes, controlling total erroneous mass, or supplying a stronger conditional error statement is necessary before making an approximate-model inference.

The checker compared 3,968 literal five-bit inference cases, 33,792 complete ordinary words and 2,390,784 native row evaluations. It checked 240 non-global quartic weighted pin entries, 600 Gram telescoping steps, 2,278 feasible degree budgets and every one of the 256 subfamilies on a single signed triple for the semantic cover. The input-only SAT decider and any transfer from these certified proof states to arbitrary classical or quantum algorithms remain open. [Exact reproducer](../experiments/check_quantum_outcomes_between_certified_residual_cubes.py)
