# Ancilla measurements for flat clause states

For the [clause subspace](pure-states-in-clause-subspaces.md), fix the compiler's axis $e=(0,0,1)$ and let $`A_b=[x_b+i y_b,z_b]/\sqrt N`$ be its physical-by-qubit amplitude matrix at a raw assignment $b$. Each row of both columns depends on at most the three raw bits in one source clause. The physical register has $N=480m$ coordinates. A satisfying $w$ has $`x_w=y_w=0`$ and a canonical flat sign state $`\psi_w=z_w/\sqrt N`$.

## One seed preserves its raw assignment

A pure physical vector obtained by a measurement on the purifying qubit lies in the column space of $`A_b`$. Its origin amplitude is some complex $c$, and every occurrence of raw variable $i$ has amplitude $`(1-2b_i)c`$. If $`c\ne0`$, rounding on almost every test diameter and orienting at the origin gives $b$ exactly. If $h(b)$ is the number of clauses violated by $b$, the [anchor-weighted rounding theorem](anchor-weighted-clause-rounding.md) gives diagonal total variation from uniform at least $h(b)/(4800m)$. This lower bound holds also for a normalized support vector with $c=0$. Add $`\epsilon z_b`$ and renormalize, then pass to the limit by continuity of total variation. Thus whenever $`h(b)>0`$, no measurement on this qubit can herald a pure state with diagonal error below $h(b)/(4800m)$, regardless of its acceptance probability or the satisfiability of the formula. For example, on each of $r$ disjoint triples forbid seven of the eight patterns using seven clauses. Choosing a wrong pattern on every triple violates $r$ out of $7r$ clauses on a uniquely satisfiable input.

## Polynomially many seeds give an exact steering probability

Let $`\mathcal T`$ be the union of the power sets of the clause scopes (the sets of three variable indices). Write $`D=|\mathcal T|\le1+7m`$. There is a deterministic polynomial-size seed family on which the characters $`\chi_T(b)=(-1)^{\sum_{i\in T} b_i}`$, $`T\in\mathcal T`$, are orthonormal. For a direct construction, take $d$ minimal with $`L=2^d>\binom D2`$. In order of increasing variable index $i$, choose $`l_i\in\mathbb F_2^d`$. For each nonempty symmetric difference $`U=T\mathbin\triangle T'`$ whose largest element is $i$, exclude $`\bigoplus_{j\in U\setminus\{i\}}l_j`$. There are fewer than $L$ exclusions. All labels $`h(T)=\bigoplus_{i\in T}l_i`$ are then distinct. Set $`b_i(\sigma)=l_i\cdot\sigma\bmod 2`$ for $`\sigma\in\mathbb F_2^d`$. The seed characters are distinct Walsh characters of $`\sigma`$.

Prepare the known state $`|\Phi\rangle=L^{-1/2}\sum_\sigma |\sigma\rangle\,\mathrm{vec}(A_{b(\sigma)})`$, keeping the seed and column qubit as ancillas. For target $w$ write $`K_w(b)=\sum_{T\in\mathcal T}\chi_T(w)\chi_T(b)`$. Then $`\mathbb E_\sigma K_w^2=D`$ and $`\mathbb E_\sigma K_w f(b)=f(w)`$ for both columns' row functions $f$, by their local Boolean Fourier expansions. Project the seed onto $`\sum_\sigma K_w(b(\sigma))|\sigma\rangle/\sqrt{LD}`$ and the qubit onto its second basis vector. This leaves physical amplitude $`z_w/\sqrt{ND}`$. It prepares $`\psi_w`$ with probability **exactly $`1/D`$** for each satisfying target $w$. All array dimensions are polynomial and all entries explicitly computable to inverse-polynomial precision. Exact probabilities refer to the ideal states and measurements.

This probability is optimal among measurements on the two ancillas that leave the physical register untouched. Use a real test vector $`\ell_w`$ with coefficient one at a single origin occurrence. Assign each nonempty mask $T$ to one clause $C$ containing it. For local pattern $p$, give one occurrence of that clause's pattern flag coefficient $`-\tfrac12\sum_{T\text{ assigned to }C}\chi_T(w)\chi_T(p)`$, interpreting $p$ on its scope. All other coefficients vanish. Scalar flag coordinates have zero first-column amplitude and second-column sign $`s_{C,p}(b)=1-2[b_C=p]`$ before normalization. For nonempty $`T\subseteq C`$,

```math
-\tfrac12\sum_p\chi_T(p)s_{C,p}(b)=\chi_T(b).
```

It follows that $`\ell_w^*z_b=K_w(b)`$ and $`\ell_w^*(x_b+i y_b)=0`$. The expectation of $`|\ell_w\rangle\langle\ell_w|`$ is $D/N$ in the physical marginal and $D^2/N$ in $`\psi_w`$. Positivity and the preservation of the unconditional physical marginal bound the total probability of outcomes producing $`\psi_w`$ by $1/D$.

On a uniquely satisfiable formula every exactly flat pure state in the subspace has the same relative signs on these flag and origin coordinates as $`\psi_w`$. Indeed, almost every diameter rounds all gates correctly, hence gives the unique raw word; its flag on each triple is fixed by the marginals and the one-hot sum. Two phases with agreeing diameter signs almost everywhere coincide, and opposite signs almost everywhere force antipodal phases. Thus the same upper bound holds for all heralded exact flat pure outcomes combined. For an approximate canonical target, Walsh orthogonality on each triple gives $`\|\ell_w\|^2=1+2(D-1)`$. If a successful output has trace distance at most $`\eta`$ from $`\psi_w`$, positivity bounds its probability by $`(D/N)/(D^2/N-(2D-1)\eta)`$ when the denominator is positive. This estimate uses distance to a specified state. The criterion of approximately uniform diagonal alone also accepts mixed states on every input.

For the disjoint uniquely satisfiable triples the same test bounds steering to *any* approximately flat pure state at a fixed diagonal accuracy. Assign the seven nonempty masks of each triple to one of its clauses. At its correct pattern the dual coefficient is $-7/2$ and its correct flag sign is $-1$; at the other seven patterns the coefficients are $1/2$ and their signs $+1$. The sum of the absolute coefficients per block is seven. Normalize the candidate pure vector to $`v=\sqrt N\,\psi`$, rotate its chosen origin phase to one, and apply anchor-weighted rounding to its coordinate phases. If every gate of a block passes, its unique word and all its flags round correctly. Thus each chosen flag's sign error probability is at most that block's probability of any failed gate. The sum of these block probabilities is at most $`10N\delta`$. For each phase the real-part loss relative to the correct sign equals twice its weighted sign error probability. Weighting these losses by the dual coefficients costs at most $`140N\delta`$ in total. Restoring the radii costs at most $`(7/2)\sum_i||v_i|-1|\le7N\delta`$, including the origin. Consequently

```math
|\ell_w^*v|\ge D-147N\delta.
```

For $`\delta\le D/(294N)`$, the test expectation per successful pure output is at least $D^2/(4N)$, so its total heralding probability is at most **$`4/D`$**. Here $D=7r+1$ and $N=3360r$, so $`\delta\le1/141120`$ suffices at every size. This excludes constant success from ancillary measurements of this particular coherent seed resource even when approximation is permitted. Finding a good direction with inverse-polynomial probability remains consequential.

## Which measurement finds a witness?

A witness-independent Fourier measurement recovers the cost of guessing the raw word. Apply the Walsh–Hadamard transform to the seed. Every row function has support inside the $D$ labels $h(T)$. Isometrically relabel each such basis vector by the $n$-bit mask $T$ (a polynomial table, with unused workspace cleared on this support), then apply the $n$-qubit Walsh–Hadamard transform. Fourier inversion on each row gives exactly

```math
2^{-n/2}\sum_{w\in\{0,1\}^n}|w\rangle\,\mathrm{vec}(A_w).
```

Every labeled word has probability $`2^{-n}`$ because $`\|A_w\|_F=1`$. The verified satisfying-label probability is $`\#\mathrm{SAT}/2^n`$. For the disjoint uniquely satisfiable triples this is $`2^{-3r}`$, whereas the optimal specified-witness measurement succeeds with probability $1/(1+7r)$. This example tests a particular measurement; its satisfying word is easy to find classically. The missing operation on general inputs is to select a useful direction without knowing a witness. An efficient rule producing an identifiable, reproducible sufficiently flat pure state on every YES instance would give the [conditional SAT algorithm](pure-states-in-clause-subspaces.md) under the external premise P = BQP. The interpolation and optimal-probability results themselves give no such uniform rule.

The [finite checker](../experiments/steering_flat_clause_states.py) verifies exact local interpolation and dual expectation values and compares the two steering probabilities.
