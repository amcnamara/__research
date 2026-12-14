# The optimal measurement when only clause scopes are used

On $r$ disjoint triples, choose a target $w$ and print the seven proper clauses per triple forbidding all other local patterns. This gives $8^r$ formulas with the same scopes, each with its own unique satisfying word. Use the same ordering of scopes, variables and gate occurrences on every formula, with the seven forbidden patterns in each block listed in any order. Prepare the [coherent seed purification](steering-flat-clause-states.md) for the actual formula. Its amplitudes at the shared origin and the raw variable names are independent of the forbidden patterns.

For every joint POVM on the seed and column qubit chosen using only these scopes, some formula has probability at most **$`8^{-r}`$** of a heralded exactly flat pure physical state. This remains true when the rule for declaring outcomes successful uses the whole formula. The bound is sharp. The witness-independent Fourier measurement attains $`8^{-r}`$ on every example by returning a uniformly distributed word and heralding its state on a successful classical check. A POVM that reads the forbidden patterns instead achieves the [optimal known-word probability](steering-flat-clause-states.md) $1/(1+7r)$ on every example.

## A common marginal on the raw coordinates

For a POVM effect $`E_o`$, let $`R_{w,o}`$ be the subnormalized physical state conditioned on outcome $o$, and let $`p_{w,o}=\mathop{\mathrm{Tr}}\nolimits R_{w,o}`$. The compression of $`R_{w,o}`$ to one origin coordinate $O$ and one representative per raw variable is the same on every formula. Indeed its entries are determined by $`E_o`$ and the initial ancillary amplitudes at those selected coordinates, namely a constant at $O$ and the seed's raw signs elsewhere, all in the second column qubit. Put $`\alpha_o=\langle O|R_{w,o}|O\rangle`$, so $`\sum_o\alpha_o=1/N`$. The proof also applies to continuous outcomes by taking matrix densities relative to the trace measure of the finite-dimensional POVM and integrating.

If an outcome gives an exactly flat pure state on $w$, its raw phases relative to the origin are the signs of $w$. Almost every common test diameter satisfies every gate, giving the unique raw assignment. The common raw-origin matrix elements therefore determine this one word. The same positive-probability outcome cannot also succeed on any other target. Flatness gives $`p_{w,o}=N\alpha_o`$. Sum over all successful pairs $(w,o)$ to obtain $`\sum_w p_w\le1`$, where $`p_w`$ is the total success probability on formula $w$. The minimax upper bound follows.

## A constant allowance for diagonal error still requires reading the clauses

Fix $`0\le\delta\le1/134400`$ and call a pure outcome successful if its measurement distribution has total variation distance at most $`\delta`$ from uniform. There are $N/4$ dedicated origin occurrences of identical amplitude, one in each printed gate. Applying the definition of total variation to this set gives $`N\alpha_o/p_{w,o}\ge1-4\delta`$ at success. In particular its origin is nonzero.

For each outcome that can succeed, use its common raw-origin block to recover the raw phases relative to the origin, choosing a fixed phase at a zero. Draw one [anchor-weighted rounding direction](anchor-weighted-clause-rounding.md) to obtain a raw word $s$. Its distribution depends only on $o$. On each source where $o$ succeeds, the full state is pure and lies in the clause subspace, so this same rounding has expected number of wrong triples at most $`4800m\delta\le r/4`$: a wrong triple violates exactly one raw clause. Markov's inequality gives $`\Pr[d(s,w)\le r/2]\ge1/2`$, where $d$ counts differing triples. Every word is in at most $`V_r=\sum_{k\le r/2}\binom rk7^k`$ such balls centered at possible targets. Summing over targets therefore gives at most $`2V_r`$ successful targets for each outcome. Hence

```math
\min_w p_w\le\frac{2V_r}{8^r(1-4\delta)}\le\frac{2}{1-4\delta}\left(\frac{\sqrt7}{4}\right)^r.
```

Distinct outcomes can yield different pure states. The bound applies to each individually even when the herald rule depends on the input. It concerns ancillary measurements leaving the physical register untouched; a mixed state of exactly uniform diagonal is available on every input.

## Reading the forbidden patterns selects the direction

Index real moment coordinates $`y_T`$ by the empty mask and the seven nonempty masks per scope, for $D=1+7r$ coordinates. A clause forbidding local pattern $p$ supplies the homogeneous row $`\sum_{T\subseteq C}\chi_T(p)y_T=0`$. The eight local Walsh rows are orthogonal. Imposing the seven forbidden rows leaves the one local direction $`y_T=\chi_T(w_C)y_\varnothing`$. Since all triples share the same empty coordinate and have disjoint nonempty masks, the full row matrix has rank $7r=D-1$. Solving the given equations recovers the normalized moment direction of the target directly. Reading its singleton signs gives the word, and the same direction specifies its optimal ancillary projector. This family separates scope-only measurements from a measurement allowed to use the clause contents. On general overlap patterns multiple moment directions may survive, including directions with no common Boolean word.
