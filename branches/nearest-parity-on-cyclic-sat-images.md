# Exact cyclic SAT with a supplied optimal parity factorization

Exact SAT on full prime-order cyclic clause tables remains NP-complete when the unique nearest preferred-parity **table**, its spin factorization and all its error locations are supplied. Every satisfying word can simultaneously be required to have vanishing preferred-parity error fraction. A fixed extra source gadget ensures that none of the nearest table's four factorizations satisfies the clauses on any YES. The reduction still preserves the minimum *number* of source violations over extensions of each original word. The guaranteed relative NO gap can vanish.

## Fixing the nearest parity table

Use the [thirteen-cell compiler](compiling-sat-to-cyclic-clause-tables.md), with $m$ clauses, $n$ used raw sites, $a=n+12m$ active sites and an odd prime $`p>26m+1`$ satisfying its placement bounds. Use bits. The parity preferred by a clause is opposite to its forbidden corner. At every non-gadget cell print an odd forbidden corner taking value one at an inactive site. This lets all source words keep their attaining extensions with zero inactive bits. On the whole table the all-zero parity word disagrees with the preferences at $`K\le 13m`$ explicitly visible gadget cells.

Every nonzero table $`P(i,j)=A_i+B_j+C_{i+j}\pmod 2`$ has weight at least $p-1$. Otherwise at least two different rows $i,i+h$ would vanish. Comparing them forces $`C_{u+h}+C_u`$ constant. Summing around the odd cycle shows that constant is zero, and $`h\ne0`$ generates the group, so $C$ is constant. Then a nonconstant $B$ produces at least one error per row; a constant $B$ makes every nonzero row have $p$ errors. Thus any different parity table lies at distance at least $`p-1-K>K`$ from the preferences. The four factorizations of the zero table are precisely the constant arrays of even total parity, by the same row comparison.

If desired, introduce two fresh raw bits $u,v$ and require $u=0,v=1$. Implement each pin by four proper ternary clauses on that bit and two fresh sites, forbidding all four patterns with the wrong bit. These pins preserve the projected minimum loss of every original word and increase $m$ by eight before compilation. No globally constant first array meets both pins. Thus even listing **all** optimal parity factorizations never produces a satisfying word on these YES instances.

## A filler forcing every witness close to the known parity

For $`p>3`$, partition the residues $`0,\ldots,p-1`$ into four consecutive intervals of sizes differing by at most one, and label them with the four odd corners. At every all-inactive cell take the corner indicated by the interval containing $`(i+2j)^3\bmod p`$. At a mixed non-gadget cell take a singleton one at an inactive site. This is a deterministic polynomial-time filler formula. Let $`\tau(x)`$ be the full clause loss fraction and $e(x)$ the fraction of actual preferred-parity errors. Uniformly for all three-array words $x$,
```math
\left|\tau(x)-e(x)/4\right|
\le 4(1+\log p)(2/p-1/p^2)^{1/8}+1/p+a/p+13m/(4p^2).
```

To prove the estimate, write $`\mathbb E`$ for the uniform average and $`e_p(t)=\exp(2\pi\mathrm i t/p)`$. For $`|A|,|B|,|C|\le1`$ and $`k\ne0`$,
```math
\big|\mathbb E_{i,j} A(i)B(j)C(i+j)e_p(k(i+2j)^3)\big|^8\le 2/p-1/p^2.
```
Apply Cauchy–Schwarz successively on cosets of the directions $(0,1),(1,0),(1,-1)$. At each step square the magnitude and introduce an independent uniform shift along the direction. Every factor that depends only on the corresponding invariant coordinate has modulus at most one and drops out. More explicitly, for a product $F G$ with $F$ fixed on these cosets, $`|\mathbb E FG|^2\le\mathbb E_{z,h}G(z)\overline{G(z+hv)}`$. The shifted copies of the next invariant factor are still constant along its direction for fixed earlier shifts. Apply Jensen over the earlier shifts before each squaring. After the three steps the phase has been differenced three times, and $i+2j$ is shifted by independent uniform increments $r,s,t$ (the multipliers are $2,1,-1$). The resulting phase is $`e_p(\pm6krst)`$. Averaging over $t$ leaves exactly $`\Pr[rs=0]=2/p-1/p^2`$.

For any one interval its normalized Fourier coefficient at frequency $`k\ne0`$ has magnitude at most $`1/(2\min(k,p-k))`$, by the geometric series and the sine chord bound. Summing gives at most $`1+\log p`$. Hence the indicator of the chosen interval on $(i+2j)^3$ has discrepancy at most $`(1+\log p)(2/p-1/p^2)^{1/8}`$ from its constant mean $`|I|/p`$ against any $A(i)B(j)C(i+j)$ test. Here discrepancy compares to the interval length under a uniform *residue*, even if cubing does not permute the field.

First apply the cubic filler everywhere. For each odd triple $f$, the event $x(i,j)=f$ is one of these product tests. The four events are disjoint and cover exactly the cells of odd parity. Summing the four interval estimates puts the resulting loss within $`4(1+\log p)(2/p-1/p^2)^{1/8}+1/p`$ of one quarter of the odd-parity fraction. Restoring the actual compiler affects at most $ap$ cells, and the preferred parity differs from zero on at most $13m$ cells. This proves the bound.

Choose $p$ polynomially large with $`p\ge a^2`$ in addition to the placement requirements. Every satisfying word then has $e(x)=o(1)$ as $m$ grows. For a fixed desired margin one can also increase the fixed minimum prime to cover all small sizes. In contrast, the [periodic shell filler](forbidden-corners-outside-cyclic-sat-gadgets.md) forces every word to have more than $p^2/8$ parity errors on the same active gadget construction. The original SAT difficulty resides in identifying which departures from the supplied parity optimum repair the *actual* forbidden corners. The raw NO gap on this cyclic image can be as small as $1/p^2$, so this is a stopping example for exact search. It leaves the separate constant-gap near-parity promise open.

The [finite control](../experiments/cyclic_nearest_parity_fillers.py) verifies the code distance on small primes, the cubic phase differentiation, and both exact compiled optima with the new completion.
