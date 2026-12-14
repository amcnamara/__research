# The same state-optimized clause operator on opposite SAT promises

For the public four-dimensional guarded Pauli measurements, the complete three-device acceptance operator depends on the raw signed input only through the fraction $f$ of clauses false at the all-zero word. This holds for every repeat count $u$, before optimizing over states. Connected expanding prints with classical optima zero and $1/14400$ have identical named site matrices. Their exact optimal one-copy rejection is $`(25-\sqrt{66})/540`$. Even the leading advantage above accepting one of three possible device pairs at large $u$ has a simple expression. [Public two-device construction](one-entangled-row-pair-passes-the-folded-pivot-cutoff.md) · [Rational spectrum and named rows](../experiments/check_state_optimization_on_the_guarded_pauli_clauses.py)

## Which information survives the measurement

Use one guarded six-literal square per raw clause, split its 24 six-literal clauses by prefix bits into 96 proper triples, and split occurrences with the expanding filler schedule. This gives 960 final clauses and 576 sites per raw clause. Each final site occurs five times. Two devices given independently sampled incident clauses measure valid local singleton answers with the common real sign observable $`O_v`$ at shared site $v$. For one copy the full acceptance effect is
```math
 G=\mathbb E_v(I+O_v\otimes O_v)/2.
```
The hidden site is uniform. Summing the other local bits of each commuting clause measurement leaves precisely its named binary projectors. At $u$ independent shared sites the conditional measurements are tensor products. The entire tripartite acceptance operator is $`\frac13\sum_{i\lt j}G_{ij}^{\otimes u}`$ up to tensor permutation. Correlations of the state across all $3u$ registers are allowed.

In every raw clause the nine square Pauli matrices occur on eight clones apiece. All old sites and all filler sites carry scalar signs. The first two prefix bits are scalar. The third reads the first square variable in its context exactly when the raw clause is false at zero. Therefore each such clause adds eight copies, up to sign, of the first observable in each of the six square contexts. Signs cancel in $`O_v\otimes O_v`$. The total nonconstant weight is $t=1/8+f/12$. The nine real Pauli matrices, their order and their six context starts are fixed, proving the assertion about $f$ for the full operator.

Here is an entrywise control even when the hidden site tuple is specified. On variables $x,y,z,a,b,c,d,e,f'$ print the four clauses $`(p,\pm u,\pm v)`$ for each $(p,u,v)=(x,a,b),(y,c,d),(z,e,f')$. Add $(-x,-y,-z),(-a,-c,-e),(-b,-d,-f')$. These clauses force all three pivots to one in a perfect word and then forbid that choice, so the integer optimum is one. Exchanging just $x,a$ in the first two final clauses changes the optimum to zero. All three pivots one and all six helpers zero attain the respective optima. The five uses of each variable, all ordered signs, all scalar old-site matrices and all guarded square matrices coincide. Thus each numbered clone and filler has the same matrix in the two final prints, including those on which its guard successor changes. The conditional law of tested equality at every site tuple agrees for every state. Full raw clause answer records or access to the signed incidences can still distinguish the prints.

Take $k$ disjoint copies before the common expanding occurrence split. The shared-walk gap is at least $1/170000$ on both connected prints. Each negative cell must lose at least one of its own primary rows or cycle guards. Otherwise all its clone cycles are constant and its six-literal guarded clauses all pass. Any failed raw clause would then require satisfying all six parity contexts of a classical magic square. Their product is contradictory. Conversely an optimal raw word extends to square bits zero, exact prefix helpers, constant clone cycles and filler helpers zero. A violated raw clause then costs one. Thus the two printed optima are exactly zero and $k$ on $14400k$ rows. A single real Bell pair per copy passes either pair game perfectly. [Numbered expander construction](an-expanding-clause-walk-on-the-hard-gap-with-public-two-copy-answers.md)

## Arbitrary tripartite states across repetitions

In the vectorized two-qubit Pauli basis, $G$ is diagonal. Its Bell vector $`\Phi=\frac12\sum_{j=0}^3|jj\rangle`$ has eigenvalue one. A different Pauli vector loses all the mass of anticommuting matrices. Among the nine nonidentity symmetric Paulis it anticommutes with at least four. This can be counted directly in the 16 binary Pauli indices, or by pairing symplectic signs. Each has weight at least $1/72$. Thus the spectral gap $g$ is at least $1/18$. Every eigenvalue is at least $`1-t\ge19/24`$. Denote the normalized first and second traces by
```math
 a=\mathop{\mathrm{Tr}}\nolimits(G)/16=1-t/2=15/16-f/24,\qquad b=\mathop{\mathrm{Tr}}\nolimits(G^2)/16 .
```
They satisfy $`a-b\ge(15/16)(19/24)/18`$, uniformly in the input.

Let $`T_u`$ be the largest eigenvalue of the complete tripartite acceptance effect. For every $`u\ge1`$,
```math
 \frac{1+2a^u}{3}\le T_u\le\frac{1+2(47/48)^u}{3}.
```
The lower bound takes a Bell pair on one chosen pair of devices in every coordinate and a mixed spectator. For the upper bound denote two distinct one-coordinate pair effects by $A,B$, with top projections $P,Q$. The isometries placing $`\Phi`$ on either pair have cross product $I/4$ on their free spectator, so $`\|PQ\|=1/4`$. The sum of two projections has norm at most $`1+\|PQ\|`$, by the norm of their two-column Gram matrix. Hence $`A+B\le[2-3g/4]I`$. If $`A+B\le sI`$, then $`\sqrt B A\sqrt B\le sB-B^2\le s^2I/4`$. It follows that $`\|\sqrt A\sqrt B\|\le 1-3g/8\le47/48`$. For $u$ copies the overlap norms multiply. Taking the three-column Gram matrix of the square roots of the repeated pair effects gives the displayed upper bound. In particular even a single-coordinate rejection is bounded below by $1/72$ on every raw input.

In fact the leading correction to $1/3$ is sharp,
```math
 T_u=\frac{1+2a^u+O(b^u)}{3}\quad (u\longrightarrow\infty),
```
with an absolute implicit constant. Write $`A_i`$ for the three repeated pair effects, $`W_i`$ for the corresponding repeated Bell isometries and $`P_i=W_iW_i^*`$. With the same coordinate basis on all spectators,
```math
 W_i^*W_j=4^{-u}I,\quad W_i^*A_j W_i=a^u I,\quad
 W_i^*A_j^2W_i=b^u I \quad(i\ne j).
```
The last two identities follow by taking a normalized partial trace. $G$ and $G^2$ are diagonal in the maximally entangled Pauli basis, so their partial traces are scalar. For the third pair $k$ one also has $`W_i^*A_k W_j=4^{-u}I`$. In one coordinate, contracting the two Bell vectors around a term $`O\otimes O`$ gives $O^2/4=I/4$ in the identified spectator bases. All matrices here are real symmetric. Tensoring gives the claim.

On the span of the three images, the diagonal test matrix for $`S=\sum_i A_i`$ in these isometries equals $(1+2a^u)I$, and each off-diagonal equals $`3\cdot4^{-u}I`$. The input Gram has diagonal one and off-diagonal $`4^{-u}I`$. This bounds the compressed norm by $`1+2a^u+O(4^{-u})`$ for large $u$. Choosing the same nonzero vector on every spectator and coherently summing the three images already gives acceptance
```math
 (1+2a^u+6\cdot4^{-u})/[3(1+2\cdot4^{-u})].
```
This slightly improves choosing a particular pair.

On the orthogonal complement of those images the norm of the compression of $S$ is at most $1-g+2(47/48)^u$. To see this, subtract $`P_i`$ from each $`A_i`$. Each residue has norm at most $1-g$ and its square root equals the square root of $`A_i`$ followed by projection off $`P_i`$, in either order. The same three-column estimate applies. The coupling from the Bell span into its orthogonal complement has norm $`O(b^{u/2})`$, since $`\|A_jW_i\|=b^{u/2}`$ for $`j\ne i`$ and the three isometries' input Gram tends to identity. For large $u$ the lower block lies at least $g/2$ below one. Completing the square in the two-block Rayleigh form, or eliminating that block at the top eigenvalue, raises the upper block bound by at most $O(b^u/g)$. Since $`b>1/4`$ this proves the expansion, uniformly. This is an optimization over all states for the given measurements. The unrestricted choice of three response measurements is a different acquisition problem. [General reader](reading-a-reusable-sat-table-from-three-quantum-clause-responders.md)

The checker enumerated all 512 old words on both inputs, found 21 positive witnesses, and checked the forbidden projector at each printed row of both 14,400-row sources. All 8,640 named matrices matched. The one-pair spectrum had multiplicities $1,1,4,4,6$ at $1,17/18,169/180,14/15,163/180$, respectively. On the four equivalent 16-dimensional total-parity blocks of the three-device operator, the largest eigenvalue after scaling by 51,840 is $`49440+96\sqrt{66}`$. The two-copy coherent-state probability was also checked by directly applying the 4,096-dimensional operator. [Exact checker](../experiments/check_state_optimization_on_the_guarded_pauli_clauses.py)
