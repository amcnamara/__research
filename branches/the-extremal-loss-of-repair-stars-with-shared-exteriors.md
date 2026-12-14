# The extremal loss of repair stars with shared exterior sites

A signed proper ternary clause contains one **pivot** and two exterior sites. Each pivot occurs $d$ times and its $2d$ exterior sites are distinct. Across pivots those sites can be shared. For a fixed split of $a$ positive and $b$ negative pivot literals, $a+b=d$, the supremum of the minimum fraction of failed clauses is exactly
```math
 \frac{H(a,b)}d,\qquad
 H(a,b)=\mathbb E\min\{\mathop{\mathrm{Bin}}\nolimits(a,1/4),\mathop{\mathrm{Bin}}\nolimits(b,1/4)\},
```
with independent binomials. It is attained on a finite formula with distinct ternary scopes. Even with **no repeated pair of sites**, explicit connected formulas at $d=30$ approach the same balanced value. The same unsigned scopes have perfect and far signings. On the far signing every word fails strictly more than $3s/32$ clauses, where $s$ is the number of original ordinary clauses. Both direct five-row printers preserve this minimum in units of failed rows.

The degree here bounds the distinguished shore. The preceding deterministic constructor passes for every signing through degree 29. Its degree-30 obstruction on a planted signing concerned the probability of a repair from a specified feasible Gram. The present far signing bounds the actual optimum over all words. [Constructor, planted signing and scored native lifts](independent-site-repair-of-the-mixed-clause-gram.md)

## An exact finite extremum

Independently fair exterior bits make the $d$ clause demands at a pivot independent Bernoulli trials of parameter $1/4$. The better pivot value pays the smaller of the positive and negative counts. Summing expectations over all pivots gives the upper bound for every signing, even with dependence between stars. Conditional expectation in the exterior bits constructs a word attaining at most this bound in polynomial time.

For equality take $d$ disjoint pairs of exterior sites. For each $`g\in\{0,1\}^{2d}`$ create a fresh pivot and print its $d$ clauses, with the stated fixed pivot signs and exterior literal switches given by $g$. For every fixed exterior word the translated words run through the whole cube. Minimizing over all private pivots therefore costs exactly $4^dH(a,b)$, independently of the chosen exterior. Each ternary scope occurs once. Giving the first exterior literal of every clause positive sign makes these same scopes satisfiable with the same pivot signs.

The worst sign split is balanced at every $d$. Write $p=1/4$ and $A,B$ for the binomials. Since $`2\mathbb E\min(A,B)=pd-\mathbb E|A-B|`$, consider moving one occurrence from the smaller side to the larger. With $`S=\mathop{\mathrm{Bin}}\nolimits(a,p)-\mathop{\mathrm{Bin}}\nolimits(b-1,p)`$ and $`a\ge b-1`$, the change in $`\mathbb E|A-B|`$ is $`2p\,\mathbb E\mathop{\mathrm{sign}}\nolimits(S)`$, using $`\mathop{\mathrm{sign}}\nolimits(0)=0`$. The distribution of $S$ is the sum of a symmetric difference of two identically distributed independent binomials and an independent nonnegative binomial. The expectation of its sign is nonnegative. By symmetry this proves the assertion. In particular
```math
 \max_{1\le d\le29}\mu_d=\frac{194769825489094721}{2089670227099910144}<3/32
 <\mu_{30}=\frac{27065987806868645}{288230376151711744},
 \qquad \mu_d=H(\lfloor d/2\rfloor,\lceil d/2\rceil)/d .
```
The first maximum uses the stated finite rational sums.

## Globally linear scopes

Use $W=32$ names per exterior group, indexed by the additive group of $`\mathbb F_{32}`$. Let $`Lx=Xx\bmod (X^5+X^2+1)`$, so $L$ and $I+L$ are invertible. For each pair of group labels $i,j$, each $x$, and each slot $k$ in a fixed $d$-element subset of the field, put $`y=k+Lx,\ z=x+y`$. Print the clause on
```math
                  A_{i,x},\quad B_{j,y},\quad C_{ij,z}.
```
Fix the pivot sign by slot with $a,b$ occurrences of the respective signs. The first two literal signs start positive. Each fixed $z$ sees once each chosen slot, with distinct $`x`$'s and distinct $`y`$'s. Every two sites in a row determine that row. In particular the entire source is pair-linear. For $`d>W/2`$ any two first-shore sites have a common second-shore neighbor in a chosen second group, and each second-shore site and pivot meets the connected exterior. Fixing one $x,y$ with $y+Lx$ a chosen slot exhibits $`K_{r,r}`$ in the primal graph when there are $r$ groups on each side.

For one group pair, let $F(U,V)$ be its minimum loss divided by $Wd$, with $`U,V\in\{0,1\}^W`$ the exterior words. Minimization is over exactly $W$ private pivot bits. Thus $`0\le F\le1`$ and its uniform mean is $H(a,b)/d$. Take $`Q=\mathbb F_{2^{2W}}`$ in a binary basis, label groups by $`i,j\in Q^t`$, and set $`r=|Q|^t`$. Use the two halves of
```math
                         g_{ij}=\sum_{\ell=1}^{t}i_\ell j_\ell\in Q
```
as the exterior switches in this group pair. Each switch applies to the local literal occurrence. A shared exterior variable still has one global value. The format allows direct indexing of any row and polynomial-time output in its full printed size. One may take $Q$ modulo $`X^{64}+X^4+X^3+X+1`$, whose irreducibility is checked by polynomial division.

For every nontrivial binary character $`\chi`$ on $Q$, the matrix $`\chi(g_{ij})`$ has pairwise orthogonal rows of squared norm $r$. For two different labels, varying a coordinate where they differ runs the field product difference through all of $Q$. Thus the matrix has operator norm $`\sqrt r`$. In the normalized Walsh expansion of $F$, every nonconstant coefficient $`\widehat F(p,q)`$ contributes
```math
 \widehat F(p,q)\,r^{-2}\sum_{i,j}
           (-1)^{p\cdot U_i}\,\chi_{p,q}(g_{ij})\,(-1)^{q\cdot V_j}.
```
Its absolute value is at most $`|\widehat F(p,q)|/\sqrt r`$ for every collection of exterior words. If $p=0$ or $q=0$, summing the corresponding constant vector gives the stronger factor $1/r$. By Parseval and Cauchy–Schwarz the total absolute nonconstant coefficient mass is at most $2^W$. The private bits in different group pairs are disjoint. Consequently the actual optimized $D=Wdr^2$-clause source satisfies
```math
              H(a,b)/d - 2^W/\sqrt r\ \le\ V_{\min}/D\ \le\ H(a,b)/d.
```
The upper bound follows from the fair-exterior argument for the actual signed input. Sending $t$ to infinity proves sharpness on the linear scopes. For other fixed degrees one can use any power of two $`W\ge\max(4,d)`$, any invertible $L$ with $I+L$ invertible, and the corresponding $Q$. Connectivity above used $`d>W/2`$.

At $`d=30,\ a=b=15,\ t=2`$, the discrepancy term is exactly $`2^{-32}`$. This gives a far source at the strict cutoff. A perfect signing sets all first-shore literals positive, preserving all scopes and the individual pivot signs. Alternatively the balanced planted signing from the preceding constructor works on precisely these scopes. The optimal five-row path completion realizes the failure of each old clause once, and every native completion has at least the sum of its old failures for the decoded word. Thus the minimum agrees in both direct printers. The far input here is specified by its row index. Its $`2^{128}`$ groups per shore were not enumerated. [Literal path minimum and projector](local-degree-transfer-for-five-row-source-loss.md)

## Paired rows and bounded occurrences

For a genuinely mixed example use one marked slot in every group pair with $`i\equiv j\bmod 64`$, interpreting the packed labels as integers. For each marked $x$ add the opposite pair on $`(A_{i,x},-Z_{i,x},B_{j,y})`$ with $Z$ a separate copy. These added clauses cost zero simultaneously at $Z=A$ for every exterior assignment. Hence the original minimum is exactly unchanged and $`s=D(1+2/(30\cdot64))`$. The true gap is positive even after paying for their full ordinary-clause count, since
```math
   \mu_{30}-\tfrac3{32}(1+2/(30\cdot64))
        =\frac{81212724873017}{1441151880758558720}>2^{-32}.
```
The pure source has linear scopes. Added opposite pairs intentionally duplicate their scopes. The previous component matching retains every unpaired clause on both signings. Its incidence depends only on the protected paired triangles and these unpaired scopes. [Dense matching control](independent-site-repair-of-the-mixed-clause-gram.md)

For an unbounded-width pure family with a fixed overall occurrence bound, fix this single $t=2$ far block. Take one copy per vertex of any connected simple cubic base of unbounded treewidth. Designate three exterior variables from a single first-shore group at each vertex, one per incident edge. Along each base edge identify its two assigned variables. Each pair of blocks meets at most once, and each terminal is used once. Thus all pairs of source sites still occur at most once and the pivot degree remains 30. For every assignment, each block retains its lower bound on all exterior words. The all-positive first-shore signing remains perfect. The maximum occurrence is at most $2dr$, an absolute, large constant. For the minor, removing the three terminals from one block leaves it connected by the common-neighbor argument, and every old terminal has a neighbor in the remainder. Assign the shared terminal of each edge to either endpoint's branch set. The two connected branch sets are adjacent for every original edge. This proves the claimed width growth without any assumption on the signing.

The checker directly scores the flat stars, every assignment of two miniature cells, signed field character sums, the terminal identifications and both native lifts. It checks indexed rows of the full $d=30$ example and its exact rational margin. The $3/32$ extremum settles guaranteed word quality for this repair geometry. The difficulty of finding a passing word on every satisfiable input at degree 30 is still a distinct question. [Source generator and exact controls](../experiments/signing_dense_repair_stars_at_the_extremal_loss.py)
