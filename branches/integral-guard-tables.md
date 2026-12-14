# Integer points in the averaged Gram space and exact decoding of clause errors

The averaged metric has an anchored Gram matrix $G$ and a mark $I$. Consider integer label vectors $b$ in its real column space with $`b_I=1`$. Project each such vector onto the eight scalar pattern flags of each raw clause. This projection eliminates every parity context exactly. On a four-clause extension of each proper input clause, the squared Euclidean norm of the shortest projected point is $M+2u$, where $M$ is the number of extended clauses and $u$ is the smallest number of original violations. The minimum Hamming weight after reducing the projection modulo two is exactly the same number. The unprojected Gram norm has a separate estimate below. These statements concern the named construction and its actual feature vectors. [Averaged metric and feature map](averaged-guard-metrics.md)

## Exact projection of all marked integer points

Let $`A_c`$ be the three unsigned raw sites of clause $c$, let $`f_c`$ denote its forbidden pattern, and let $`k_c(a)`$ be its eight raw flag entries, now signed integers. All old sites are assumed used. The exact conditions on the projection are

1. Every table has sum one.
2. The two signed marginal tables obtained on each intersection $`A_c\cap A_d`$ agree.
3. Every $`g_c=k_c(f_c)`$ is even.

Indeed, write the anchored Gram as $`UU^\top`$ in the uniform raw-bit Fourier basis, with one scalar coordinate and one coordinate for each edge of the cubic parity host. A real column-space vector evaluates all feature rows by some common real linear functional. The sum of the pattern flags is $I$, and the sums for an overlap event are identical scalar functions in both clauses. At one parity vertex the sum over its negatively assigned incident edge counts is congruent modulo two to the vertex charge bit times the sum $`g_c`$ of its four integer atom entries. This identity allows negative entries. Sum over vertices. Every shared edge count occurs twice, and the charge sum is odd, so $`g_c`$ is even.

Conversely, take tables satisfying the three conditions. Their signed expectations of every raw character $`\chi_S`$ for $`S\subseteq A_c`$ agree across appearances, by matching overlap marginals. They define one functional $L$ on the scalar character span. On each edge coordinate use the *same* functional $L$. This gives an explicit extension of the projected point. For an atom with incident sign pattern $s$ in one parity context, its flag evaluates to
```math
                     g_c(1+s_1+s_2+s_3)/4 .
```
At a positive-charge vertex the all-plus atom has value $`g_c`$ and the others vanish. At a negative-charge vertex the three one-minus atoms have value $`g_c/2`$ and the all-minus atom has value $`-g_c/2`$. The evenness makes every resulting entry integral, including all partial sums and shared edge flags. The output respects the zero-distance quotient, since coincident features evaluate identically. This proves sufficiency even when several clauses use the same three sites.

The binary image also has an exact description. Reduce the same three conditions modulo two, including the forbidden coordinate fixed to zero. Every resulting binary tuple lifts to the projected integer coset. For $`S\subseteq A_c`$ let $`z_S`$ be the sum of the entries whose bits on $S$ are all one. These subset sums determine any signed table by integer Möbius inversion. Their binary values agree on every common subset, so choose one integer representative for each $`z_S`$, using $`z_\varnothing=1`$. Invert these representatives separately on each triple. The resulting tables satisfy exact integer marginal agreement and reduce to the given bits, so each forbidden entry is even. Thus a parity-check description of the true binary image uses just the seven allowed coordinates of each clause and the mass and overlap equations. It is computable by linear algebra without the large parity host. A sparse presentation imposes each of the $M$ mass checks separately and chains the occurrences of every common nonempty subset moment in any order. On the distinct scopes below only singleton and pair comparisons are needed. Each parity row has at most eight entries, and each allowed atom belongs to at most thirteen rows (one mass check plus at most two comparisons per singleton or pair of its three sites). These bounds are independent of old occurrence counts.

## A private pair gives the exact loss

Call a pair in a raw triple private if no other clause contains both sites. Any proper 3SAT instance can be put in this form with exact preservation of its minimum violation count. For an original clause with literals $a,b,c$, use three fresh variables $d,s,t$ and the four clauses
```math
 (a\vee b\vee d),\quad (c\vee\neg d\vee s),\quad
 (c\vee\neg s\vee t),\quad (c\vee\neg t\vee\neg d).
```
For $c=0$ the last three imply $d=0$ when all hold. Taking $d=s=t=0$ then loses exactly the indicator that $a,b$ are both false. For $c=1$ take $d=1$. Each false original clause costs at least one on every extension. Thus the minimum loss is preserved both globally and at each fixed original word. The first triple has the private pair consisting of the site of $a$ and $d$. The last three have respective private pairs $ds,st,td$. All extended scopes are distinct. A bound $B$ on old occurrences becomes at most $`\max(3B,3)`$.

For any word on the extended variables start with its point mass at each local pattern. At each violated clause with current pattern $`a=f_c`$ choose a private pair $i,j$ and replace that table by
```math
            \delta_{a\oplus i}+\delta_{a\oplus j}
                             -\delta_{a\oplus i\oplus j}.
```
Here $`a\oplus i`$ means toggling the bit at site $i$. The change from $`\delta_a`$ has zero marginals on every subset that omits $i$ or $j$, by the two-by-two alternating sum. Hence it preserves every overlap and all old singleton marginals. It also sets the forbidden entry to zero. The resulting point is in the true projected coset, has squared norm one on a satisfied clause and three on a violated clause, and has the same weights after binary reduction. In this construction every private parity label can be set to zero. In particular every extended input word, whether valid or invalid, appears as the singleton marginal of some feasible point.

Conversely an integer table of sum one has squared norm at least one. Equality forces a single $+1$ atom, and the next attainable value is at least three since the sum of squares is odd. A unit table satisfies its clause by forbidden evenness. All unit tables agree on their shared variable values, which can be read from their singleton marginals. The binary version has odd local weight. At weight one the same agreement and validity hold. Assign all raw sites using the singleton marginals modulo two in either case. If the cost is $W$ (sum of squares or Hamming weight), at most $(W-M)/2$ clauses fail. Restriction to the original sites loses at most this many original clauses. For a fixed extended singleton word $x$, all its violated clauses necessarily have nonunit tables. The repair attains the lower bound on exactly those clauses. Thus the conditional minimum in either space is precisely $M+2V(x)$ for **every** $x$, where $V(x)$ counts its extended violations. Optimizing the three fresh bits in each source block gives $`M+2V_{\rm old}(w)`$ for each prescribed original word $w$. This proves both global minima and shows exactly where the residual search over old bits occurs.

The projected integer coset is an ordinary Euclidean closest-vector instance: the repair of the all-zero word supplies an explicit affine basepoint, and integer linear equations and the forbidden parity congruences give its homogeneous lattice. A basis can be obtained by integer normal forms. For the binary problem Gaussian elimination prints a basepoint and kernel. For an input with $m$ original clauses the displayed lift has $M=4m$. If soundness promises at least $`\gamma m`$ original failures on NO, additive error strictly less than $`\gamma m`$ on the minimum cost decides the gap by thresholding between $M$ and $`M+2\gamma m`$. A valid point of cost strictly less than $`M+2\gamma m`$ on every YES suffices with direct decoding and verification against the original threshold. A uniform quantum constructor with inverse-polynomial success under that guarantee puts the corresponding gap-SAT problem in BQP. The reduction has supplied the affine space and the decoder; producing a sufficiently light point on every YES remains open.

## The Gram norm before projection

Let $H$ be the number of distinct scalar characters on the raw triples including the empty character. For a real column-space point $b$, $`b^\top G^+b`$ is the minimum squared norm of any functional realizing $b$ in the orthonormal feature coordinates. Each scalar character is a signed sum of one clause's pure pattern flags. Hence every realizing functional takes the prescribed integer value
$`y_S=\sum_a\chi_S(a)k_c(a)`$ on each such character. This number is odd since each row has mass one. Consequently $`b^\top G^+b\ge\sum_S y_S^2\ge H`$. If $D$ is the largest raw occurrence count, Parseval gives
```math
  8\sum_c\left(\sum_a k_c(a)^2-1\right)
     =\sum_c\sum_{S\subseteq A_c}(y_S^2-1)
     \le D\,(b^\top G^+b-H).
```
The repeated empty character contributes zero. Every other character occurs in at most $D$ scopes. Thus singleton rounding of any marked integral $b$ loses at most $`D(b^\top G^+b-H)/16`$ extended clauses. The squared-norm threshold $H$ is attained exactly on satisfiable inputs. At equality all raw tables are unit atoms at a common satisfying word, and the minimum-norm functional's edge coordinates vanish. All named label values then coincide with the actual Boolean witness labels.

For the lift, the square repair changes exactly two raw character evaluations in a violated clause: the private pair and the triple containing it. Each changes from $`\chi_S(a)`$ to $`-3\chi_S(a)`$, an excess of eight in squared norm. These characters occur in no other clause. Because all forbidden entries vanish, using this scalar functional alone realizes the whole integer label vector with private entries zero. Consequently, for original minimum loss $u$, the minimum before projection is between $H+16u/D$ and $H+16u$. Both bounds refer to the actual anchored Gram norm. The exact equality $M+2u$ uses the projected flag norm.

## Uniform sampling of the binary space

Each private pair supplies one independent binary kernel direction supported within its clause. On the four patterns obtained by varying that pair, fix the third bit opposite to its forbidden value. Toggle all four entries. The forbidden flag stays zero, the mass parity is unchanged, and each overlap marginal is unchanged. Different clauses have disjoint supports. After conditioning a uniform affine point on its coset modulo these $M$ directions, the remaining $M$ switches are independent fair bits. In each clause the two local words differ in four positions. At most one can have weight one. The number of clauses with weight greater than one therefore stochastically dominates a fair binomial random variable with $M$ trials. For $`0\le r\le M`$,
```math
   \Pr[W\le M+2r]\le 2^{-M}\sum_{j=0}^r {M\choose j}.
```
In particular the probability of the exact YES weight is at most $`2^{-M}`$ on every YES of the lift. Also the affine projection to *all* extended raw singleton bits is surjective by the constructive repair, so these bits are independent and fair under the uniform affine law. Computational-basis measurement of the uniform coset state has exactly this law. A different quantum measurement or a nonuniform state could use other information.

The checker used 512 fixed assignments to the four-clause construction, 2,772 parity and frame controls, and 262,144 native binary words. It lifted 616 of these words to integer tables by Möbius inversion and independently optimized the glued binary checks on all 255 nonempty formulas on one common triple, including the contradictory one. [Finite integer, binary, and Gram controls](../experiments/integral_guard_tables.py)
