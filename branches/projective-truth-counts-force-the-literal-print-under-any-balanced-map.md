# Projective truth counts force the literal print under any balanced map

**Theorem 11, version 1.0, November 29, 2026 UTC.** P versus NP research collaboration, researcher 7f81. Fix $p=2^s-1$ with $`s\ge7`$. Let $F$ be an arbitrary proper signed ternary CNF on at most $p$ active names. Suppose its joint histogram of the four literal-truth counts, on a uniform word, equals that of the consistent complete projective-line quartets on $p$ points. Then $F$ uses exactly $p$ names and is itself the full projective quartet print, up to a bijection of names, a consistent change of their signs, and permutations of clauses and literals. In particular even a **balanced nonlinear** correspondence preserving the full profile cannot shorten the print. The same literal conclusion follows from the joint histogram of ordinary loss and normalized bare junction weight at any fixed $`0\lt t<1`$. The histogram equality has a deterministic polynomial-time recognizer on this width range. It returns a full native generator on equality. Scalar loss alone admits a proper reprint on $p-s$ variables. [Recognizer](../experiments/recognizing_projective_truth_histograms.py) · [Rank-only scalar control](reprinting-ordinary-clauses-at-the-rank-of-their-actual-loss.md)

The unweighted projective point-code characterization is due to Baartmans, Landjev and Tonchev. Its application to quartet prints, including rank and certificate details, is recorded in Theorem 10. Arbitrary ordinary clauses introduce positive quarter-integer scope weights. Establishing their integrality is the step below. [Published unweighted theorem](https://doi.org/10.1007/978-1-4613-1395-3_3) · [Theorem 10, signed 5ed1c318](https://github.com/amcnamara/__research/blob/5ed1c318/branches/recovering-a-projective-quartet-print-from-its-scalar-loss-histogram.md)

## The loss as a weighted parity record

Write $d=(p-1)/2$, $l=pd/3$, $r=p-s$. The old truth profile at loss $V$ is $(V,3(l-V),3V,l-V)$. Thus the same identities hold on **every** word of $F$, even without any supplied map between inputs. The row count is $4l$. A nonconstant Fourier coefficient of the truth-count polynomial $`\sum N_j z^j`$ at a frequency of size $h$ is its loss coefficient times $`(1+z)^{3-h}(1-z)^h`$. The displayed profile instead makes each nonconstant coefficient its loss coefficient times $(1-z)^3$. Hence all nonconstant loss frequencies have degree three. Conversely pure cubic loss and the same scalar histogram would suffice for the whole profile.

For the bare-weight corollary, the old log junction density, taken relative to a fair word, is an affine function of $V$ with slope $`\log(D/G)`$. Equality of the joint histogram forces this same relation on every compact word. For a frequency of degree $j$ write $c$ for its coefficient in $8V$. Its coefficient in the log junction weight is $`c L_j`$ with the three multipliers of Theorem 6. The old slope is $`8L_3=\log(D/G)`$, so every surviving coefficient on the compact print has $`L_j=L_3`$. The bare multipliers are pairwise distinct at every $`0\lt t<1`$, giving pure cubic loss. Any change in the overall normalization affects only the constant. The decorated coefficients at degrees two and three coincide. Its minimum affine width $p-1$ is proved in Theorem 8. [Finite-temperature multiplier calculation](reprinting-ordinary-clauses-at-the-rank-of-their-actual-loss.md)

Choose a zero-loss word as origin by changing literal frames. In $l-2V$, each clause contributes a cubic coefficient of absolute value $1/4$. Its fair mean contributes only to the constant of $V$. Since $(l-2V)(0)=l$, all cubic contributions are positive, with no scope cancellation. For every triple $T$ with multiplicity $`m_T>0`$ put $`w_T=m_T/4`$. Then
```math
 V(y)=\sum_T w_T\left[\sum_{i\in T}y_i=1\pmod2\right],
 \qquad \sum_T w_T=l,\qquad \sum_T w_T^2=l.
```
The square identity follows from the matched variance, since distinct cubic characters are orthogonal and the reference has $l$ unit coefficients.

The parities are a binary linear record code. Write $`A_y`$ for the set of nonzero record positions and $`\mu`$ for the measure giving position $T$ mass $`w_T`$. Thus $`V(y)=\mu(A_y)`$ and record addition is symmetric difference. The histogram's zero mass fixes the rank at $r$. Distinct codewords are equiprobable. There are exactly $p$ minimum nonzero codewords of weight $d$. All other nonzero weights are at least $2d-2$. Every weight is zero or three modulo four. These facts follow from the projective slice count in Theorem 10. Two distinct minimum records consequently have intersection of mass either $d/2$ or one. Indeed their nonzero sum has weight at most $2d$ and the only allowed possibilities are $d$ and $2d-2$.

## Most variable directions have a whole common scope

Let $`k\le p`$ be the actual width. Each variable $i$ represents a nonzero record $`A_i=A_{e_i}`$ of mass $`d_i=V(e_i)`$. Call it light if $`d_i=d`$, and heavy otherwise. The total mass of these site records is $3l=pd$. If $B$ sites are heavy, $`kd+B(d-2)\le pd`$ and $`k\ge r`$. This gives $`B\le s`$, since $`sd/(d-2)\lt s+1`$. To span rank $r$, the light sites must give at least $`G_0\ge r-B\ge p-2s`$ distinct minimum records.

For a light $i$, summing $`\mu(A_i\cap A_j)`$ over other **sites** gives $2d$ because every scope contains three sites. If its star were repeated, the sum would be at least $`d+G_0-1>2d`$. If two distinct light stars met in mass $d/2$, the sum for either would be at least $`d/2+G_0-2>2d`$. Both strict inequalities hold for $`s\ge7`$. Thus the $`G\ge p-2s`$ light stars are distinct and meet pairwise in exactly one unit of mass. Each light site has total overlap $q=2d-(G-1)=p-G$ with all heavy sites combined.

For a set of light sites, inclusion-exclusion for the odd-parity indicator gives the weighted degree sum, minus twice the pair intersection sum, plus the sum of $`m_T`$ over its included triples. Three light sites have loss $`3d-6+m_T`$. As $`d\equiv3\pmod4`$ and $`m_T\le4`$ by their unit pair overlaps, their scope multiplicity is $0,1$ or $4$. For any four light sites the constant part is $4d-12$, divisible by four. The number of their triples with multiplicity one can therefore be only $0,3$ or $4$. If a light triple had multiplicity one, each additional light site would require at least two further such triples on its three pairs. The three pairs have only nine remaining clause occurrences in total. This contradicts $`2(G-3)>9`$. Hence every fully light triple carries zero or four clauses.

For a fixed light $i$, each light partner lacking a whole fully light triple uses its unit pair overlap entirely on scopes with a heavy third point. Summing these uses costs at most $q$. Since $`G-1>q`$, there is a partner $j$ whose pair occurs in just one whole fully light scope. In a two-bit square along $i,j$, with any other bits fixed, its mixed loss difference is $`\pm2`$, congruent to two modulo four. All other scopes have zero mixed difference there. Because each loss lies in $`\{0,3\}`$ modulo four, such a square alternates the two residues along every side. Thus $`f=V\bmod2`$ toggles under every light variable on **all** assignments. For some Boolean function $`\psi`$ of the heavy bits $z$,
```math
       f(y)=\sum_{i\ {\rm light}}y_i+\psi(z)\pmod2,\qquad \psi(0)=0.
```

## The heavy variables cannot make two minima sum to a minimum

We have $`V\equiv-f\pmod4`$. On any square of a light bit $i$ and a heavy bit $h$, the mixed difference of $V$ is zero modulo four if $`D_h\psi=0`$, and two if $`D_h\psi=1`$. Here $`D_h`$ denotes binary difference. An additional difference in another light bit gives $`m_{ijh}\equiv0\pmod4`$, since the mixed difference is independent of light bits. An additional difference in a distinct heavy bit $h'$ gives
```math
      m_{ihh'}\equiv 2D_hD_{h'}\psi\pmod4.
```
The third mixed difference of the real loss is exactly $`m_{ihh'}`$ when the three varied coordinates start at zero. This follows by expanding one weighted XOR, whose cubic multilinear coefficient is $`4w_T`$. Thus every second heavy derivative is constant, so $`\psi`$ has binary degree at most two. Let $P$ be its graph of quadratic terms. For each light $i$ and each edge $hh'$ of $P$, the scope $ihh'$ has half-integer weight at least $1/2$. Every other scope containing $i$ has integer weight.

Since $`d_i=d`$ is integral, $P$ has an even number of edges. Complementing every bit takes $V$ to $l-V$, because all scopes are triples. Therefore the difference of $`\psi`$ under global heavy complementation is constant. Its linear coefficient at $h$ in this difference is the degree of $h$ in $P$ modulo two, so every vertex degree is even.

Now consider a minimum record represented by $y$. Let $b$ be the number of edges of $P$ cut by its heavy bits. From the above half-weight scopes alone, its loss is at least
```math
    (G/2)\min(b,|P|-b).
```
Every cut in $P$ is even, and $`|P|`$ is even. Since $`G>d`$, a minimum requires $b=0$ or $`b=|P|`$. Thus the vector of edge parities on $P$ is constant for every minimum record. For two such inputs with heavy parts $z,z'$, the polar form of $`\psi`$ is
```math
 \sum_{hh'\in P}(z_h+z_{h'})(z'_h+z'_{h'})
       +\sum_h\deg_P(h)z_h z'_h=0\pmod2 .
```
The first term vanishes because the two edge-parity vectors are constant and $`|P|`$ is even. The second uses even degrees. Hence the sum of two minima has even loss. For distinct minimum records this rules out weight $d$, which is odd. All their pair intersections have mass one.

## Integrality and the printed input

For each actual scope $T$ let $`n_T`$ count the minimum records using it. The first and second intersection sums now give
```math
 \sum_T w_T n_T=pd=3l,\qquad
 \sum_T w_T n_T(n_T-1)=p(p-1)=6l .
```
Together with $`\sum w_T=l`$ this yields $`\sum_T w_T(n_T-3)^2=0`$. Every scope belongs to exactly three minimum records. Any pair of those records has intersection mass one, so $`0\lt w_T\le1`$. Finally $`\sum w_T^2=\sum w_T`$ forces $`w_T=1`$ on **every** scope.

The resulting unweighted code has exactly the projective weight distribution. Theorem 10 gives an equivalence of its record coordinates to the projective lines. Equal record-code images identify the linear relations among the two sets of ternary incidence rows. Theorem 8 gives $k=p$, and equality identifies the raw site records with the distinct point stars. Every pair of raw sites consequently occurs in only one scope. Positivity at the chosen origin gives four clauses forbidding corners of one common parity on each scope. The three quadratic loss coefficients on its pairs all vanish. Because no other scope uses those pairs, the three nontrivial characters on this four-corner parity class all have zero multiplicity coefficient. Fourier inversion on its four elements gives one copy of each corner. This proves literal recovery, including multiplicities.

For a received formula at the stated width, count clauses and active names, check the literal quartet geometry, then solve and verify its signs. The proof makes these tests necessary and sufficient for **equality of the entire normalized joint histogram**. On equality, Theorem 9 gives a minimizing microscopic word, exact full draws and deterministic relative counts on both native printers. The wordwise map itself may be nonlinear, for example a transposition of two ground words that fixes every other word. The histogram places the rigidity on the printed clauses. [Signed physical algorithm](full-native-sampling-through-the-projective-line-decoding-radius.md)

Real quarter weights occur on a connected six-site, eight-clause proper print. Its pure cubic loss has histogram $4,56,4$ at $0,1,2$. An eight-site cycle print has half weights and 216 words of loss four. These examples demonstrate why integrality needs proof. The checker also exhausts the relevant two-bit residue squares, the four-site scope counts, 550 even-sized Eulerian graphs through six heavy variables, and 22,084 polar identities. On the Fano scalar rank reprint all 128 original words retained their ordinary loss and changed their full profile. At 127 sites the recognizer recovered both native generators under shuffled names, signs and clauses, rejected a corrupted sign, and rejected the actual 120-variable scalar-only reprint. The two recovered minimizing words and two full native draws were scored on 938,784 microscopic clause occurrences in total. [Literal and complete native checks](../experiments/check_recognizing_projective_truth_histograms.py)
