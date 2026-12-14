# Extracting a native word from all triangle tests at rank three

Let $G$ be a positive semidefinite matrix of unit diagonal on the native sites. For each three distinct sites and all choices of signs, require
```math
        1+s_i s_jG_{ij}+s_i s_kG_{ik}+s_js_kG_{jk}\ge-\epsilon . \qquad (1)
```
At rank at most three and $`\epsilon=0`$, a deterministic algorithm constructs a distribution of Boolean words realizing *every entry* of $G$. One of at most eight words up to complement has weighted native NAE loss at most the prediction of $G$. In particular, perfect printed tests give a perfect word. For $`0<\epsilon\le1/16`$ the algorithm constructs a distribution within $`16\epsilon`$ in maximum entry error, so the additive loss cost is at most $`12\epsilon`$ times the total weight. The tests in (1) include triples absent from the native formula. Weights are nonnegative. Exact rational input gives polynomial bit complexity throughout.

## Counting the sign classes

Realize $`G_{ij}=v_i\cdot v_j`$ by unit vectors and put $`S=\{v_i,-v_i\}`$. For $`x,y,z\in S`$, (1) applied with signs $x,-y,z$ gives
```math
                (x-y)\cdot(z-y)\ge-\epsilon .
```
If site indices repeat, the same bound follows from unit lengths and $`|G_{ij}|\le1`$. At zero error the angles between the two differences are all nonobtuse. Write $`K=\mathop{\mathrm{conv}}\nolimits(S)`$. For any distinct $x,y$, the linear form $u=x-y$ attains its maximum at $x$ and minimum at $y$. Consequently $(K+x)/2$ and $(K+y)/2$ have disjoint relative interiors. All these copies are contained in $K$. Comparing their volumes in the $r$-dimensional span gives $`|S|\le2^r`$. Central symmetry pairs each point with a distinct antipode, so at rank three there are at most four classes. This is the volume argument for the Danzer–Grünbaum bound on a nonobtuse set. [Danzer and Grünbaum, *Mathematische Zeitschrift* 79 (1962), 95–99](https://faculty.washington.edu/moishe/branko/BG31.Zwei%20Probleme.pdf)

The algorithm identifies equal or antipodal vectors by comparing Gram entries with $1,-1$. Retain one representative per class and record each site's relative sign. No vector factorization is required.

## A joint law on up to four labels

Fix the first representative sign to $+1$ and let $`B_i`$ indicate that representative $i$ has sign $-1$, for the remaining at most three labels. For three such indicators the required probabilities are
```math
 p_i=(1-G_{0i})/2,\qquad q_{ij}=(1-G_{0i}-G_{0j}+G_{ij})/4 .
```
The triangle inequalities containing $0$ give the four elementary bounds on each pair table. With $`t=\Pr(B_1=B_2=B_3=1)`$, the eight word probabilities are nonnegative exactly for
```math
 \max(0, q_{12}+q_{13}-p_1,q_{12}+q_{23}-p_2,q_{13}+q_{23}-p_3)
 \le t\le
 \min(q_{12},q_{13},q_{23},1-\textstyle\sum p_i+\sum q_{ij}).
```
Every lower entry is at most every upper entry. Aside from the pair bounds, the needed comparisons are the four signed inequalities on $1,2,3$. For instance $`p_1+q_{23}-q_{12}-q_{13}=(1-G_{12}-G_{13}+G_{23})/4`$, and the last upper entry is $`(1+G_{12}+G_{13}+G_{23})/4`$. Take the largest lower entry for $t$, then use inclusion and exclusion to print the eight atoms. With fewer representatives the single or pair table suffices. Restore all recorded signs. Randomly complementing the entire word gives unbiased sites if required.

For a signed NAE row with literal signs $a,b,c$, the indicator of failure is $(1+ab+ac+bc)/4$. The expected weighted loss is therefore exactly the Gram prediction. Score each positive-mass word and retain the least loss. This algorithm constructs the word from the input Gram and the original clauses. Obtaining a suitable Gram on an arbitrary YES is a separate search problem. A satisfying word itself always gives a feasible rank-one Gram.

## Entrywise stability with an explicit loss bound

Greedily keep pairs $`\{x,-x\}`$ at squared distance at least $`13\epsilon`$ from every point retained previously. Each pair has internal squared distance four. Each omitted site has a signed representative at smaller squared distance. The algorithm uses just $`2(1-|G_{ij}|)`$ for comparisons.

Take the hull $K$ of the retained signed points in its own span of dimension $`d\le3`$. For a pair $x,y$ with $`L=\|x-y\|^2\ge13\epsilon`$, the width of $K$ along the linear form $x-y$ is at most $`L+2\epsilon`$. This follows by taking $y$ and $x$ in turn as the vertex of the approximate nonobtuse-angle inequality. The copies $(1-a)x+aK$ and $(1-a)y+aK$, for $a=13/28$, have disjoint relative interiors since $`(1-a)L\ge a(L+2\epsilon)`$. They lie inside $K$. The number of retained points is thus at most $`(28/13)^d\le(28/13)^3<10`$. It is even, giving at most four classes again.

The signed triangles also give $`|x\cdot z-y\cdot z|\le1-x\cdot y+\epsilon`$ for signed sites $x,y,z$. Substituting the two signed representatives into any entry therefore costs at most $`15\epsilon`$ in total. Shrink the off-diagonals of the representative Gram by the factor $`1/(1+\epsilon)`$, leaving its diagonal one. All distinct representative triples now satisfy (1) exactly, and each entry changes by at most $`\epsilon`$. The four-label construction extends this law to the native sites, with entrywise error at most $`16\epsilon`$. The three pair terms per clause give the stated $`12\epsilon`$ loss bound. Thus a certificate with prediction plus this allowance strictly below the NO threshold yields a verified native word.

## The equality wire and the first nonclassical rank

In the five-row rational equality wire, the unprinted triple $b,p,v$ has correlations $`G_{bp}=2/3`$, $`G_{bv}=1/9`$ and $`G_{pv}=-2/3`$. It has $`G_{bp}+G_{bv}-G_{pv}=13/9`$, exceeding the classical upper bound one by $4/9$. Any classical approximation incurs maximum entry error at least $4/27$. The triple alone attains that distance by changing the correlations, in the same order, to $14/27,-1/27,-14/27$, which satisfy all triangle inequalities. [Wire and its native signs](rank-three-gram-data-for-the-full-native-gap.md)

The same separation applies to a normalized-trace Gram of binary observables when just $b,p$ commute, as required in their actual printed row. Measure $b,p$ jointly, then measure $v$. For their joint spectral projectors $`P_{st}`$ and the projectors $`Q_u`$ of $v$, the word law is $`\tau(P_{st}Q_u P_{st})`$. Cyclicity and $`P_{st}^2=P_{st}`$ show that its three pair products have means $`\tau(bp),\tau(bv),\tau(pv)`$. Thus the triangle obstruction applies even if $v$ fails to commute with both earlier measurements. This argument uses the tracial state.

At rank four take five unit vectors at the vertices of a regular simplex, with Gram off-diagonals $-1/4$. Every signed triangle has slack at least $1/4$. For a global word $z$, $`(\sum_i z_i)^2\ge1`$ by odd parity, whereas the Gram predicts zero. Perturbing each pair by at most $e$ increases this prediction by at most $20e$, giving $`e\ge1/20`$. The uniform law on words with two positive sites has all pair products equal to $-1/5$, attaining this distance. This separates *realization of the entire Gram* at the next rank. Every simplex triple has strictly positive minimum predicted loss, so the extraction question for perfect rank-four tests remains separate. [Related higher-rank local metric obstructions](large-local-metric-splits.md) · [Exact finite controls](../experiments/extracting_native_words_from_all_triangle_rank_three_grams.py)
