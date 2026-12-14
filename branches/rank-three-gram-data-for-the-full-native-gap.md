# Perfect rank-three Gram data on both sides of a signed NAE gap

**Claim.** Given a bounded-occurrence signed ternary not-all-equal (NAE) instance with $m$ rows, there is a deterministic linear-size replacement with exactly $16m$ proper ternary rows. For each fixed assignment of the old sites, its minimum number of failures over all new sites equals the old number of failures. In polynomial time the reduction also gives a single rational unit-vector assignment in three dimensions. Each new row has a consistent unbiased local probability table supported on its six passing words, with mass at least $1/18$ on each. Thus a rank-three perfect local Gram certificate, even one supplied explicitly with strictly positive allowed probabilities, is available on the entire image of the gap reduction. Constructing a word below its NO threshold on every YES gives a decision algorithm for the source gap by checking the returned word. The construction requires only a fixed finite list of vector types.

For signed literal vectors $A,B,C$, a perfect unbiased table exists when $`\|A+B+C\|^2=1`$ and the three numbers $`(1+B\cdot C)/2,(1+A\cdot C)/2,(1+A\cdot B)/2`$ are nonnegative. These numbers sum to one. Give the two complementary passing words whose minority is at each position half the corresponding number. The resulting marginals reproduce all three pair products. Sign switching recovers the global site coordinates. Different rows therefore agree on any one or two common sites.

## A five-row equality with separated vectors

Use sites $a,b,u,v,p,q$. A minus sign negates a literal. The rows are

```math
(b,-u,-v),\quad(a,-u,-q),\quad(a,-b,p),\quad(a,-v,-p),\quad(a,-b,q).
```

When $a=b$, setting all six bits equal passes every row. For $a=+,b=-$, rows three and five force $p=q=-$, then rows two and four force $u=v=+$, and row one fails. This extension has just one failure. Negating the whole assignment covers the other unequal boundary. The minimum is exactly $`[a\ne b]`$.

In site order the vectors, multiplied by three, are
```math
(3,0,0), (1,2,2), (1,2,-2), (1,-2,2), (0,3,0), (0,0,3).
```
The first row has signed pair dots $-1/9,-1/9,-7/9$. Each other row has the multiset $-1/3,0,-2/3$. These data give strictly positive passing tables while the endpoint dot is $1/3$.

## A replacement for one unsigned row

Give all three input hubs the vector $e=(1,0,0)$. They may denote repeated uses of a bit. Use three private output sites with vectors
```math
w_1=(3,-6,-6)/9,\quad w_2=(3,-6,6)/9,\quad w_3=(-7,4,-4)/9.
```
For the first two bits use one copy of the equality from $e$ to the corresponding $`w_i`$. For the third use two in series, first to $v=(3,6,-6)/9$ and then to $`w_3`$. The three copies starting at $e$ use reflections in coordinate planes to send the original endpoint vector to the indicated destination. For the fourth use the orthogonal matrix
```math
\tfrac13\begin{pmatrix}1&-2&-2\\2&-1&2\\-2&-2&1\end{pmatrix},
```
which sends the original endpoints to $`v,w_3`$. Each occurrence of $u,v,p,q$ internal to an equality is private. Add one positive NAE row on the three fresh output sites. Their sum is $(-1,-8,-4)/9$, of norm one. The pair dots are $1/9,-7/27,-23/27$. The resulting probabilities on complementary pairs are $5/9,10/27,2/27$. Every coordinate used in the replacement belongs to $`\tfrac19\mathbb Z`$.

This gives 21 rows and 20 fresh sites. Copying every bit gives exactly the old loss. If the old row fails, passing all equalities forces the new row to fail. The minimum is therefore the old loss. Using one hub for all three inputs gives a standalone unsatisfiable 21-site example with minimum one, proper distinct row scopes and perfect rank-three data.

## Signed source and gap

Retain each source site as a hub. For each negative occurrence of $x$, introduce a fresh hub $y$ and one unsigned replacement with inputs $x,x,y$. Its minimum is $`[y=x]`$. Use a further unsigned replacement on each old row's three literal hubs. All internal sites and all negative-occurrence hubs are private to that source row. If a failed original row becomes passing on its literal hubs, at least one negative-occurrence consistency check costs one. Taking all literal hubs correctly and all copies equal realizes the original loss simultaneously. This proves the pointwise minimum identity. For a source gap $0$ versus at least $gm$, the new gap is at least $g/84$ as a fraction of the printed rows. Each source row adds at most 83 sites. A source site of occurrence $D$ is used at most $8D$ times. A new negative-occurrence hub is used at most eight times, and an intermediate equality endpoint at most seven times. Complementing all three literals of any old row preserves its predicate and lets the compiler choose at most one negative occurrence per row. With this preprocessing at most $42m$ rows suffice and the gap fraction is at least $g/42$. Every printed row has three distinct sites. Fresh private sites in different equality copies and fresh endpoints in the final row keep their scopes distinct.

At rank two there is a direct converse. Adjoin the fourth unit vector $-(A+B+C)$ in a perfect local row. Four unit vectors of sum zero in a plane split into antipodal pairs. Indeed, opposite pair sums specify the same midpoint upon negating one pair, and a noncentral chord of the unit circle is determined by its midpoint. A zero midpoint already gives an antipodal pair. Hence two of the three signed literal vectors are antipodal. A generic hyperplane through zero then signs every row correctly, even when only the individual row ranks are at most two. Alternatively one may use the Gram entries $-1$ in signed coordinates and propagate the resulting consistent Boolean relations. Together these facts put the transition for ordinary perfect local Gram data between ranks two and three. Actual jointly measurable binary operators obey additional restrictions. [Local determinant and rounding](local-gram-rank-rounding.md)

## Fewer rows by switching the source signs

For a mixed-sign row, permute the literals and negate the entire row if necessary to give signs $+,+,-$. Send the three hubs through one five-row equality apiece to the three vectors $`a=(1,2,2)/3,\ b=(1,-2,-2)/3,\ c=(1,2,-2)/3`$. These copies again use only coordinate sign changes. Print the final row with signs $+,+,-$. Its signed pair dots are $-7/9,-1/9,-1/9$, and every legal local word has mass at least $1/18$. Copying the true input bits realizes the source loss. Conversely no extension passes when the source row fails. This replacement uses 16 rows.

When the source rows have distinct sites, a uniform independent site sign switch leaves a fraction $1/4$ of rows with three equal literal signs in expectation. Conditional expectations fix one deterministic switch per site with no larger a count. Use the 21-row replacement on these rows (first flip the polarity of an all-negative row) and the 16-row replacement on every other row. After the known switch, the per-word loss is preserved exactly with at most $69m/4$ rows and maximum occurrence $`\max(4D,7)`$. This keeps the rational vector palette, proper distinct output scopes and the common $1/27$ mass bound. The earlier literal-hub version also accepts repeated-site source rows. [Exact checker](../experiments/rank_three_gram_data_for_the_full_native_gap.py)

## Sixteen rational rows for every signing

The homogeneous row also has a three-wire realization. Use its first hub directly with vector $e$, send its second via one wire to $u=(1,2,2)/3$, and send its third via two wires to $r=(1,-2,-2)/3$ and then $v=(-3,-4,0)/5$. The final wire uses the orthogonal matrix
```math
\tfrac1{15}\begin{pmatrix}5&-2&-14\\-10&-11&-2\\-10&10&-5\end{pmatrix}.
```
It sends the template endpoints to $r,v$. Print the positive row on $e,u,v$, whose pair dots are $1/3,-3/5,-11/15$. Its six allowed words each have mass at least $1/15$. The row includes two fresh endpoints even when all three raw hubs coincide. Combining this construction with the three-wire mixed-sign construction gives **exactly $16m$ proper rows**, maximum occurrence $`\max(4D,7)`$, and mass at least $1/18$ on every passing word of every row. It accepts repeated-site source rows. It preserves the original minimum separately at every fixed assignment of the original sites, without switching their signs. In the single-hub contradiction the 16 rows use 16 sites. In the four-signing contradiction all eight public words retain loss one on 64 distinct proper rows.
