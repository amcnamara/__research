# Decoding Latin parity tables with partially known spins

Let $G$ be a finite abelian group given by its addition table, of order $D$. A hidden word has bits $a_i,b_j,c_z$ and table $T(i,j)=a_i+b_j+c_{i+j}$ over $\mathbb F_2$. The decoder receives a binary table $S$, three sets of marked indices, and the exact hidden bits on these marked sites. Suppose every **unmarked** row, column and sum diagonal contains strictly fewer than $D/8$ disagreements between $S$ and $T$. A deterministic polynomial-time algorithm lists every word meeting these conditions. There is no error restriction on a marked line itself. The procedure can check every candidate against the original forbidden corners on a clause input. Arbitrary marks or a large error on an unmarked line can lose the guarantee.

## When at least one quarter of the sum coordinates are unmarked

Let $U$ consist of the unmarked sum coordinates. For any $p+s=q+r$ in $U$, the decoder learns the exact bit $c_p+c_s+c_q+c_r$. For $i\in G$ start the rectangle at $(i,p-i)$, with row shift $q-p$ and column shift $r-p$. The four sum coordinates are $p,q,r,s$, and the four correct table entries add to the desired bit. As $i$ varies, each position traverses its entire sum diagonal. Fewer than $D/2$ rectangles contain an error by the four line bounds, regardless of repeated corners. Take a majority of the $D$ answers. This uses the [four-cell identity for the full abelian table](decoding-even-latin-clause-phases.md).

Impose these equations on variables indexed by $U$. For each realized sum $z$, one reference pair in $U^2$ with sum $z$ suffices: compare each other pair of that sum against the reference. There are $O(D^2)$ comparisons. Their homogeneous solutions are the functions $f:U\to\mathbb F_2$ such that $f(p)+f(s)$ depends only on $p+s$. They are the binary Freiman homomorphisms of order two on $U$, with a constant shift permitted.

Their dimension $r$ satisfies the explicit bound
$$
        r\le (1+D/|U|)\log_2(|U|+D).
$$
To prove this, quotient the free binary vector space on $U$ by the span of the homogeneous relation rows. Write $v_u$ for its generators; they span a space of dimension $r$. The set $B=\{(u,v_u):u\in U\}\subseteq G\times\mathbb F_2^r$ has size $|U|$, and $|B+B|\le D$ since the second coordinate of every pair sum is determined by its first. Select $r$ elements $d_i=(u_i,v_{u_i})$ whose second coordinates form a basis. For $W=B\cup(B+B)$, each translation by $d_i$ gives $|B|$ directed arcs internal to $W$, starting from $B$.

For any finite $W$ and translations with independent second coordinates, the number of such internal directed arcs is at most $|W|\log_2|W|$. Induct on the number of translations. Split on the first basis coordinate and let $w_0,w_1$ be the two part sizes. The other translations preserve these parts. The first has at most $2\min(w_0,w_1)$ crossing arcs by injectivity in each direction. This fits the induction bound since $H_2(p)\ge2\min(p,1-p)$ for binary entropy (by concavity on each half of the unit interval). Empty parts contribute zero. The bound applies even when the translations have order greater than two in $G$. Substitution gives $r|U|\le |W|\log_2|W|$ as claimed. Keeping the $G$ coordinate in $B$ matters since different generators can coincide in the quotient.

Solve the received equations by Gaussian elimination and enumerate their solutions, adjoining the known marked bits of $c$. If $|U|\ge D/4$, then $2^r\le(2D)^5$. Consider the trial with exactly the hidden $c$. If some row $i_0$ is unmarked, guess its bit and read initial column estimates $\tilde b_j=S(i_0,j)+a_{i_0}+c_{i_0+j}$. On the correct guess fewer than $D/8$ estimates are wrong. The suggestion $S(i,j)+\tilde b_j+c_{i+j}$ is then wrong in fewer than $D/4$ columns of each unmarked row $i$. A majority gives its exact bit, and marked rows use their known bits. If all rows are marked, $a$ was already known. In either case, having both $a$ and $c$ exactly, read each unmarked column by majority down that column and use the supplied bits elsewhere.

## When more than three quarters of the sum coordinates are marked

For any two unmarked rows $i,i'$, strictly more than $D/2$ columns $j$ have both $i+j$ and $i'+j$ marked, by intersection of the two translates of the marked set. On these columns compute
$$
             S(i,j)+S(i',j)+c_{i+j}+c_{i'+j}.
$$
Its majority equals $a_i+a_{i'}$ since the two unmarked rows contribute fewer than $D/4$ erroneous votes together. Relate every unmarked row to any one of them and guess its absolute bit. With no unmarked rows use the supplied row bits directly. Recover the column bits independently by the same comparison on pairs of unmarked columns and a second absolute-bit guess. There are at most four trials. On a trial with both arrays correct, recover every unmarked $c_z$ by majority over $i+j=z$, and insert the marked values. This covers the complementary case $|U|<D/4$, including $U=\varnothing$.

Rectangle reads take $O(D^3)$ group and bit operations. Dense elimination with $O(D^2)$ rows and at most $D$ columns takes $O(D^4)$ binary operations. For each solution one can recover and check a constant number of raw words in $O(D^2)$ operations, including lifting the free coordinates. Thus the conditional running time is $O(D^4+2^rD^2)$ in the dense branch, and $O(D^2)$ in the sparse branch by comparing only with anchors. At unmarked density $\theta\ge1/4$ on the sum coordinates, the exponent from enumeration is at most $3+1/\theta$, giving a uniform $O(D^7)$ bound. Bounds on $r$ and on the number of candidates hold even on an inconsistent received input; an empty affine system in the dense branch gives no candidates.

## Application to forbidden-spin sums

Suppose a satisfying word in spin notation has, at each site $i$, a forbidden-spin sum $B_i$ and a count $t_i$ of preferred-parity disagreements obeying $|B_i+w_i t_i/3|\le h$. Marking when $|B_i|>h$ certifies the bit $-\operatorname{sign}B_i$. Every unmarked site then has $t_i\le6h$. Thus any $h<D/48$ meets the line hypothesis on the preferred table itself. With marking threshold $2h$ the corresponding limit is $h<D/72$. The aggregate condition concerns the actual forbidden corners and the same satisfying word at every site. Its high-probability derivation for independently printed corners with arbitrary chosen preferred parities appears in the [planted Latin theorem](recovering-planted-latin-clause-words.md).

**Controls.** The [exact checker](../experiments/partially_pinned_latin_parities.py) enumerates binary Freiman functions on small groups, compares them with the linear-system output, and runs both decoders on hidden words with adversarial line errors. It checked 19,680 binary functions on 765 nonempty subsets of three order-eight groups and decoded 72 adversarial tables, including completely corrupted marked lines and noncyclic groups.
