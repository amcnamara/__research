# Witness algorithms for complementary two-bit and three-bit supports

For $t$ sites, let $`z_i\in\mathbb F_2^3`$, $`y_i\in\mathbb F_2^2`$ and $y=b+Bz$. The requirement is $`z_i\ne0`$ exactly when $`y_i=0`$. The unweighted number of solutions is always odd. For each collection of positive three-color flat tables, even with dense heterogeneous coupling, the normal-form reduction constructs such an instance and lifts every returned word. We give an unrestricted deterministic time bound, two polynomial mechanisms for high-rank matrices, and a total-search upper bound. [Normal-form equivalence](flat-normal-witnesses.md)

## NC-TAIL. Deterministic unrestricted search in polynomial space and $`O^*(1.754878^t)`$ time

Let $`U_i:\mathbb F_2^2\hookrightarrow W=\mathbb F_2^{2t}`$ insert the two output coordinates at site $i$, and let $`B_i:\mathbb F_2^3\to W`$ be the entire normal column block. A witness chooses one of the three contributions $`U_i y`$ with $`y\ne0`$, or one of the seven contributions $`B_i z`$ with $`z\ne0`$, at each site, with total sum $b$. Count equal contributions with their multiplicities.

To count completions modulo two after fixing $k$ sites, reduce $b$ by the fixed contributions. In the binary group algebra of $W$, the local contribution sum is unchanged if one allows the zero input in both alternatives. The two added terms both equal the group unit and cancel. Expand the product over the remaining sites, choosing a set $S$ at which to use the full three-dimensional normal domain and the full two-dimensional output domain elsewhere. Its contribution to the current target is one exactly when the indicated binary linear map is injective and its image contains that target. This follows because a nonempty linear fiber has $`2^{\mathrm{nullity}}`$ elements. The domain dimension is $`2(t-k)+|S|`$. Therefore only $`|S|\le2k`$ can contribute, regardless of the target. At $k=0$ only the all-output identity map contributes, giving the initial parity one directly.

Try each of the ten actual choices at the next site and continue down any prefix with odd completion count. The ten counts sum to the parent count, so such a choice always exists. At the final level the returned words give the required sum. Each parity calculation uses only subset counters, binary elimination and the current prefix. The number of elimination calls up to a constant is bounded by

```math
T_t=\sum_{k=0}^t\sum_{s=0}^{\min(2k,t-k)}{t-k\choose s}.
```

With $m=t-k$, summing first over $`k\ge\lceil s/2\rceil`$ and then over $`m\ge s`$ gives

```math
\sum_{t\ge0}T_t x^t=\frac1{(1-x)^2}\sum_{s\ge0}\left(\frac{x}{1-x}\right)^s x^{\lceil s/2\rceil}=\frac{1+x^2/(1-x)}{(1-x)^2-x^3}.
```

The smallest positive pole is simple and has strictly smaller modulus than any other pole. Indeed $`|1-x|\ge1-|x|`$ with equality at positive real $x$. Its reciprocal is the root $`\beta>1`$ of $`\beta(\beta-1)^2=1`$, approximately $1.75487767$. This gives the stated time bound up to polynomial factors in the input length. The normal reduction and the lift both cost polynomial time in the original explicit flat tables and coupling.

More generally the same search works with $h$ output bits and $h+g$ normal bits per site, for fixed positive $h,g$. The dimension test becomes $`g|S|\le hk`$. Grouping $s$ by residue modulo $h$ in the generating function yields the geometric ratio $`x^{g+h}/(1-x)^h`$. The resulting exponential base is the positive root of $`\beta^g(\beta-1)^h=1`$, with a per-site branching factor below $`2^h+2^{h+g}`$. For three-color tables of codimension at least $2+g$, the original representative construction allows $2+g$ independent transverse normal directions. Thus the improvement for larger fixed $g$ applies to that original family as well.

## NC-CHANNEL. One output coordinate may have unbounded self terms and bounded aggregate off-site rank

Choose one nonzero output functional $`\lambda_i`$ at each site and complete it to a two-bit coordinate system. In the first coordinate write

```math
\lambda_i Bz=d_i(z_i)+q_i(z),\qquad k=\dim\mathop{\mathrm{span}}\nolimits\{q_i:i\in[t]\}.
```

Here $`d_i`$ is any linear functional on the private normal triple. The independent second output coordinate has arbitrary dense couplings. Given this decomposition there is a deterministic witness algorithm in $`2^k(8t)^{k}\mathop{\mathrm{poly}}\nolimits(t,k)`$ time and polynomial space for $`k\le t`$. When all $`d_i=0`$, the exponent on $8t$ improves to $`\lfloor k/2\rfloor`$. For fixed $k$ the hypothesis itself is recognizable in polynomial time. Each site has at most $`3\cdot8`$ possible $`q_i`$ vectors from its choices of $`\lambda_i,d_i`$. Enumerate at most $k$ basis candidates from their union, then check whether every site has a candidate in the span. This adds $`(24t)^{O(k)}`$ time when the decomposition is not supplied.

**Counting with fixed first-coordinate data.** Enumerate the $2^k$ possible values of a row basis for the $`q_i`$. Record its $k$ affine equality indicators in their product $Q$. The guess turns the first bit of site $i$ into $`u_i+d_i(z_i)`$ for a known $`u_i`$. Write $`v_i(z)`$ for its second affine bit. The local binary feasibility indicator on this guessed slice is

```math
I_i=\delta_0(z_i)+(1+u_i+d_i(z_i))(1+v_i(z)).
```

For a nonzero normal this requires that both output bits be zero. For a zero normal the added one reverses that requirement. The tagged parity is the sum over $z$ of $`Q\prod I_i`$. In the expansion choose the second term at the exceptional sites $J$ and the delta at all other sites. The other normals become zero. The remaining polynomial has degree at most $`k+2|J|`$ on $`3|J|`$ bits, so its binary cube sum vanishes when $`|J|>k`$. If the $`d_i`$ are zero, its degree is at most $`k+|J|`$, giving $`|J|\le\lfloor k/2\rfloor`$. Enumerate the exceptional sets and their $`8^{|J|}`$ assignments. No expansion of the probe $Q$ into monomials is needed. At least one guess has odd tagged parity because their disjoint union is the whole odd fiber.

**Recovering a witness from an odd guess.** At a current site let $s$ be the entire affine contribution of the other normals to its second bit, including its constant, and let $`c(z_i)`$ be the private linear part. For $s=0,1$ let $`X_s`$ be the possible local $`z_i`$ satisfying the complement rule with first bit $`u_i+d_i(z_i)`$ and second bit $`s+c(z_i)`$. Both lists are nonempty and their sizes have equal parity.

When $`u_i=0`$, all possible normals lie in $`\ker d_i`$. On that space $`X_s`$ is the level set $`\delta_0(z_i)+c(z_i)=s`$. This function is nonconstant since the kernel has dimension at least two and its zero indicator has degree equal to that dimension. The two levels partition an even set. When $`u_i=1`$, zero belongs to both lists. The other possible normals lie in $`d_i(z_i)=1`$ and are partitioned between the lists according to $`s=c(z_i)`$. That affine hyperplane has size four or is empty, so the parities again agree.

In the complete bipartite graph on copies of $`X_0,X_1`$, one can choose edges so every vertex has odd degree. Connect each non-last left vertex to the last right vertex, and each non-last right vertex to the last left vertex. Add the last-to-last edge precisely when the sides are odd. Each edge $(a,b)$ gives the affine section $`z_i=a+(a+b)s`$. Their section graphs cover each valid local pair $`(s,z_i)`$ an odd number of times. Substitute such a section into the other second bits and into $Q$. All remaining second bits are still affine, the remaining first bits keep the form $`u_j+d_j(z_j)`$, and $Q$ still consists of $k$ affine tests. Thus the sum of the child parities equals the parent parity. Use the exceptional-set calculation to pick an odd child, recurse and lift. Each level tries a constant number of sections. The zero-$`d_i`$ speedup survives substitution.

**A different restriction on the same output bits.** If, for chosen $`\lambda_i`$, the local covectors $`\{\lambda_i B_{ij}:i\in[t]\}`$ span at most one dimension at every source $j$, choose a two-dimensional plane in their common kernel and restrict $`z_j`$ to that plane. Every chosen output bit now equals the known constant $`\lambda_i b_i`$. At sites with constant one set $`z_i=0`$. At the others the remaining scalar output bit must equal $`\delta_0(z_i)`$ on two free bits. This is an ordinary binary product plus affine terms. The scalar product solver constructs all remaining normals in polynomial time. This sourcewise condition can hold even when the aggregate first-coordinate rank grows with $t$. The statement uses supplied output functionals. [Scalar product pivot](singer-sat-interfaces.md)

## NC-PLANE. Matroid selection and elimination at full normal rank

For $`S\subseteq[t]`$ restrict to the two output rows and three input columns of every site of $S$. Let $`V_i`$ be the image of input triple $i$ under that restricted matrix. Suppose

```math
\dim\Big(\sum_{i\in J} V_i\Big)\ge 2|J|\quad\text{for every }J\subseteq S.
```

By the independent transversal theorem, two directions per site can be chosen with all their images independent. This follows by giving each site two copies of its three column vectors. The displayed inequalities imply Hall's vector-rank conditions for any subset of the copies. Equivalently find a full-size common independent set of the binary column matroid and the partition matroid of capacity two per triple. Both oracles and the deterministic matroid-intersection algorithm take polynomial time. [Edmonds, *Matroid Intersection*](https://www.sciencedirect.com/science/article/pii/S0167506008708173)

At each selected site constrain the normal to the affine translate of its two chosen directions by the third coordinate vector. It is then always nonzero. Set all $`y_i=0`$ on $S$. Within those rows the $`2|S|`$ plane parameters have nonsingular coefficient matrix. Solve them as an affine function of the remaining normals. Substitution yields an unrestricted canonical instance on the other sites, whose witness lifts via that affine function. In particular testing $`S=[t]`$ and passing the rank condition constructs a solution in one polynomial-time selection and linear solve for every target, with every normal nonzero. Dense full-rank strongly connected instances can meet this criterion. Recognition for an arbitrary supplied $S$ does not require enumerating its subsets.

For separation, take $`t\ge5`$ with cyclic subscripts and normals $`(a_j,b_j,c_j)`$. For the first output row use $`\sum_j a_j`$ at even $i$ and $`\sum_j b_j`$ at odd $i$. For the second use $`c_{i-1}+a_{i-2}+c_{i-2}`$, permitting arbitrary output constants. The total row rank grows at least as $t-1$, since the $c$ coefficients of the second rows alone have rank $t-1$. Every normal block has rank three. No nonempty principal subset admits the plane pivot. A singleton's second row vanishes on its own columns. At two sites at most one of their second rows reads the other because the cyclic steps 1 and 2 have no pair of opposite arcs for $`t\ge5`$. Larger subsets of size $m$ see at most $`m+2<2m`$ independent rows. NC-CHANNEL applies with $k=2$ and all $`d_i=0`$. At six sites the checker additionally tests all $3^6$ choices of output functionals and finds none satisfying the sourcewise common-kernel-plane condition.

## NC-PPA. Polynomial reduction to parity search for every graph-moment certificate

Consider the more general explicit maps certified by GM-TENSOR, with binary weights $`\mu_i`$ on the local tables and $h$ output bits per site. Finding an unrestricted witness for any affine coupling belongs to PPA, the total search class defined by finding another odd-degree endpoint of a succinct undirected graph. The following reduction supplies the actual polynomials and the local pairings. It uses the same incidence argument as the polynomial parity formulation of the Combinatorial Nullstellensatz. [Graph moments](graph-moment-certificates.md) · [Belovs, Ivanyos, Qiao, Santha and Yang](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2017.30)

On the left take assignments $x$ with every $`\mu_i(x_i)=1`$. On the right take tuples selecting one formal term from each affine equation indicator $`1+y_{i\ell}+L_{i\ell}x+d_{i\ell}`$, after combining constants and removing zero coefficients. Join an assignment to a tuple if all selected terms evaluate to one on its graph word. At an assignment, the incident tuples form a Cartesian product of the lists of true terms in the indicators. Its parity is one exactly at a solution. At a tuple the incident assignments form a Cartesian product of local lists from the explicit tables. Their parity is zero unless the selected monomial, after Boolean reduction, is the pure product of all own output bits at every site. Indeed total degree is at most $ht$, and the first site of degree below $h$, or of degree $h$ but impure when all degrees equal $h$, has zero moment. Every output bit occurs only in its own indicator, so just one tuple has odd degree. Its local lists have odd cardinalities by the certificate.

At either endpoint rank incident edges in mixed radix using its local lists. Pair consecutive ranks, leaving the final incidence unmatched exactly when the degree is odd. List sizes, products in binary, and rank and unrank operations have polynomial cost in the explicit input. Split each incidence into two half-edge vertices, joined across their shared incidence. Add the within-endpoint pairing between paired halves. The resulting graph has maximum degree two. One known leaf is the unpaired right half at the all-output tuple. Every other leaf is a left half whose assignment solves the original instance. This is a polynomial reduction to the standard PPA problem. It establishes membership and does not supply a bound on path length or a completeness reduction.

The checker verifies all 128 local section types, 96 tagged counts by exhaustive cube enumeration, 45 dense channel witnesses, 60 comparisons of matroid selection with exhaustive Hall conditions, 510 all-normal witnesses, and 64 witnesses for the six-site separating family. It also checks 1,248 residual target parities and reconstructs 168 unrestricted witnesses through seven sites. [Finite checker](../experiments/normal_channel_search.py)
