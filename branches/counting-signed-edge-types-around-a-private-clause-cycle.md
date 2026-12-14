# Counting signed edge types around a private clause cycle

A planar source can share a linear number of independent edge differences with a private cycle of proper ternary clauses and still admit exact polynomial-time counting and exact expected-polynomial sampling of its original words. The certificate checks polynomial transfer matrices directly from the printed clauses. On explicit square grids, all horizontal differences belong to the common span, two marked differences are genuinely correlated in the full cold law, and a single integer count suffices. Both original gap promises occur at the same clause scopes. [Earlier join by explicit common parity values](marked-planar-histograms-for-omitted-clause-parities.md) · [Obstruction to universally bounding common rank](recoding-cold-xor-loss-into-planar-pieces.md)

## A check on the supplied literal decomposition

Split the rows into a retained planar core and $`k\ge3`$ private packets in a supplied cyclic order. The retained loss must have only unary and pair characters, with a planar graph after adding the common field anchor. At packet $i$ there are two endpoints of a distinct retained edge, two private state sites $`h_i,h_{i+1}`$ and $O(1)$ local private helper bits $`z_i`$. State sites are distinct around the cycle. Helpers are disjoint from all other packets and the core. Every input row is a proper ternary clause. The certificate checks these incidences, the literal coefficients of the core and planarity. The decomposition and ordering are supplied.

Let $`L_i(a,b;s,t;z)`$ count the actual failed rows in this packet at the two endpoint values $a,b$. Enumerate its bounded local truth table. Check that the polynomial matrix with entries $`\sum_z X^{L_i(a,b;s,t;z)}`$ depends on $a,b$ only through $`e_i=a\oplus b`$. Write its two possible matrices $`K_i^0,K_i^1`$. Group the edges into $q$ types with the same unordered pair of matrices and record which physical difference selects the second matrix of that type. Pairwise commutation in $`\mathbb Z[X]^{2\times2}`$ suffices. The following stronger trace test also permits noncommuting matrices.

For every pair of letters $A,B$ in the collection and every product $C$ of zero, one or two letters, check
```math
                  \mathop{\mathrm{tr}}\nolimits(CAB)=\mathop{\mathrm{tr}}\nolimits(CBA).
```
This criterion is necessary and sufficient for invariance of **all** traces under permutations of a word in the supplied alphabet, at arbitrary multiplicities. Work over $`\mathbb Q(X)`$. If the span of the identity and the generators has dimension at most two, all generators commute. Otherwise that span has dimension at least three. The span of words through length two either stays the same, and is already stable under right multiplication by all generators, or is the full four-dimensional matrix algebra. In both cases the tested $`C`$'s span the entire generated algebra. For an arbitrary adjacent swap, cyclicity reduces its trace difference to $`\mathop{\mathrm{tr}}\nolimits(C(AB-BA))`$ for a word in that algebra. Conversely each tested equality is itself a required permutation equality. A failed test gives an explicit word of length at most four. Its multiplicities need not occur in a particular supplied cycle.

Length two is necessary in this uniform criterion. For $A=((2,1),(1,1))$, $B=((1,1),(1,2))$, every test of length zero or one holds by cyclicity. The traces of $ABAB$ and $ABBA$ are 34 and 38. The positive native alphabet at all-zero marked differences in the signed obstruction below likewise requires a length-two context to detect its failure as polynomial matrices.

At a fixed core word, summing all named private bits gives $`\mathop{\mathrm{tr}}\nolimits\prod_i K_i^{e_i}`$, with the factors in cycle order and the superscript indicating the selected matrix. Thus if $`c_j`$ of the $`k_j`$ edges of type $j$ select its second matrix, its complete conditional loss polynomial is
```math
        R_{\boldsymbol c}(X)=
        \mathop{\mathrm{tr}}\nolimits\prod_{j=1}^q (A_j)^{k_j-c_j}(B_j)^{c_j}.
```
The trace includes both possible initial state values and all helper lifts. The executable evaluates polynomials at $X=2^d$ for $d$ larger than both the number of private bits and $4(h+1)$, where $h$ is the largest packet helper count. No coefficient of a full trace, a suffix, or either trace in a four-letter order test reaches $2^d$. Positive integer matrix products and binary digit extraction therefore compute these polynomials exactly. [Literal cycle compiler and conditional sampler](../experiments/counted_boundaries_on_a_private_clause_cycle.py)

For the retained part, let $`G_{\ell,\boldsymbol c}`$ count core words of native loss $`\ell`$ and those signed counts. Use the planar evaluator's original base $`D=2^{\max(1,|V|)}`$ on its triangulated spin graph, including its original free-word lifts after digit extraction. Let the existing integer degree for loss have range $`0,\ldots,d_0`$. Multiply the weight of the counted value on each edge of type $j$ by $`D^{s_j}`$, where
```math
             s_j=(d_0+1)\prod_{i\lt j}(k_i+1).
```
The ordinary nonnegative matching determinant still applies with any pins on the retained edge differences, including triangulation edges. Each base-$`D`$ coefficient counts at most the total number of compatible geometric difference words, strictly less than $D$. The exponent decodes uniquely into the old degree and $q$ count digits. The integer bit lengths and the number of decoded cells are bounded by $`\prod_j(k_j+1)\mathop{\mathrm{poly}}\nolimits(m,n)`$ for $m$ printed clauses and $n$ original variables. Determinant arithmetic, local polynomial powers and the convolution cost polynomially in that quantity. In particular the bit complexity is polynomial for every fixed number of types. [Positive planar encoding and recovery of the original variables](planar-pair-histograms-for-the-cold-clause-readout.md)

The full histogram is $`N_u=\sum_{\ell,\boldsymbol c}G_{\ell,\boldsymbol c}[X^{u-\ell}]R_{\boldsymbol c}(X)`$. This gives exact partitions at every nonnegative rational activity $`\eta`$ and under any upper loss cutoff. To draw, self-reduce on the retained spanning-tree differences using these exact pinned masses. Fill the core orientation and free core variables by the original planar reconstruction. At private loss $j$, there are exactly $`r_j=[X^j]R_{\boldsymbol c}`$ compatible private words. Choose $j$ with weights $`r_j\eta^j`$ within the remaining allowance, then choose a uniform integer from 0 through $`r_j-1`$. This random choice depends only on $`\boldsymbol c`$ and the allowance.

At the actual ordered boundary compute all suffix transfer products. Partition the indices first by the initial state, using the two diagonal coefficients at degree $j$. For each next state and helper word its interval size is the suffix coefficient at the remaining loss after subtracting the literal packet cost. Select the interval containing the index, subtract its starting position and continue. The final suffix is the identity and forces a return to the initial state. This gives a bijection at each loss level, with polynomial-time inversion by adding the skipped interval sizes. In particular, different named boundaries with the same counts admit a computable loss-preserving bijection of their private completions. Setting $`\eta=1`$ and the cutoff to the largest integer strictly below the verifier threshold gives a uniform strictly passing word whenever one exists.

## Finding a shortest swap witness

For the literal transfer alphabet, the all-multiplicities trace test has a linear implementation in the number of matrices. It returns an adjacent swap that changes a trace with the shortest possible context, or certifies that every trace depends only on letter counts. One scan computes both pairwise commutativity and the witness while retaining a constant number of field elements and indices. The arithmetic is exact over $`\mathbb Q(X)`$. The loss encoding above also works because a witness uses at most four letters, within its carry-free digit bound. For fixed local packet size the number of arithmetic operations is linear; their bit cost depends on the encoding.

For $`A=(a_{ij})`$ write $`v(A)=(a_{11}-a_{22},a_{12},a_{21})`$. Select the first two letters $A,B$ with independent vectors. If none exist, all letters lie in the span of the identity and one matrix and hence commute. Otherwise write $`(x,y,z)=v(A)\times v(B)`$. Direct multiplication gives
```math
 K=AB-BA=\begin{pmatrix}x&z\\y&-x\end{pmatrix},
 \qquad \mathop{\mathrm{tr}}\nolimits(CK)=v(C)\cdot(x,y,z).
```
The letters already scanned lie in the plane by construction, so test the remaining letters. A nonzero dot product supplies a one-letter context, which is shortest because cyclicity gives zero for the empty context. If every dot product vanishes, all vectors lie in the plane spanned by $v(A),v(B)$. The scalar triple product then vanishes for *every* choice of three letters, ruling out any length-one witness.

In the plane case, $`\mathop{\mathrm{tr}}\nolimits(ABK)=\mathop{\mathrm{tr}}\nolimits(K^2)/2=-\det K=x^2+yz`$. A nonzero value supplies the two-letter context $AB$. For zero determinant, the nonzero rank-one $K$ factors as $`u v^\top`$. Its trace is zero, so its image and kernel are the same line, spanned by $u$. For each letter $C$, the identity $`0=\mathop{\mathrm{tr}}\nolimits(CK)=v^\top C u`$ shows that $C$ preserves this line. All letters are upper triangular in the same basis. The trace of any product is the sum of the two products of corresponding diagonal entries, independent of order. This proves the certificate for arbitrary words. Its worst-case context length is distinct from the number of edge types affordable in the marked planar count.

The two-letter case occurs even for the complete alphabet of a proper native packet with one private helper. Use retained endpoints $u,v$, consecutive private bits $`h_L,h_R`$ and a helper $z$. For each $`h\in\{h_L,h_R\}`$ print $`(u\vee\neg v\vee h)`$ and $`(\neg u\vee v\vee h)`$. Together these charge one violation exactly when $`e=u\oplus v=1`$ and $h=0$. The fifth row is $`(h_L\vee h_R\vee z)`$ in type $A$ and $`(\neg h_L\vee\neg h_R\vee z)`$ in type $B$. After summing the helper, the four transfers are $`D_e A D_e,D_e B D_e`$, where
```math
 D_e=\mathop{\mathrm{diag}}\nolimits(X^e,1),\qquad
 A=\begin{pmatrix}1+X&2\\2&2\end{pmatrix},\qquad
 B=\begin{pmatrix}2&2\\2&1+X\end{pmatrix}.
```
All four are symmetric, so the trace of any one of them against the commutator of any two vanishes identically. On the all-equal retained word each $e=0$, and $`\mathop{\mathrm{tr}}\nolimits(ABAB)-\mathop{\mathrm{tr}}\nolimits(AABB)=-16(1-X)^2`$. The short tests accept for the full alphabet, while the cyclic order changes the private partition at every $`0\lt X<1`$. [Literal and shortest-witness controls](../experiments/check_short_trace_contexts.py)

## An extensive common span on the two grid promises

Use the established square grid with $`s\ge2`$ faces per side, $E=2s(s+1)$ edges and its $12E$ proper core clauses. Its native loss is $3D$ on the YES signing and $E+D$ on the NO signing, where $D$ is the total grid disagreement count. The $6E$ original private padding bits are free in both polynomials. Mark all $k=E/2$ horizontal edges in any order. They form disjoint paths, so every marked direction is independent. For each $`e_i=x_u\oplus x_v`$, use four proper XOR clauses to charge $`[z_i\ne e_i]`$. Two further proper clauses on $`(z_i,h_i,h_{i+1})`$ charge $`z_i[h_i\ne h_{i+1}]`$. Thus $m=15E$, every variable has at most 64 occurrences, the all-zero word passes every YES clause, and the NO minimum is $`E>m/16`$. The primal is connected and contains the original grid. [Literal core printer and gap accounting](planar-pair-histograms-for-the-cold-clause-readout.md)

In the residual Walsh support there is a direction $`e_i+z_i`$ from the first four clauses and a singleton $`z_i`$ from the other two. Their sum is $`e_i`$. Every residual direction projects onto the grid either as zero or as one of these edges. Consequently the common rank is **exactly $`E/2`$**. Summing the local $`z_i`$ gives
```math
 K^0=\begin{pmatrix}1+X&1+X^2\\1+X^2&1+X\end{pmatrix},\qquad
 K^1=\begin{pmatrix}1+X&2X\\2X&1+X\end{pmatrix}.
```
They commute and diagonalize in the same two vectors. With $c$ horizontal disagreements, the full private polynomial is
```math
 (2+X+X^2)^{k-c}(1+3X)^c+(X-X^2)^{k-c}(1-X)^c .
```
Here even the exact conditional private draw can be organized using counts followed by relabeling. Record the local pair $`(z_i,h_i\oplus h_{i+1})`$. Given their values its weight is a product within each of the two boundary types times the requirement of even total cycle difference. Sample these pairs in any canonical order of the types with that even-parity restriction, permute them onto the observed type classes and propagate from a fair initial $`h_0`$. Arbitrary original variable switches are also allowed by the literal certificate. Complementing a private cycle bit multiplies the adjacent circulant matrices by the two-state swap, which commutes with all of them. Switched helpers are summed before the test.

There are genuine correlations between the marked bits under the complete, unpinned law at $`\eta=2^{-256}`$. Take the horizontal edges in the same column on the top and bottom grid rows. The two summands of the displayed private factor give a positive mixture of spin-reversal-symmetric grid models. Put $a=3$ on YES and $a=1$ on NO. The vertical disagreement activity is $`\eta^a<1`$. In the first summand the horizontal activity is $`\eta^a(1+3\eta)/(2+\eta+\eta^2)<1`$, and in the second it is $`\eta^{a-1}\le1`$.

In either model take two independent spin words $`\sigma,\tau\in\{-1,1\}^V`$ and condition on $`d_v=\sigma_v\tau_v`$. The remaining $`\sigma`$ law has doubled nonnegative couplings on agreeing-$`d`$ edges and zero couplings elsewhere. Write $`\sigma_e`$ for the product of the endpoint spins. Twice the edge-product covariance is the mean of $`(1-d_e)(1-d_f)\sigma_e\sigma_f`$. At every $d$ the conditional four-spin expectation is nonnegative by expansion of each bond as a positive scalar times $`1+\lambda\sigma_i\sigma_j`$, $`\lambda\ge0`$. It is strictly positive on the positive-probability $d$ that changes sign across the column cut between the two tested edges' endpoints. The two vertical paths connecting like endpoints contribute a positive term to that expansion. On this event $`d_e=d_f=-1`$. Each mixture component is invariant under top-bottom reflection, so the between-component covariance adds a variance. The two marked disagreement indicators therefore have strictly positive covariance on both promises.

The checks enumerate every active original bit in a small signed and pinned cycle, verify the full $180$-clause histogram independently on each promise, and confirm common ranks $6,12,42$ on increasing square grids. They compare the full conditional draws to the literal native loss and test the positive covariance with rational arithmetic. [Native grid and signed controls](../experiments/check_counted_boundaries_on_a_private_clause_cycle.py)

    python3 -B experiments/check_counted_boundaries_on_a_private_clause_cycle.py

## A noncommuting affirmative example on both promises

In the same six-row packet, add the two clauses charging $`(1-z_i)h_{i+1}`$. When $`z_i=0`$ the state update now favors resetting the next bit to zero. When $`z_i=1`$ it favors copying the previous bit. Before summing the noisy XOR copy the two state matrices are
```math
 R=\begin{pmatrix}1&X\\1&X\end{pmatrix},\qquad
 S=\begin{pmatrix}1&X\\X&1\end{pmatrix}.
```
The two transfers are $R+XS$ and $XR+S$. Their commutator is $`(1-X^2)(RS-SR)\ne0`$. Both have row sum $(1+X)^2$, hence share the eigenline of the all-ones vector. In a common triangular basis their other diagonal entries are $X(1-X)$ and $1-X$. Traces are order independent, with
```math
     R_c(X)=(1+X)^{2k}+X^{k-c}(1-X)^k .
```
Local state switches preserve the shared row-sum eigenline. The literal trace test recovers these cases directly. The gate $`(1-z_i)h_{i+1}+z_i[h_i\ne h_{i+1}]`$ has nonzero Walsh directions $`h_{i+1}`$ and $`z_i+h_{i+1}`$. Together with the copy term these put each $`e_i`$ in the residual span. The common rank remains $E/2$, now on $m=16E$ clauses with minima zero and $E=m/16$. The covariance proof applies with horizontal activities $`\eta^a,\eta^{a-1}`$ in the two components. The independent literal checks include both $192$-clause histograms and every private rank on two small gauge choices. Thus noncommuting native transfers can realize both exact count compression and its failure at the decision scale.

## Losing the cycle order can lose the original SAT decision

There are two connected proper ternary formulas with the **same** retained planar rows, the same assigned type on every marked edge, the same polynomial matrix at each type and bit, and the same full marked planar histogram under any common core pins. One is YES and the other is NO with minimum loss at least $m/16$. They connect the signed packets to successive private state sites in different cyclic orders. Thus an estimator given only those summaries cannot attain additive $6m$ bits of cold log partition on both promises. This prices the information discarded in the proposed type-count method when the matrices fail the commutation test. The signed order itself remains printed and readable.

Start from the boundaries of the black unit faces of a checkerboard square grid of side $`s\ge3`$. Orient each boundary clockwise. The face boundaries share vertices and have disjoint edge sets. The resulting graph is connected, planar, has degree two or four, and has equal incoming and outgoing degrees. It contains the interior square grid. Write $`v_0,e_0`$ for its vertex and edge counts. Subdivide each directed edge into three directed edges, then put $`j\in\{0,1,2,3\}`$ more subdivision vertices on one edge so that $`k=v_0+2e_0+j-1`$ is divisible by four. The resulting graph has $k+1$ vertices and $`d=3e_0+j`$ edges. Mark the $k$ edges of a spanning tree. Their differences can independently take every binary word. On every directed edge $`u\to v`$ print the two proper clauses $`(\neg u,v,r)`$, $`(\neg u,v,\neg r)`$ with a fresh pad. Their total core loss is the number of directed $`1\to0`$ transitions. Balanced degrees make this exactly half the total disagreement count, so the core has only retained planar pair terms and its minimum is zero.

Assign the marked edges, in a fixed enumeration, alternate types $A=(0,1)$ and $B=(1,0)$. A type $T=(a,c)$ requires the left and right private states to be $a,c$. For boundary difference $`b_i`$ print a packet with exact loss
```math
 (1+b_i)\big([h_i\ne a]+[h_{i+1}\ne c]\big)
                  +[h_i=h_{i+1}=r_i=0]. \qquad (1)
```
For each of the two state sites, four proper clauses on that site and the two edge endpoints forbid each corner having the wrong state. Repeat the two of those corners having unequal endpoints. One final positive clause on the two private states and their local helper $`r_i`$ gives (1). Thus the packet uses thirteen original clauses. After summing $`r_i`$, its matrix at $`0\lt X<1`$ has cross odds $`(1+X)/2<1`$, so it has an actual private pair interaction. At $X=0$ the two type matrices have their single nonzero entry at $01$ and $10$, respectively. Their products in the two orders are different, proving noncommutation as polynomials. The residual includes a nonzero character on each $`b_i`$ from the two $`1+b_i`$ terms. Its projection to the core lies in the marked span, so this literal split has common rank $k$.

Both instances have $m=13k+2d$ clauses, $3k+d+1$ original sites, and at most 56 occurrences per variable. Indeed an old vertex has degree at most four. Each incident directed edge contributes two core occurrences and each incident marked edge contributes twelve residual occurrences. Private states have bounded incidence. Since $`3k-2d=3v_0+j-3\ge32`$, we have $`m\le16(k-2)`$. All local tables and their assignments to core edges stay fixed through the following two choices of order.

* In alternating order $`ABAB\ldots`$, take the all-zero core word. Successive state requirements agree everywhere. Setting the private states accordingly and taking all helpers one gives a perfect word.
* In grouped order $`A^{k/2}B^{k/2}`$, the right requirement of one packet conflicts with the left requirement of its successor at exactly $k-2$ private sites. Each costs at least one native failure for every core and helper word. Taking a constant core word and helpers one attains the bound. Hence this source is a proper NO instance at the original gap.

In fact on **any** ordering of these two types the minimum equals the count $c$ of adjacent equal types, including the seam. Set the core to zero and choose each conflicting private state to meet either requirement. The full cold log partition then lies between $-256c$ and $-256c+(3k+d+1)$. Thus reading one adjacency count from the printed wiring suffices for the $6m$-bit task on this entire example family.

At the registered $`\eta=2^{-256}`$ the first partition is at least one. The second is at most $`2^{3k+d+1-256(k-2)}\le2^{-13m}`$, using $`3k+d+1\le3m`$. Even the midpoint of the two log partitions misses the $6m$ tolerance on one input. The private state wiring matters for this pair even if the summary includes the entire signed core, its edge labels, and the multiplicity of each transfer matrix.

The order dependence can also be measured at two actual core words **within the grouped formula**. At a conflicting site the least possible cost is $`1+\min(b_{i-1},b_i)`$. At either transition between types it is zero. All these minima can be attained simultaneously, since the true three-private-site clause can always take $`r_i=1`$. In each type run take either alternating boundary bits or $`0^{k/4}1^{k/4}`$. Both words have $k/4$ ones of each type and both extend to the marked tree. The second word forces $k/2-2$ additional native private losses. There are $`2^{2k}`$ private fillings. The logarithms of the two conditional private partitions therefore differ by at least $`256(k/2-2)-2k>6m`$ for this family. An estimate that substitutes the private mass at one word for the other can lose the entire original tolerance on that clamped input.

For side three the printer gives 850 clauses, 56 independent marked differences, NO minimum 54, and a global cold log gap of at least 13,594 bits. The tolerance is 5,100 bits. Sides four and six give NO minima 86 and 190. A separate small cycle enumerates 16,384 literal assignments and checks 64 conditional private draws at their exact minimum. All constructions supply restricted source algorithms or counterexamples. The cold source estimator for arbitrary directly printed gap formulas remains open. [Signed printer, exact clamped masses and promise checks](../experiments/noncommuting_signed_boundary_counts.py)

    python3 -B experiments/noncommuting_signed_boundary_counts.py

## Private-word proposals that forget where the links attach

The same planar core and thirteen-clause packets give an exponential source moment obstruction among **YES instances alone**. Keep $k=4r$ and assign exactly $r$ marked tree edges of each of the four signed types $00,01,10,11$, fixing the assignment once. For any cyclic binary state word $s$ with exactly $r$ of each transition, attach the matching packet types along the cycle, breaking ties by the fixed edge enumeration. All instances now have identical retained edge labels, matrices and type-count histograms. The names of the private positions $`h_i`$ are fixed. The attachments encode $s$, and taking $h=s$, the all-zero core, and all helpers one gives a perfect old word.

Restrict to state words starting with zero and ending with one. They have $r$ zero runs and $r$ one runs, each color occupying $2r$ positions. Composing the two run-length totals independently gives
```math
 L=\binom{2r-1}{r-1}^2\ \ge\ \frac{2^k}{4(2r+1)^2}
```
different compatible centers. A private state word at Hamming distance $`d_H`$ from its center incurs at least $`2d_H`$ actual row failures, irrespective of the rest of the completion. The two incident requests agree at every state. Also $`3v_0+j-3\ge k/2`$ since $`e_0\le2v_0`$ and $`v_0\ge5`$. Consequently $`m\le31k/2`$, and a strict pass below $m/16$ requires $`d_H<31k/64`$.

Consider any list of $T$ candidate private words whose marginals depend only on the common summary. Their mutual dependence is arbitrary. A procedure may read the wiring when selecting a candidate, edit up to $k/128$ private bits, and choose the rest of the old word freely. For a uniform center among the $L$, the probability that a fixed candidate lies within $63k/128$ is at most $`4(2r+1)^2 e^{-k/8192}`$. This follows by comparing its Hamming ball with the fair binomial lower tail on the full cube. Averaging the union bound gives one printed YES wiring on which the chance of any pass is at most $`4T(2r+1)^2 e^{-k/8192}`$.

For the true cold law, fix any core word and sum all $`r_i`$. Relative to $h=s$, a state word at distance $`d_H`$ loses at least $`2d_H`$ powers of $`\eta`$. The helper factor at a link is $`1+\eta`$ for $00$ and 2 otherwise. At most $`2d_H`$ link factors change. Thus the probability of distance greater than $k/16$ is at most $`2^k(4\eta^2)^{k/16}`$ at every core and hence also unconditionally. On the same adverse wiring the edited proposal can enter that ball only from one of the previously counted enlarged candidate balls. Cauchy–Schwarz gives the full old-word reverse second moment at least
```math
 \frac{[1-2^k(4\eta^2)^{k/16}]^2}{4T(2r+1)^2 e^{-k/8192}} .
```
This is exponential for polynomial $T$ at the registered activity. A sampler that reads the cyclic attachments can recover the private center directly. The finite control prints all nine compatible eight-state centers with the specified endpoints and checks 2,304 literal private-state loss inequalities.
