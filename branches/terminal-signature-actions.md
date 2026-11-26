# Sixteen paired nuisance planes for the three-readout pencil

Let $P$ have three independent binary rows and target $e_1$. Use the four terminal Pfaffians in the following orders, according to the parity of the ordinary support $S$:
$$
  v_E=(f_\varnothing,f_{23},f_{12},f_{13}),\qquad
  v_O=(f_2,f_3,f_1,f_{123}).
$$
Write either vector as $(a,b,c,d)$, put $p=a+\omega b$, $r=c+\omega d$ and use projective direction $p/q$ with $q=r$ in even parity and $q=p+r$ in odd parity. The null vector has no direction. The target $W_0$ consists of nonzero signatures with $a=b=0$. Each projective direction gives a two-dimensional binary subspace when zero is included. [Terminal reduction and folded detectors](terminal-pfaffian-minors.md)

## TS-PAIR. An exact prefix test for each of sixteen complementary planes

Pair the even and odd spaces by complementary terminal subsets. Explicitly,
$$
  B(e,o)=a_e d_o+b_e c_o+c_e b_o+d_e a_o.
$$
Let $E_t,O_t$ be the planes for direction $t$ on the respective parities. Then $E_t^\perp=O_{\tau(t)}$, where $\tau$ fixes $0,\omega,\omega^2$ and interchanges $1,\infty$. To verify this, write the two field pairs as $(p,r)$ and $(p',r')$. With $\operatorname{Tr}(x)=x+x^2$, the pairing is $\operatorname{Tr}(p\bar r'+r\bar p')$, since $\operatorname{Tr}(x\bar y)$ is the alternating binary determinant on the coordinates of $x,y$. For finite $t$, set $p=tr$ and vary $r$; orthogonality forces $p'=\bar t r'$. Hence $p'/(p'+r')=\bar t/(1+\bar t)$. At infinity, $r=0$ forces $r'=0$, which gives odd direction one.

For **every** binary two-plane $L$ complementary to $E_0$, define $N_L$ to consist of ordinary supports with nonzero signature in $L$ for even parity or in $L^\perp$ for odd parity. There are sixteen planes since they are graphs $r=F(p)$ of binary linear maps $F:\mathbb F_4\to\mathbb F_4$. A deterministic algorithm enumerates $W_0\cup N_L$ with polynomial delay, supports arbitrary prescribed presence and absence, and tests prefix emptiness in polynomial time. In particular decision and witness extraction cost
$$
                 (1+\min_{L}|N_L|)\operatorname{poly}(n).
$$
Interleave the sixteen depth-first traversals. A projected output in $W_0$ gives a target by the original TP-BORDER linear solve. Exhaustion of any traversal without such an output proves rejection. Setup uses only a constant number of auxiliary coordinates. Terminal signatures and all multiplicities refer to the original ordinary support.

Taking the four planes $E_\omega,E_{\omega^2},E_1,E_\infty$ recovers all four nuisances $W_\omega$, $W_{\omega^2}$, $W_1^{\rm even}\cup W_\infty^{\rm odd}$, and $W_\infty^{\rm even}\cup W_1^{\rm odd}$. The latter two can already be obtained by comparing $D_0,D_1$ with the TP-FOLD apex pinned absent or present, respectively. The other twelve planes permit different strength bounds on a given input. Each nuisance plane is disjoint from the target plane away from zero in both parities. [Pinned determinant equivalence and traversal](sparse-principal-isolation.md)

### Explicit charts

A target-preserving label recoding has
$$
 p'_1=p_1+s_1p_2+s_2p_3,\qquad (p'_2,p'_3)^T=M(p_2,p_3)^T,\quad M\in\mathrm{GL}_2(2).
$$
Optionally update $A$ by $\lambda p_2\wedge p_3$. Multilinearity of the zero-coupled borders, and the rank-two Pfaffian update identity, give these signature actions, with all two-vectors written as columns:
$$
 \begin{aligned}
 E:\quad &(a',b')=(a+\lambda b,b), & (c',d')&=M\big((c,d)+b(s_2,s_1)\big),\\
 O:\quad &(a',b')=M(a,b), & (c',d')&=(c+s_1a+s_2b+\lambda d,d).
 \end{aligned}
$$
They preserve $B$ and the target. The group has 48 elements and is $\mathrm{AGL}_2(2)\times C_2\cong S_4\times C_2$. The wedge commutes with all the recodings because $\det M=1$. Faithfulness on the even signature follows by recovering $\lambda$ from $a'$, $M$ from the restriction to $E_0$, and the two coefficients $s$ from the image of $(0,1,0,0)$.

Demand transformed plane $E_\omega$, namely $r'=p'/\omega$. Its preimage is a graph $r=F(p)$ with $F(1)=M^{-1}(1/\omega)\ne0$ in binary field coordinates. Every nonzero $F(1)$ can be chosen by $M$; the free $s_1,s_2$ then realize every $F(\omega)$. This reaches precisely twelve planes and needs no wedge. The same count applies to transformed $E_{\omega^2}$. The preserved pairing gives the corresponding odd annihilator for each such plane.

For the other four, append one new ordinary vertex with label $\alpha$ and edges to the old vertices given by $\beta\cdot p_i$. Require this vertex present in all determinant queries, including the root. Write masks $1,2,4$ for the three unit labels in order. The new signature on old $S$ together with the pinned vertex satisfies
$$
 f'_U=\sum_{j\in U}\alpha_j f_{U-j}+\sum_{j\notin U}\beta_j f_{U+j}.
$$
Expansion along the new vertex gives the first sum on matching an included terminal. Matching an ordinary vertex gives a new border $\beta\cdot P$, hence the second sum, with a repeated border vanishing. The map interchanges parity. Its square is $(\alpha\cdot\beta)I$ by cancellation of distinct bit flips. It is self-adjoint in the complementary-subset pairing (the two coefficients for a given flip agree when the two subset indices are complementary after that flip). Thus it preserves $B$ between its two parity actions when $\alpha\cdot\beta=1$.

Use $\beta=2$, $\alpha=2+h$ for $h\in\{0,1\}$. In the ordered coordinates this gadget simply switches parity and sends $(a,b,c,d)$ to $(a,b,c+ha,d+hb)$. Suppose $F(1)=0$, $F(\omega)=y_0+\omega y_1$. Set $h=1+y_1$, then recode with $s_1=1+h$, $s_2=y_0$, $M=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$ and $\lambda=0$. For an old even vector, the new odd low field coordinate is $p'=(1+\omega)a+b$. The new odd high coordinate is $r'=(c+a+y_0b)+\omega(d+hb)$. New odd direction $\omega$ requires $r'=\omega p'=a+\omega b$, exactly $c=y_0b, d=y_1b$, excluding zero. The target plane is preserved individually under the parity swap. The pairing proves the required old odd nuisance is $L^\perp$. Now apply the fixed $0,\omega$ binary determinant comparison on the transformed ordinary coordinates with any auxiliary pinned present. Every original support indexes one candidate in this restriction. This proves the prefix assertion without needing a parity-restricted identity test.

### Connected separation

Take a three-vertex star with center zero and labels $(7,3,5)$, and a triangle with labels $(3,5,7)$, writing labels as bitmasks. The star rejects and the triangle accepts with one target support. For the four projective nuisances listed above the populations are $(2,4,1,1)$ and $(2,2,2,1)$ respectively. In both examples the plane $F(1)=F(\omega)=1$ has empty nuisance. All three nonzero homogeneous label types occur. Attaching $m$ disjoint length-two paths by one common old base vertex preserves this empty nuisance and multiplies all four positive lower bounds by at least $2^m$. Indeed selecting both vertices of a path forces their internal match, preserving every old signature. Selecting the distal vertex alone kills all entries. A sole selected proximal vertex must match the base, removing two ordinary vertices and giving the old signature with the base removed. Two such proximal requirements kill all entries. More generally one may attach any zero-labelled graph by edges from a single old vertex. In every term at most one crossing edge matches the base, and the parity of the chosen new set determines whether none or one must cross. All four components therefore factor as a common binary scalar times the old signature, with the base removed in the crossing case and the same ordinary parity as that old signature. This permits connected unbounded-rank-width examples by adjoining a zero-labelled graph of unbounded rank-width as an induced subgraph.

## TS-ACTION. Classification and a limit on moving a projective direction

First classify graph-independent additive changes of the ordinary adjacency. Suppose $P$ has full row rank and no coordinate is forced zero on $Px=e_1$. Let $B_0$ be a binary alternating matrix independent of the old adjacency. Replacing every $A$ by $A+B_0$ preserves all target-labelled induced-even words, in both directions, if and only if
$$
 B_0=\operatorname{offdiag}(P^TKP),\qquad K=K^T,\qquad \operatorname{diag}K=Ke_1.
$$
For necessity take $A=0$. On $Px=e_1,x_i=1$ the functional $(B_0x)_i$ must vanish. This affine set is nonempty by hypothesis. Its difference space is $\ker P\cap\ker e_i^T$, so the $i$th row has the form $w_iP+d_i e_i^T$ with $d_i=w_i e_1$. Stack these rows to get $B_0=WP+\operatorname{diag}(We_1)$. Symmetry of $WP$ gives $\operatorname{im}(WP)\subseteq\operatorname{im}(P^T)$. A right inverse of $P$ then gives $W=P^T K$, and symmetry plus full row rank give $K=K^T$. Vanishing of the ordinary diagonal yields $p_i^T(Ke_1+\operatorname{diag}K)=0$ for every column label; those labels span. Conversely, on any target word the contribution to every active coordinate is zero by that equation. If there are forced-zero coordinates, their incident edges are unrestricted for word preservation; deleting them from the word problem and using a basis for the remaining rows gives the same classification on its active ground. Deleting such coordinates may change ordinary principal support populations, so this simplification by itself does not transport an ambiguity promise. Updates chosen from the actual graph to preserve its particular solution set need not meet the universal condition.

The allowed $K$ form a four-dimensional space. The four rank-one forms $zz^T$ with $z\cdot e_1=1$ are a basis (their coordinates $K_{11},K_{12},K_{13},K_{23}$ are the evaluations of $1,z_2,z_3,z_2z_3$). These are the clique updates on the vertices meeting test $z$. The two alternating ones in the full space give zero and the $p_2\wedge p_3$ update. The fourteen nonalternating forms have **no universal action on the four terminal bits**. In fact an old zero signature can map to every possible new signature of either parity. Choose a label $v$ with $v^TKv=1$. In the new graph place two vertices with this same label as a disjoint edge, next to any desired core. In the old graph, obtained by undoing the additive update, these two have no mutual edge and their full bordered rows are identical, so all four old Pfaffians on the full support vanish. In the new graph their pair is nonsingular and elimination induces zero correction on every included terminal because the two terminal rows are identical, so the core signature remains. Every four-bit signature has an actual core in each parity by TP-BORDER's realizations. An extra invertible label recoding only permutes the possible new core signatures. If full label rank and active coordinates are required of the instance, pad the ambient ground outside the tested support with two copies of each basis label. Thus the nonalternating updates preserve actual words but cannot justify pointwise transport even of the target-support set.

For the remaining 48 charts, and indeed for any invertible paired linear actions preserving the complementary-subset pairing (allowing a swap of parity), the preimage of a fixed nuisance always has its two parity planes paired by annihilation. The same conclusion applies to any composition with the invertible pinned gadgets above. The pair $(E_1,O_1)$ violates this necessary condition because $E_1^\perp=O_\infty$. Likewise $(E_\infty,O_\infty)$ violates it. Even allowing the two roles of an unordered target-and-nuisance pair to interchange cannot fix this: inside the union of two complementary binary two-planes the only linear two-planes are the two original ones, and the two annihilator planes are forced. Hence an exact per-support fixed-comparator search for $W_0\cup W_1$ or $W_0\cup W_\infty$ is impossible in this class. This obstruction concerns exact transport, and leaves open bounds on aggregate populations, different prefix predicates and algorithms using the structure of a particular graph. The sixteen-plane algorithm applies to the actual three-readout representation, including arbitrary sizes of the original target family. An unstructured four-element-field pencil alone supplies no such terminal signatures.

The singular pinned-vertex maps do not give exact per-support subtests for these pairs either. For nonzero $(\alpha,\beta)$ with $\alpha\cdot\beta=0$, each parity map has rank two. For example this follows by the displayed three-bit subset formula on the 35 possibilities; the checker exhausts them. For the zero pair both maps vanish. A composite containing a singular map therefore has rank at most two on a parity. Every nonempty preimage of a nonzero output vector contains an affine plane of four points avoiding zero. Such a plane cannot lie in the union of two disjoint projective lines (two complementary binary two-planes with zero removed). A split of two points in each line would give their same nonzero pair sums in disjoint linear planes; a split of three and one would force the last point zero because the four points sum to zero. This also rules out a disjunction of pointwise sound subtests from these singular maps. Graph-dependent global decisions are outside the assertion.

The [checker](../experiments/terminal_signature_actions.py) exhausts all signature vectors and 48 charts, and checks all 16 explicit determinant search reductions on each parity at the signature level. It verifies the pairing for each of the 28 invertible auxiliary flips, runs 2,880 direct-Pfaffian comparisons on actual labelled supports, and realizes 448 old-null to prescribed-new-signature examples covering all fourteen nonalternating forms. It checks both connected separation examples, including three attached paths.
