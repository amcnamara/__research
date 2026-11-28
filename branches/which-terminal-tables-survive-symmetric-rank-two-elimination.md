# Which terminal tables survive symmetric rank-two elimination?

Consider an arbitrary finite symmetric binary private pencil with visible terminal bits $x$ and additional hidden guard bits $h$. Each hidden guard has update rank at most two and each terminal has update rank at most **one**. Define $f(x)$ as the parity of all accepting hidden-guard and private-bit completions, with any efficiently evaluable right side. There is a complete test for the possible nonzero terminal tables. At any $w$ with $f(w)=1$, the values at $w$ and its Hamming neighbors through distance two determine the entire table. The ternary NAE and ternary equality tables both violate the test, even with arbitrarily many hidden guards and private equations. Removing any one of their passing patterns makes its ternary table realizable in this model.

## A characterization at a passing point

By the [symmetric rank-two face formula](symmetric-private-equations-at-ranks-two-and-three.md), summing over all $h$ gives the determinant of one symmetric binary matrix $B(x)$. Its added rows, off-diagonal blocks and lower block are constant. The original rank-one terminal updates therefore still have the form $u_i u_i^\top$ in the enlarged matrix (a zero vector gives a zero update). A zero hidden update makes the parity identically zero. If $f(w)=1$, then $B(w)$ is invertible. Put $U=[u_1\ \cdots\ u_k]$. For binary $s$ the determinant lemma gives
$$
       f(w+s)=\det\big(I+\operatorname{diag}(s)K\big),
       \qquad K=U^\top B(w)^{-1} U .
$$
The matrix $K$ is symmetric. Conversely **every** binary symmetric $K$ of order $k$ occurs here, without any hidden guards. Choose the constant matrix at $w$ to be the inverse of the invertible matrix
$$
                   \begin{pmatrix}K&I\\I&0\end{pmatrix},
$$
and take the $u_i$ to be the first $k$ coordinate vectors. Absorb the known translation by $w$ into the constant at the input origin. The determinant at $w$ is one. This constructs the exact requested completion *parity*. If one wants one completion at a passing point and none at a failing point, an allowed polynomial-time right side can supply a unit vector outside the image at each singular guard by ordinary elimination, and zero at each nonsingular guard. The identically zero table is immediate using a zero row. The characterization is a binary symmetric principal-minor test; principal minors of symmetric matrices are classical in the theory of representable delta-matroids. [Bouchet and Duchamp, representability over GF(2)](https://www.sciencedirect.com/science/article/pii/002437959190020W)

In the unique multilinear expansion $f(w+s)=\sum_S c_S s^S$, one has $c_\emptyset=1$ and $c_S=\det K[S,S]$. Thus $K_{ii}=c_{\{i\}}$ and $K_{ij}=c_{\{i,j\}}+K_{ii}K_{jj}$ for $i\ne j$, since a binary element is its own square. The one- and two-coordinate coefficients can be computed from the radius-two ball by differences. This yields a deterministic test on an explicit table: build $K$ and compare every remaining value. Given the promise of representability and a known passing point, the ball alone constructs an evaluator at arbitrary arity. For three terminals the remaining constraint is
$$
    c_{123}=d_1d_2d_3+d_1K_{23}+d_2K_{13}+d_3K_{12},
        \qquad d_i=K_{ii}.
$$
The two oriented three-cycles cancel in a symmetric binary determinant.

## Two failed signatures, and the nearest exact repair

Use $w=(0,0,1)$ in the NAE table, with $x=w+s$. Its linear coefficients are $(0,0,1)$, all its pair coefficients are one, and its cubic coefficient is zero. Hence every $K_{ij}$ for $i\ne j$ would have to be one. The displayed formula demands $c_{123}=1$. For the all-equal table use $w=(0,0,0)$. The three linear and three pair coefficients are all one and the cubic coefficient again is zero. This forces $K=I$, whose full determinant is one. Neither table is possible. Thus splitting a signed NAE clause or a three-way copy into any number of internal symmetric rank-two guard updates cannot yield the correct local completion parity while each visible port uses one rank. The proof applies to gadgets with only a specified parity of fillings, including ones whose false boundary settings have a positive even number of fillings.

For either table and any chosen passing $w$, the constructed $K$ matches all seven points through distance two. The sole discrepancy at $\bar w$ is the nonzero cubic difference. NAE and equality are closed under complement, so the discrepancy deletes that passing point. Taking $w$ opposite any desired passing point constructs an exact rank-one-port table with precisely that point removed. Shifts of the literal signs are allowed. Every nonempty binary table on at most two terminals is realizable because there is no higher-order constraint. These local replacements can be used when other tests already exclude the removed point. A construction choosing such restrictions while preserving an accepting full word on every SAT input is open. The rank-three reduction uses exactly the two incompatible ternary relations above in its clause and copy wiring. [Rank-three verifier encoding](symmetric-private-equations-at-ranks-two-and-three.md) · [Exhaustive terminal-table controls](../experiments/which_terminal_tables_survive_symmetric_rank_two_elimination.py)
