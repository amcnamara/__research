# Binary free lists under the square-basis certificate

For the positive two-fold pair-decoding certificate, arbitrary **two-letter** lists on the free sites suffice to avoid one forbidden letter on each pivot. Over a prime field the actual word can be found deterministically in $`2^{\min(r,2(s_2-r))}\mathop{\mathrm{poly}}\nolimits(m,r,\log q)`$ bit operations, where $r$ and $`s_2`$ are the linear and square ranks. In characteristic three the second exponent improves to $`\lfloor3(s_2-r)/2\rfloor`$. Unbounded ranks with small residual components are also tractable. These are parameter bounds. The general prime-field polynomial-time constructor remains open.

Even without such a constructor, a polynomial-time map from SAT with certified YES and arbitrarily spurious reduced NOs would put SAT in coNP if at most polynomially many full words on each YES fail its public deterministic decoder and at least one succeeds. For odd proper extension fields the same hypothesis already puts SAT in P. The exception allowance counts **words**, not their probability under a particular preparation. No unrestricted SAT map is supplied.

## A permanent certified by the quadratic data

Let $F$ be any finite field of order $`q\ge3`$. Remove dependent consistent rows and normalize the certified linear column basis $I$ to the identity. Let $V$ contain the remaining columns $`v_j\in F^r`$. Their symmetric outer products span every $`e_i e_i^\top`$ because the disjoint square basis spans the quadratic columns on all sites. An invertible change of linear row basis induces an invertible change on the symmetric quadratic data. Thus Gaussian elimination constructs columns $`h_j`$ of a matrix $H$ satisfying
```math
 \sum_j h_{aj}v_{ij}v_{bj}={\bf1}_{a=i=b}.
```
Consequently $`H\mathop{\mathrm{diag}}\nolimits(V^\top z)V^\top=\mathop{\mathrm{diag}}\nolimits(z)`$ as a matrix of linear polynomials in $`z_1,\dots,z_r`$. Cauchy–Binet and extraction of the squarefree monomial of degree $r$ give
```math
 \boxed{\displaystyle 1=\sum_{|S|=r}\det(H_S)\det(V_S)\mathop{\mathrm{per}}\nolimits(V_S).}
```
This proves the presence of a nonsingular free minor with **nonzero permanent in the same characteristic**. Mere nonsingularity of an arbitrary free basis is insufficient, as the two ternary columns $(1,1),(1,-1)$ have zero permanent. [The two-fold rank certificate](the-erasure-projector-and-a-decision-test-for-quantum-syndrome-search.md) · [Alon's permanent lemma as stated by DeVos](https://www.sfu.ca/~mdevos/papers/pliant.pdf)

Fix the letters on every free site outside such an $S$ arbitrarily. The forbidden pivot hyperplanes now have the form $`c_i-(V_S x)_i=0`$ for public $`c_i`$. Take the product of the $r$ affine forms. On an arbitrary grid of two distinct allowed letters at each of these $r$ sites, sum its values with alternating Boolean signs. Every monomial omitting a site cancels. Total degree at most $r$ leaves only the squarefree coefficient, equal to $`(-1)^r\mathop{\mathrm{per}}\nolimits(V_S)`$, times the product of the nonzero letter differences. At least one complete grid word therefore avoids every forbidden pivot. This also proves the assertion for any larger free lists containing pairs.

**Finding the minor.** One can obtain $S$ deterministically in $`2^r\mathop{\mathrm{poly}}\nolimits(m,r,\log q)`$ time without listing all $r$-subsets of sites. For disjoint required and erased indices $A,D$, let $C(A,D)$ be the displayed scalar sum restricted to subsets containing $A$ and avoiding $D$. For $`t=|A|\le r`$, put $`l_j(z)=v_j^\top z`$ and $`M(z)=\sum_{j\notin A\cup D}l_j(z)h_jv_j^\top`$. Then $C(A,D)$ is the coefficient of $`z_1\cdots z_r`$ in
```math
 (-1)^t\left(\prod_{j\in A}l_j(z)\right)
             \det\begin{pmatrix}M(z)&H_A\\ V_A^\top&0\end{pmatrix}.
```
Indeed the bordered determinant times $(-1)^t$ is the coefficient of $`\prod_{j\in A}u_j`$ in $`\det(M(z)+\sum_{j\in A}u_j h_jv_j^\top)`$. This follows by the Schur complement with a diagonal formal indeterminate block, or by expansion in its last rows and columns. Cauchy–Binet enforces the indicated column choices. The resulting polynomial including all $`l_j`$ factors is homogeneous of degree $r$, so its squarefree coefficient is the alternating sum over the $2^r$ zero-one inputs. Beginning at $`C(\varnothing,\varnothing)=1`$, erase each new site if the erased sum is nonzero and otherwise require it. The two child sums add to the parent. Upon requiring $r$ sites the one remaining possible term is nonzero. Evaluate the chosen binary grid and recover the actual pivots by subtraction.

## How many coordinates need the exponential search?

Set $`k=s_2-r`$. Modulo the $r$-dimensional diagonal subspace, the off-diagonal parts of $`v_jv_j^\top`$ span exactly $k$ dimensions. Pick $k$ free columns whose off-diagonal parts form a basis, let $L$ be their ordinary linear span, and write $`\pi:F^r\to F^r/L`$. For every free column $v$, subtract a combination of the selected outer products to express $`vv^\top=D_v+\sum_{j\text{ selected}}c_jv_jv_j^\top`$ with $`D_v`$ diagonal. Projecting the first factor gives, for every coordinate $i$,
```math
                  v_i\,\pi(v)=(D_v)_{ii}\,\pi(e_i).
```
A column with nonzero projection is therefore supported within a single parallel class of the nonzero projected coordinate axes. Moreover for every $i$ with $`\pi(e_i)\ne0`$, the free columns with nonzero projection in its class span $`e_i`$ inside that class. To see this, express $`e_i e_i^\top`$ by free squares, apply a linear form after $`\pi`$ on the first factor with nonzero value on $`\pi(e_i)`$, and restrict the second factor to the coordinates of the class. Every nonzero surviving column is supported there.

It follows that every singleton nonzero class supplies an actual free column parallel to its own pivot axis. If $z$ axes vanish and the other classes have sizes $`d_C`$, then $`z+\sum_C(d_C-1)\le\dim L\le k`$. The kernel contains the indicated independent relations on disjoint coordinate supports. The number $a$ of pivot axes with no parallel free partner is at most $2k$, since $`d_C\le2(d_C-1)`$ for $`d_C\ge2`$. This bound is attained on direct sums over every field of order at least five. In each two-dimensional summand take the three free columns $(1,c)$ with three distinct nonzero $c$. Vandermonde interpolation spans all three quadratic coordinates, the excess is one, and both pivot axes lack partners.

Over $`\mathbb F_3`$ a doubleton nonzero class must supply at least one parallel partner. Its coordinate plane has four projective lines. Two are the axes, one other is the kernel of $`\pi`$ on that plane, and only one further line remains. Without either axis, the free columns with nonzero projection could not span the plane as proved above. Doubletons therefore cost at most one missing axis. Classes of size at least three satisfy $`d_C\le3(d_C-1)/2`$, so $`a\le\lfloor3k/2\rfloor`$ in this field.

Reserve one distinct free partner for each repairable axis. Project to the remaining $a$ axes, where the discarded partner columns vanish and free squares still span all projected pivot squares. Run the determinant search there. Each reserved free pair now permits at least one choice making its own pivot allowed. In implementation one may repeat the removal on newly exposed single-coordinate partners and assign these partners in reverse order. The still unpaired rows split into independent groups whenever no surviving free column meets two groups. Running the coefficient test per group replaces the exponential parameter by the largest remaining group size. None of these steps requires that the original downstream decoder read locally.

## Polynomially many erroneous solutions on YES

Suppose a polynomial-time reduction supplies an explicit matrix, target, excluded letter per site and deterministic public old-word decoder. On every YES suppose that the two-fold rank certificate holds, the target is consistent, at least one full solution decodes to an old passing word and at most $`E=\mathop{\mathrm{poly}}\nolimits(|x|)`$ full solutions fail the old verifier, with a known bound. The reduced data on NO are unrestricted. The old verifier must reject every word on the original NO. This includes the original proper-ternary gap at the strict threshold $3s/32$. Write $m$ for the number of columns and $`\omega=q-1`$. Rank certification implies $`m\ge2r`$.

The number $N$ of full solutions satisfies
```math
                        N\ \ge\ L_0=\omega^{m-r}/2^r.
```
There are $`\omega^{m-2r}`$ unrestricted settings outside $`I\cup S`$. For each, every grid of two allowed letters at each site of $S$ contains a successful choice. Count incidences with those grids. Each feasible free word on $S$ lies in $`(\omega-1)^r`$ grids, and there are $`\binom{\omega}{2}^r`$ grids. This gives the bound. Over $`\mathbb F_3`$ it is attained for arbitrary $m=2r+d$ by $`B=[I\ I\ 0]`$, zero exclusions and all target values one. Each basis pair then has one legal assignment and the $d$ extra signs are free.

A verifier for **original NO** first accepts immediately on inconsistency or failure of the polynomial-time rank test, both excluded on YES. If $`L_0>E`$, it guesses $E+1$ distinct full solutions and checks their field equations, exclusions and failed old verifications. The count guarantees such a certificate on every remaining NO. It is impossible on YES. When $`L_0\le E`$ proceed deterministically as follows.

* For $`\omega\ge3`$, $`\omega\le(\omega/2)^3`$. Writing $d=m-2r$, we get $`\omega^m\le L_0^6\le E^6`$. Enumerate all allowed words and run the old verifier on every solution.
* For $`\omega=2`$, $`2^d=L_0\le E`$ and $`k=s_2-r\le d`$. Reserve the original pure partners. There are only $d+a$ free sites outside those partners. Enumerate their at most $`2^{d+a}\le E^{5/2}`$ settings. Check the $a$ residual pivots. The remaining true partner pairs independently have one or two legal completions each, enumerable with polynomial delay. Stop on a passing word or after $E+1$ distinct failed full words, or exhaust the fiber. This determines the original promise even if the entire fiber has fewer than $E+1$ elements.

The original language is consequently in coNP. For a reduction from SAT this would give $`\mathrm{NP}=\mathrm{coNP}`$. The ordinary total-search argument with no erroneous solutions goes back to the general TFNP barrier. The small-fiber branch above is needed to justify permitting exceptions on arbitrary feasible NO outputs. It does not assume an oracle for counting the solutions. [Megiddo and Papadimitriou, *On total functions, existence theorems and computational complexity*](https://theory.stanford.edu/~megiddo/pdf/papadimX.pdf)

Over a proper extension of odd characteristic, the conclusion improves to a deterministic polynomial-time decision. The previous construction explicitly indexes $`C=[(p-1)(q/p-1)]^r\omega^{m-2r}`$ distinct solutions on two ordinary disjoint bases. Try $E+1$ indices if $`C>E`$. Otherwise $`(p-1)(q/p-1)\ge\sqrt q`$ since both subfield and quotient sizes are at least three. Hence $`\omega^m\le C^4\le E^4`$ and exhaustive verification is polynomial. This removes the zero-exception condition on that field family. Fractional or distributional decoder success can leave exponentially many erroneous solutions, and no unrestricted complexity conclusion follows here. [Extension-field construction](full-support-syndrome-words-on-subfield-lines.md)

## Replays

The checker compares 1,132 constrained bordered sums to direct independent determinant/permanent sums and tests 429 diagonal polynomial values. It covers 1,243 arbitrary two-letter list/target fixtures, 9,944 literal binary words, 5,464 square-certified projective sets, and eight sharp direct-sum ranks. The constructor returns words on connected support at rank 52 with 48 initially unpaired axes and on a separate 31-step projected triangular flag. It reconstructs 1,468 complete ternary solutions on the tests of the two exception branches, and the lower count is attained on 25 fixtures.

On the originally fine-certified shuffled and rescaled 56-column ternary matrix the search reads the physical columns, recovers its own full word and verifies all 4,450 proper source clauses and 391,600 literal native rows. A separate old SAT reader on the same feasible data for its finite YES and NO cases checks 60 exception decisions and 129,360 further literal rows. The numerical threshold for the general signed certificate concerns positive recovery by the pair decoder. Neither a large number of free columns nor arbitrary homogeneous zero-sum search alone supplies this hypothesis. [Prime-field constructors](../experiments/binary_free_lists_from_a_square_basis.py) · [Literal and algebraic replay](../experiments/check_binary_free_lists_from_a_square_basis.py) · [Zero-target versus targeted subset sum, Kothari, O'Donnell and Wu, §5](https://arxiv.org/html/2510.07515v3)
