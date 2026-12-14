# Three quadratic outputs with no binary isotropic half

Let a local Boolean quadratic map on six bits have three outputs, with alternating polars $`B_1,B_2,B_3`$. A nonzero triple exterior product ensures that every target on every direct power with arbitrary binary affine couplings has odd fiber size. The top coefficient of the product of the $3t$ Boolean equation indicators uses only quadratic terms and factors over the $t$ blocks. The following example separates this existence statement from the common-isotropic-plane construction used for two outputs. Two further search algorithms avoid finding any common half. [Two-output theorem and exterior criterion](quadratic-pair-dichotomy.md)

## QT-PLANE. A conjugate pair with no binary member

Use coordinates numbered $`0,\ldots,5`$ and abbreviate $`e_i^*\wedge e_j^*`$ by $ij$. Take
```math
 B_1=01+23+45,\qquad B_2=05+14+25+34,\qquad B_3=24+25+35.
```
The only way of choosing a term of each form that covers all six indices is $01,34,25$. Thus their triple exterior product is nonzero.

Write $`K=\mathbb F_4`$ with $`\omega^2+\omega+1=0`$ and identify the six coordinates in pairs with the coefficients of $`1,\omega`$ in $K^3$. The first form is $`B_1(x,y)=\mathop{\mathrm{Tr}}\nolimits_{K/\mathbb F_2}(\bar x^T y)`$, symplectic because $`\mathop{\mathrm{Tr}}\nolimits(\bar a b)`$ is the alternating determinant in the binary basis of $K$. The other two forms are $`B_1(x,Hy)`$ and $`B_1(x,Jy)`$, with Hermitian operators on the three field coordinates, numbered 1 to 3:
```math
 H=E_{13}+E_{31}+E_{23}+E_{32},\qquad J=\omega E_{23}+\omega^2 E_{32}.
```
Their binary algebra is $`M_3(K)`$. Indeed $`J^2=E_{22}+E_{33}`$ gives $`E_{11}`$. Multiplying $H$ on the left and right by $`E_{11}`$ separately gives the two units $`E_{13},E_{31}`$, whose product in one order gives $`E_{33}`$. Now obtain $`E_{22}`$ by subtraction from the identity. The two remaining links of $H$ similarly give $`E_{23},E_{32}`$, and their products with the first links give all matrix units. Finally $`E_{22}JE_{33}=\omega E_{23}`$ yields every $`\omega`$-multiple of a unit.

Any common binary isotropic three-plane $U$ would be Lagrangian for $`B_1`$, so $`HU,JU\subseteq U^\perp=U`$. But $`M_3(K)`$ acts irreducibly on the binary restriction of $K^3$: its scalar matrices make invariant spaces $K$-linear and its matrix units move any nonzero entry to any position. This gives a contradiction. On extending scalars to $K$, its two embeddings split the binary six-space into two three-dimensional summands. The two summands are isotropic for $`B_1`$ since the extended trace-Hermitian form pairs the two embeddings, and they stay isotropic for the other forms since both operators preserve them. These are the only such planes over an algebraic closure: the generated algebra splits into two entire matrix algebras with their own central projections, and each natural three-dimensional module is simple. Frobenius interchanges the two solutions.

Mixing blocks by an arbitrary binary linear input map cannot restore this construction. An isotropic space for the individual $3t$ polars projects to a common isotropic space of dimension at most two in each block, hence has dimension at most $2t$. Each local space does contain an isotropic two-plane: for any nonzero $u$ the three polar equations on a partner $v$ have a common kernel of dimension at least three containing $u$. The direct sum attains $2t$. Thus the full direct power cannot reduce to a square $3t$-variable linear system by fixing the other coordinates of a binary affine chart. The field-extended planes by themselves give no witness satisfying binary coordinate equations.

## QT-PORT2. Replace a block by one coupled binary product

More generally fix any number $h$ of Boolean quadratic outputs on a chosen $2h$-coordinate core with nonzero top exterior product. Blocks can use different such maps. Include all self-linear terms in the local $`F_i`$, and express each other row's dependence on block $i$ by a vector $`Q_i z_i`$ of exposed linear forms, called its outgoing readouts. This factors the off-diagonal column block by binary elimination. Incoming targets $`d_i`$ for $`F_i(z_i)=d_i`$ are then known affine expressions in the other outgoing readouts. If the outgoing rank at every block is at most two, arbitrary cycles and fully dense dependencies admit deterministic polynomial-time witness construction. For $h$ fixed, all local tables have constant size. On a larger input space this applies to restrictions obtained by fixing the coordinates outside supplied or enumerated wedge cores.

For one block form the parity table
```math
 \mu_d(w)=\#\{z:F(z)=d,\ Qz=w\}\pmod 2.
```
Every row has odd weight. Its binary barycenter $`h_0=\sum_w w\mu_d(w)`$ is independent of $d$: multiplying the target indicator by one linear coordinate of $Qz$ and using at least one variable target term has degree at most $`1+2(h-1)<2h`$ in $z$. More generally, the parity of a fiber with $k$ affine pins on $Qz$ is a polynomial in $d$ of degree at most $`\lfloor k/2\rfloor`$, since each target term used removes two units of available degree in $z$. The same bound applies to the moments obtained by multiplying by $k$ linear tests.

Center the two outgoing bits by $`w=Qz+h_0`$. Now the odd entries of each row must be either the singleton zero or the three nonzero points: the row has odd weight and barycenter zero. Thus one may guarantee a real lift by imposing
```math
             [w\ne0]=g(d),\qquad g(d)=1+\mu_d(h_0).
```
Here $`\mu`$ in this display is the original, uncentered table. The two-pin degree bound makes $g$ affine. Substituting all affine $`d_i`$ gives one equation per block of the form $`w_{i1}w_{i2}`$ plus arbitrary affine terms, because $`[w_i\ne0]=w_{i1}w_{i2}+w_{i1}+w_{i2}`$. Fix the first bits successively to yield nonsingular leading pivots in the matrix on the second bits, then solve for those second bits. A rank-one or rank-zero block can simply send the fixed value $`h_0`$ and later lift at its computed target: this value has odd local parity by total parity and the barycenter identity. Pin each found outgoing value, evaluate the incoming target, and find one local witness by enumerating the constant-size block. This gives an actual solution. [Binary product pivot algorithm](product-readout.md)

## QT-PORT3. A rank test for three outgoing readouts

Allow also blocks with three outgoing bits. Center $`w=Qz+h_0`$ as above, and now use $`\mu_d`$ for the centered parity table. Define the second moment
```math
 M(d)=\sum_{w\in\mathbb F_2^3}ww^T\mu_d(w).
```
This matrix is symmetric with zero diagonal since the centered first moment is zero. Its entries are affine in $d$ by the two-pin bound. Regard an alternating matrix as a three-vector $`m=(M_{23},M_{13},M_{12})`$, so its action on $v$ is the binary cross product $`m\mathbin{\times}v`$. It suffices that the **linear variation** of $m(d)$ span a space of dimension at most two on each block's affine incoming target range. Compute this range from the coupling matrices, with overestimation by the range of independent outgoing words permitted. The test always holds at a three-readout block of incoming rank at most two. It can also hold with full incoming rank three or more.

Choose a two-plane $T$ containing the variation space, and select a nonzero $`v\in T`$ below. Restrict the outgoing values to $`U=v^\perp`$. The restricted local parity row still has odd weight because its weight is $`\sum(1+v^Tw)\mu_d(w)=1`$. Its barycenter is
```math
              b_0(d)=\sum w(1+v^Tw)\mu_d(w)=M(d)v\in U.
```
The variation of $`b_0(d)`$ lies on the one fixed line $`T^\perp`$, since both varying $m(d)$ and $v$ lie in $T$. In coordinates on $U$, write $`b=w+b_0(d)`$. The odd entries again satisfy $`[b\ne0]=g(d)`$. Here $`g(d)=1+\mu_d(b_0(d))`$. It is important that this switch is affine even though the location at which it is evaluated varies. At the fixed zero of $U$ the singleton-versus-triple pattern gives
```math
       g(d)=\mu_d(0)+(1+b_{0,1}(d))(1+b_{0,2}(d)).
```
The first term is a three-pin parity, hence affine. The second is a Boolean function of at most one varying bit because $`b_0(d)`$ ranges on an affine line, hence is affine on the incoming target range.

Choose $`v_i`$ successively so that the simultaneous affine change $`(w_i)_i\mapsto(b_i)_i`$ is invertible. Coordinates on each previously selected $`U_i`$ are held fixed. Suppose their leading linear block is nonsingular. Before restricting the next $w$ to $`U=v^\perp`$, eliminate the earlier variables and let the three current $w$ coordinates range freely. The earlier rows' dependence on this $w$ is independent of $v$, since their outgoing input is the physical three-vector $`w+h_0`$. In the new row, the resulting correction to $w$ has the form
```math
                   D_v(w)=m_{\rm lin}(G w)\mathbin{\times}v
```
for a fixed linear $G$ from the three free coordinates to the space of incoming target differences. Any direct self terms were already included in $`F_i`$. These differences lie in the range used for the variation test. Thus $`D_v`$ depends linearly on $v$, and has rank at most one for all $`v\in T`$. Its image lies in $U$. In particular $`\det(I+D_v)=1+\mathop{\mathrm{tr}}\nolimits D_v`$ is affine in $v$ on $T$ and is one at zero. At least one of the three nonzero $v$ in this binary plane therefore gives determinant one. The induced map on the quotient by $U$ is the identity, so its restriction to $U$ is invertible as well. This is exactly the next Schur pivot. At a two-bit block the recentering is the identity and the same leading step is automatic.

After these local choices the inverse coordinate change is affine. Therefore $`g_i(d_i(w(b)))`$ is affine in all the $b$ variables. Solve the same one-binary-product system as above and lift the local fibers. Testing at most three candidate pivots per three-bit block and performing binary linear solves costs polynomial time in the explicit coupling and block count. The construction does not assume an isotropic three-plane in the original six-space. When the variations span all three alternating directions the proof does not bound the switch by an affine function, even though each fixed affine slice of input targets still has the odd-fiber guarantee.

For the six-bit example of QT-PLANE, among the 1,395 possible rank-three outgoing covector spaces, 171 have variation dimension one, 792 have dimension two, and 432 have dimension three when all eight incoming targets are permitted. The dimension is basis-independent: changing readout basis transforms the centered alternating moment by congruence. Adding local affine perturbations cannot change the variations, since the coefficients involving one target bit in a second moment already need both remaining quadratic terms at maximum degree. The [checker](../experiments/quadratic_triple_planes.py) verifies these counts, enumerates all binary three-planes to check the isotropic obstruction, computes the generated 18-dimensional binary algebra, and constructs 132 dense coupled witnesses across 792 blocks, including rank-two, rank-three and mixed interfaces. It verifies each witness in the original perturbed quadratic equations.
