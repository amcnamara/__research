# Sharp tripartite disagreement on two anticommuting Pauli clause directions

Let three devices use two common Hermitian Pauli directions $P,Q$ which anticommute. Write $`e_P,e_Q`$ for the probability of a bit mismatch when both endpoints of a uniformly chosen device pair measure the indicated direction. For arbitrary nonnegative weights,

```math
 \min_\rho \{u e_P+v e_Q\}
      = f(u,v)=\frac{u+v-\sqrt{u^2-uv+v^2}}3 .
```

The minimum is over all tripartite states, including mixed states and spectators. Every homogeneous supporting inequality in the nonnegative quadrant is attained. In particular $`e_P+e_Q\ge1/3`$. The existing polynomial-time cover rounder for a supplied locally valid ternary Pauli table now returns a word with fractional ordinary loss at most $`9\delta/8`$, where $`\delta`$ is the actual complete-question mean pair rejection. Thus $`\delta<1/12`$ suffices for a strict $3M/32$ pass. The equality statement is for the two-direction comparison. [Supplied-table hypothesis and native-word algorithm](rounding-an-almost-commuting-pauli-clause-table-without-its-state.md)

Anticommuting correlation inequalities have been used to prove monogamy relations for Bell tests. Here the target statistic is the sum of the *same-axis* disagreements on all three unordered pairs. Computing the full spectrum retains those three simultaneous comparisons. [Kurzyński et al., Physical Review Letters 106 (2011), 180402](https://arxiv.org/abs/1010.2012)

## The eight-dimensional operator

Choose a basis of the $+1$ eigenspace of $P$ and pair each basis vector with its image under $Q$. This identifies $P$ with $Z$ and $Q$ with $X$ on a qubit, tensored with identities. This reduction can be done separately on every party, including local sign conventions for either direction. The operator whose top eigenvalue determines the weighted error is

```math
      K=u\sum_{i\lt j} Z_i Z_j+v\sum_{i\lt j}X_i X_j,\qquad
      u e_P+v e_Q=(u+v)/2-\mathop{\mathrm{Tr}}\nolimits(\rho K)/6 .
```

Even and odd Hamming parity have identical four-dimensional blocks under simultaneous bit complement. In the even block single out $000$. Its diagonal entry is $3u$ and the three other diagonals are $-u$. Every off-diagonal is $v$. Vectors supported on the latter three words and summing to zero have eigenvalue $-u-v$. On $000$ and the normalized sum of the other three words the block is

```math
           \begin{pmatrix}3u&\sqrt3\,v\\[0pt]
                       \sqrt3\,v&-u+2v\end{pmatrix}.
```

The remaining eigenvalues are $`u+v\pm2\sqrt{u^2-uv+v^2}`$. The plus sign gives the largest for $`u,v\ge0`$. If $`v>0`$, amplitudes proportional to $`(3v,\lambda_{\max}-3u,\lambda_{\max}-3u,\lambda_{\max}-3u)`$ in the even block attain it. If $v=0$ use $000$. For equal positive weights the even amplitudes are $(3,1,1,1)$ and the two errors are each $1/6$. This also constructs the optimizer at an arbitrary Pauli width once the two directions are specified.

An unequal-weight certificate can split the occurrence mass of one direction among several anticommutation edges. Give nonnegative charges $`u_{ep}`$ to edge ends, with $`\sum_{e\ni p}u_{ep}\le w_p`$. Then the one-coordinate error is at least $`\sum_{e=pq} f(u_{ep},u_{eq})`$. The proof adds the two-observable inequalities. In the parent cover algorithm, matching equal charges at both ends gives $f(h,h)=h/3$. The cover's occurrence mass is at most twice the sum of these edge charges, hence at most six times the one-coordinate rejection. The parent affine word has loss at most $3/16$ of the cover mass. A disagreement in any specified test coordinate entails complete rejection, giving $`9\delta/8`$ even if the state correlates the copies. The algorithm still takes only the signed operators and printed clauses.

## A complete three-copy test inside the improved threshold

Use the parent's connected real two-qubit-square cells on separate qubits. Keep all six within-cell line contexts per cell and print 69 copies of its commuting dephasing-axis connector context, with all four wrong-parity clauses per context. Choose three all-zero product states, independently on the three tested coordinates. In one coordinate the non-diagonal sites disagree with probability $1/2$ and the diagonal sites agree. Counting the literal occurrences gives error $2/75$ on every device pair. The complete three-copy rejection is $1-(73/75)^3=32858/421875$, strictly between $`(1-1/\sqrt2)/4`$ and $1/12$. This tests the new sufficient threshold against the original full rejection. At two cells the unchanged rounder returned two failed clauses among 600. Both concealed native printers scored the very same word at two failures on 11,400 and 15,000 printed rows. At four cells it returned four failures among 1,200.

A separate sharpness fixture has five positive cyclic layers $`(A_i,B_{i+\ell},C_{i+2\ell})`$, $`\ell=0,\ldots,4`$, on a cycle of length at least five. Use the desired numbers of $P$ and $Q$ directions on the $A$ sites, and constant one on $B,C$. Every named site occurs five times and the formula is connected. The complete one-coordinate test has weights given by these ratios times $1/3$, since only the $A$ sites can disagree. Using the even-block optimizer attains the displayed minimum exactly. With independent repeats of this symmetric optimizer its complete rejection is $`1-(1-\delta_1)^h`$ on $h$ coordinates. An arbitrary repeated strategy still obeys the one-coordinate lower bound. Optimizing the repeated experiment is a separate problem.

## Three axes distinguish two central sectors

Take three mutually anticommuting Hermitian Paulis. Up to an overall sign their product times $i$ is a central Hermitian involution. In a sector of that involution choose the first two axes as standard qubit matrices. The third equals the remaining qubit Pauli times the prescribed central sign. A qubit rotation can present a sector of opposite handedness with all three standard axes negated. Consequently the only distinct three-party spectra come from three equal sectors or one sector opposite to the other two. If the center is scalar only the equal type occurs. A nonidentity central Pauli has both signs, so both types occur with the same supplied measurements. Superpositions of sectors cannot improve on the best sector because the test preserves them.

Use weights $a,b,c$ on $X,Y,Z$ and put $W=a+b+c$. The error is $`W/2-\lambda_{\max}/6`$. In the equal type the even-parity block has diagonal $(3c,-c,-c,-c)$. Its three edges out of $000$ have weight $a-b$ and the three among the other words have weight $a+b$. Thus the two-dimensional residual has eigenvalue $-W$, and the other eigenvalues are

```math
             W\pm 2\sqrt{a^2+b^2+c^2-ab-bc-ca}.
```

In the mixed type use the last party for the flipped signs. The two remaining parties can be exchanged. In the even block the antisymmetric combination of $011,101$ has eigenvalue $-W$. On $`000,110,(011+101)/\sqrt2`$ the real symmetric matrix is

```math
  \begin{pmatrix}
     -c&a-b&-\sqrt2(a-b)\\[0pt]
      a-b&3c&-\sqrt2(a+b)\\[0pt]
      -\sqrt2(a-b)&-\sqrt2(a+b)&a+b-c
  \end{pmatrix}.
```

Global bit complement gives the identical odd blocks. These formulas give the exact optimum for arbitrary nonnegative weights by taking the largest available eigenvalue. In particular for equal unit weights the equal type has top eigenvalue three, and the mixed type has five. Thus the sharp minimum of $`e_X+e_Y+e_Z`$ is one at scalar center and $2/3$ at nonscalar center. The tables $(X,Y,Z)$ and $`(X\otimes I,Y\otimes I,Z\otimes Z)`$ realize the two cases. The three separate edge inequalities alone would only force $1/2$.

The checker verified 720 integer two-axis and 1,728 three-axis characteristic polynomial values, 192 complete signed operator identities through 41 local qubits, and the actual occurrence ratios on 195 degree-five rows. It reran the supplied-table cover and its two concealed score maps on the new threshold fixture. [Exact spectra and literal scoring controls](../experiments/check_sharp_tripartite_costs_of_supplied_pauli_axes.py)
