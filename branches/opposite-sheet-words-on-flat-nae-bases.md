# Opposite-sheet words on flat NAE bases

A two-sheet cover of a proper signed ternary NAE formula has a polynomial word conversion when every base sign word has the same loss. Any supplied lifted word gives a word with opposite signs on the two lifts of every site and no increase in native loss. A complete gap reduction attains this under the stronger promise that every perfect word must have opposite signs on every fiber. The cover projection, a canonical flat base and all incidence switches may be public. On a fixed sixteen-site base the conversion reduces the exact optimum on every double cover to a constant enumeration. On the gap reduction the base grows with the source. [Fixed template and its two covers](the-sixteen-type-template-for-three-ternary-charts.md)

## The two quadratic forms

Write $B$ for a base with $`m>0`$ rows on distinct sites. For $`s_i=\pm1`$, its failure fraction is $`1/4+Q_B(s)/(4m)`$, where $`Q_B(s)=\sum_c\sum_{i\lt j\in c} e_{ci}e_{cj}s_i s_j`$ and $e$ are literal signs. Write $B'$ for the same rows with signs $`e_{ci}\tau_{ci}`$, where $`\tau_{ci}=\pm1`$ specifies whether incidence $(c,i)$ preserves the chosen sheet numbering. Row $(c,t)$ reads site $`(i,t\tau_{ci})`$ for $`t=\pm1`$. For any lifted word put $`u_i=(s_{i,+}+s_{i,-})/2`$ and $`v_i=(s_{i,+}-s_{i,-})/2`$. The two coordinates have disjoint supports and $`u_i^2+v_i^2=1`$. Averaging over the row sheets gives the exact lifted fraction
```math
            \ell_L(s)=\tfrac14+\frac{Q_B(u)+Q_{B'}(v)}{4m}.
```
Let $o(F)$ denote the optimum failure fraction. Fill zero entries of $v$ by independent fair signs. Distinct sites within each row keep the expected odd-sector quadratic value at $`Q_{B'}(v)`$. Fix each sign to minimize its conditional mean. The result $p$ has $`\ell_{B'}(p)\le\ell_L(s)-Q_B(u)/(4m)`$, and $(p,-p)$ on the lift attains exactly $`\ell_{B'}(p)`$. Completing $u$ by the same expectation argument gives $`Q_B(u)/(4m)\ge o(B)-1/4`$. In particular
```math
 o(B)+o(B')-\tfrac14\ \le\ o(L)\ \le\ \min(o(B),o(B')).
```
Flatness means that the coefficients of all distinct pairs cancel in $`Q_B`$. This can be checked by counting pair signs. It is also necessary for constant loss by orthogonality on the Boolean cube. On a flat base $o(L)=o(B')$, and the conversion works on any supplied word in deterministic polynomial time. Changing a site's choice of sheet numbering just switches the corresponding variable in $B'$. A row renumbering complements its three signs, preserving NAE.

The additive bound is sharp even on a connected base multiset. On sites $1,2,3$ take four identical positive rows in $B$ and the four sign patterns up to reversal in $B'$. On sites $3,4,5$ reverse these choices. The same two scopes, with arbitrary independent incidence switches, realize this pair. Each of $B,B'$ has optimum $1/8$. On the lift make sites 1 and 2 sheet-invariant with opposite signs, and sites 4 and 5 opposite between sheets with opposite first-sheet signs. Every row passes whatever is done at site 3. Thus $o(L)=0$ although every purely invariant or purely opposite-sheet word loses at least $1/8$. The two repeated-scope packets serve just this sharpness example.

## A complete gap image with forced opposite sheets

Given a proper signed NAE source with rows $c$ on three distinct sites, add a fresh site $`d_c`$ to each triple and take the four ternary faces on those four sites. In $B$ give the faces the canonical flat signs, in local position order $(+,+,+)$, $(+,-,-)$, $(+,-,+)$, $(+,-,-)$ on $123,124,134,234$ respectively. On each pair its two occurrences have opposite sign products. Every base word fails exactly one of the four faces per cell. In $B'$ prescribe the signs of the original three literals and sign $+$ for $`d_c`$, restricted identically to every face. The componentwise ratio specifies the incidence switches. The lift has $8m$ rows, $2(n+m)$ sites and maximum occurrence $`3\max(D,1)`$ for source occurrence $D$. Distinct source scopes give distinct base and lifted scopes.

Let $`H=[A\mid I_m]`$, where $A$ is the signed literal matrix of the original source. For four signed bits $z$ the number of failed positive faces is $`(\sum_i z_i)^2/4`$ by their number of positive entries. Choosing $`d_c`$ opposite to the majority of the signed original triple minimizes its cell loss to exactly that original row's violation. A lifted word therefore has optimal raw loss $`2\mathop{\mathrm{OPT}}\nolimits_{\rm raw}(A)`$ and gap at least $g/4$ on a $g$-gap NO input. The conditional filling algorithm returns an original word with at most half the supplied lifted raw loss. This conversion uses the public switches and site labels.

More holds on every individual lifted word. For its ternary odd coordinates $v$, let $Z(v)$ count zero coordinates with multiplicity across the four-site cells. On completing its zeros fairly, each cell's squared signed sum has mean $`(Hv)_c^2`$ plus its number of zero entries. Consequently the exact **raw** lifted loss is
```math
                   L(s)=\tfrac12\big(\|Hv\|_2^2+Z(v)\big).
```
Every perfect word is opposite-sheet on every incident site, including each private fourth site. A word of loss $L$ can have at most $2L$ equal-sheet incidences measured on the four-site cells. In these examples the orientation of the sheets is completely prescribed up to the choice of the native signs. Uniformly finding the remaining signs below the original gap still solves gap-SAT. The size of the base is essential to that statement. [Four-class source construction](one-free-and-two-pinned-classes-of-native-clauses.md) · [Exact finite controls](../experiments/opposite_sheet_words_on_flat_nae_bases.py)
