# When every certified affine projection keeps both words

16 December 2026. Family 947, BIAS. The [reset test](which-reset-first-distinguishes-the-two-public-words.md) obtained a genuine cut on the prints that had blocked [injective affine exchanges](why-an-affine-symmetry-can-fix-both-public-words.md). Its maps could identify different inputs. This time we allow **arbitrary loss of rank, a fresh coordinate system at every step and any number of steps**. The qualifying sequence still cannot make its first merger on the family below. The family retains the difficulty of the full [corrected parity operation](two-public-words-with-a-local-correction-to-the-cut.md). This is a barrier to a proposed way of making the choice. An unrestricted chooser need give no such certificates.

## The method under test

Work over the binary field, using squarefree polynomials as functions on the Boolean cube. For a system $F$ write $`W_D(F)`$ for the closure of its equations under linear combinations and multiplication of lines of degree below $D$ by one variable. Clauses are given by their violation indicators. A certified map $E$ from $F$ to $G$ means that every output equation pulled back by $E$ belongs to $`W_D(F)`$. For an affine map every line of $`W_D(G)`$ then pulls back into $`W_D(F)`$. This follows by induction, expanding each affine multiplier. It holds also when pairing systems with extra equations for a branch.

One step may choose any affine maps
```math
    F \ \xrightarrow{\,E\,}\ G \ \xrightarrow{\,R\,}\ F
```
with certificates in both directions. Allow any Boolean polynomial system $G$ within the degree bound. Require only that on a reached slice given by at most $q$ affine questions, the round trip $`RE`$ be proved equal to the identity, coordinate by coordinate, using the equations of $F$ and this slice. Reach means that at least one real solution is in the slice. Questions can come from any adaptive path. The step need not certify which solution is there. There is no restriction on the computation used to choose the maps.

Continue on $G$. If $E$ has identified two distinct solutions then they differed on the list of answers for the chosen slice, since $R$ restores both on that slice. For two old words the first such step could therefore yield a short list of separating candidates, even when the restored positions include arbitrary signed copies. A fair parity on the list, conditioned to have a nonzero coefficient vector, separates above half, and pulls back affinely to the original positions.

Require at each step that its reached slice contains the current image of some original solution. This is automatic if each projection is onto the next solution set. **Claim.** On the prints below every such sequence has an injective forward composite on the original solutions. With onto projections all steps are bijections on solutions. The round trip of the entire sequence fixes the original solutions. The degree bound is per certificate and $q$ bounds each step separately. We also consider a last map with a nonlinear correction below.

## A collection of private copies

Start with any proper formula on $m$ positions. Use a contradictory proper formula $K$ on $n$ variables $Y$, satisfying
```math
 D\ge3,\qquad W_D(K)\cap P_2(Y)=\{0\},
```
where $`P_2`$ denotes functions of degree at most two. Use the [proved sparse construction](why-an-affine-symmetry-can-fix-both-public-words.md#cores-at-growing-widths) for growing $D$, or the six-variable example for $`D=3`$. The same $K$ is used throughout. In particular the following proof does not require independent cores.

A layer consists of a guard $g$, a private copy of $Y$, one gate per clause of $K$, and $p$ further bits called markers. A private variable or a marker at one implies $g$. For each clause $`(a,b,c)`$ of $K$ set $`t=g\land\neg a`$ by the three defining clauses and require $`\neg t\lor b\lor c`$. Pad short clauses by all signs of distinct spare variables. A layer has $`B+p`$ bits where $`B=1+n+|K|`$. Take
```math
    a=q(n+1),\quad r=a+q+3,\quad N=m+r(B+p).
```
Use $r$ layers. In **each** layer, assign to each signed literal $`\ell`$ on every position outside the layer a different unordered pair of that layer's markers $`u,v`$. Pairs may share one position. Require
```math
    \neg u\lor\neg v\lor\ell.
```

The positions outside include **the other layers' markers and gates**. No pair is used twice in its own layer. It is enough to take $`\binom p2\ge2(m+(r-1)(B+p))`$. For example $`p=8(m+r+B+1)`$ suffices. Thus the print is polynomial in all parameters and adds at most $`2rN`$ pair clauses. The old clauses remain. Every genuine old solution has exactly one extension, with all new bits zero, since an active guard would satisfy $K$.

We can test certificates on the following substitutions. Set a layer's guard to one, put the **same** formal variables $Y$ in each active layer, and calculate the gates. Keep the other layers zero. With the old word fixed at a solution and at most one marker raised per active layer, every violation becomes zero or one violation of $K$. This is also true if two markers rise in one layer when allowed by their literal. All positions must be affine in $Y$. In particular the two markers can have values $`(1,\ell)`$ when $`\ell`$ has the indicated affine value on the other layers. Padding contributes zero on true short clauses. Every proved line becomes a member of $`W_D(K)`$, including for any extra questions whose equations hold identically. Thus any such image of degree at most two is zero on the **entire** private cube, whether or not it satisfies the contradictory clauses.

## Keeping a span rather than just the solutions

Call the following points basic. Start at any real word. Either leave it alone, or activate one layer at any private string with at most one raised marker. Let $H$ be the affine span of all basic points. Multiple active layers with any marker choices still lie in $H$, for any fixed real old part. Add the differences obtained by activating each single layer with zero markers. Individual marker directions are differences between two basic points.

We first prove the key fact for an affine map $T$ on the original positions. Assume it is certified from the print to itself. Also assume that at a real word $y$ it fixes every substitution just described having at most one raised marker per layer and preserving $q$ specified affine answers at $y$. This latter assumption follows from a certificate of identity on the reached slice. In the induction we will have it also from earlier fixed spans.

**Then $T$ fixes $H$ pointwise.** Take a basic point $X$, allowing its single active layer to range over formal $Y$. Fix an arbitrary target position $t$ and one of its two literals $`\ell`$. Exclude from the next construction the layer containing $t$, if any, and the already active layer of $X$, if any. There remain at least $`a+q+1`$ layers.

For each remaining layer form the column of changes of the $q$ answers upon activation with zero markers. The changes are affine in $Y$, so these columns have at most $a$ scalar rows. Keep at most $a$ independent pivot columns, activate every other remaining layer and choose the pivots' switches to cancel the sum. The resulting difference $G$ preserves all answers identically. At least $`q+1`$ nonpivot layers are active.

Among these last layers, successively take a marker whose answer column increases rank, using at most one marker from any layer. Stop when no unused layer provides one. At most $q$ layers were used for pivots, leaving a layer in which **both** columns of the pair assigned to $`\ell`$ can be paid for with those pivots. Write $U$ for toggling its first marker along with the requisite pivot markers, $V$ for the second with its own compensation. Each sum of the two uses at most one marker in each pivot layer.

The substitutions
```math
       y+G,\quad y+G+U,\quad y+G+V
```
are all fixed by hypothesis. By affineness the linear part of $T$ fixes $G$ pointwise in $Y$, and fixes $U$ and $V$. None of these differences changes $t$. Write $`L=\ell(X)`$, a function of $Y$. Use four substitutions into the original print,
```math
   X+G+uU+vV,\qquad
   (u,v)\in\{(0,0),(1,0),(0,1),(1,L)\}.
```
They are legal substitutions in the sense above. The target is outside the chosen layer. The only potentially double-used marker pair is the one assigned to this very literal. No equation of the reached slice is needed at $X$.

Write $`A,B'`$ for the two chosen marker outputs at $`T(X)+G`$, and $`J=1+\ell(T(X))`$. All three functions are affine in $Y$. The output clause gives four members of $`W_D(K)`$,
```math
    AB'J,\quad (A+1)B'J,\quad A(B'+1)J,\quad (A+1)(B'+L)J .
```
One must **not** set the first cubic to zero. Adding it to the next two separately gives $`B'J=AJ=0`$ identically by the quadratic condition. The last expression is now $`LJ`$ as a function, also identically zero. Thus a true literal at $X$ stays true at its image. Testing both signs gives equality at $t$. The argument works at every private string and target, so $T$ fixes $H$.

## Composition

Write $P$ for the forward composite so far and $Q$ for the backward composite. Affine pullback preserves the certification of both maps without multiplying the degree bound. Inductively $`QP`$ fixes $H$ pointwise. Take the next step $`(E,R)`$ and pull its reached questions back through $P$. They are reached at an original solution by the slice requirement.

Apply the key fact to $`T=QREP`$. For the three required substitutions at a reached word $y$, the proof that $`RE`$ is identity pulls back through $P$. Each coordinate difference becomes an affine function of $Y$ in $`W_D(K)`$, hence vanishes everywhere. Applying $Q$ gives the old $`QP`$, which already fixes those points of $H$. This proves the hypothesis of the key fact, without asking for a polynomial certificate that the entire old composite is the identity. Thus the next round trip also fixes $H$.

This proves injectivity on the original solutions. Surjectivity of $P$ does **not** follow from a left inverse alone. For a step to continue require that its forward image comprises the next solution set, or, more generally, require the chosen slice to be reached by an image of an original solution. Ordinary projections with extensions on all remaining solutions meet the first condition. With only the second condition injectivity still follows and the conclusion about bijections is omitted. If images can be lost among spurious extra solutions, a slice containing only those extra solutions does not suffice.

## A last nonlinear retraction

After any number of these steps one can test a map of the current system to itself. Permit a different arbitrary Boolean correction at every output, provided they all read the **same** $h$ affine bits of the current input. Add those bits to the reached questions in the layer count, taking $q$ to include them. Assume the map is certified to preserve the system on every solution and is certified to fix the reached slice. It cannot identify the two images of distinct original words either.

To see this, take $T$ to be this map preceded by $P$ and followed by $Q$. Allow degree $`D=D_0\max(1,h)`$ in the core construction if the certificates all use degree $`D_0`$. Pulling a line through the nonlinear map may now cost that factor. A multiplication of a line of degree below $`D_0`$ expands into individual products by monomials of degree at most $`\max(1,h)`$, within the new bound. The subsequent affine pullback through $P$ costs no further factor.

Use the key fact just at an actual solution $X$. At $y$ the correction inputs are unchanged on the three substitutions, so the identity proof still gives affine coordinate differences there. The increments $`G,U,V`$ preserve the correction inputs also at $X$, even if their initial values at $X$ and $y$ differ. Thus the linear part alone acts on these increments. All four output computations work unchanged. This proves identity on the actual words. It gives no induction through a sequence of arbitrary nonlinear maps, since they can behave differently on the private strings in $H$.

The assumption is a property of an entire map, not of just a final bit returned by a chooser. In particular these bounds do not refute a cut of the required form.

## A different extension to projections that just delete positions

Here is a second use of the same layers. Keep the original coordinates and at each step remove a nonempty set $S$, leaving $R$. Take at most $q$ **raw** signed pins inside $S$ that some current solution satisfies. Permit nonlinear restoration. Assume the current formula represents exactly the projected solutions and satisfies the following tests, all at degree $D$.

1. Each new residual equation is derivable from the current **unpinned** equations. Retain every original clause entirely on the remaining positions or a derivation of it.
2. For two copies of the current formula satisfying the pins and equal on $R$, prove equality on $S$.
3. If an original clause on current positions becomes a binary clause on $R$ after imposing a pin, prove this binary clause from the current unpinned equations.

The third test is a necessary consequence for an overwrite that can always restore the pins and preserve $R$, with the specific additional requirement of a low-degree certificate. A literal or constant substitution that makes a touched clause a tautology already has this property. Equality of two copies follows in particular from certified equality to common functions of $R$. The tests permit carrying newly derived consequences. They need not simply forget all clauses touched. No efficiency of checking existence of arbitrary lifts is assumed.

We prove that **no step merges the original solutions**. Consider the first step in which some pin is on a private position or differs between the two original solutions. All earlier pins were common old values. Without such a step, the second test already prevents any merger. Take a pin of this kind on $t$. Choose a layer containing none of this step's pins and not containing $t$. In that layer take the pair whose literal at $t$ says the opposite of the pinned value.

Both markers must remain through this step. At every earlier step and this one, activate the chosen layer at a real word meeting the pins, comparing zero markers with a single one at either endpoint. The two substitutions differ only at that endpoint. All equations in the then current residual are original consequences by repeated application of the first test, hence their images belong to $`W_D(K)`$. The pins are preserved. If this step were the first to erase that endpoint, the two-copy proof of equality would give the constant one in $`W_D(K)`$. This is impossible. The conclusion holds even if some of the layer's private wires have already been erased.

Thus the third test requires the pair prohibition on these two surviving endpoints. For an old differing pin, activate the layer at the other solution with both markers raised. This image violates the prohibition identically. For a private pin the real value is zero. Activate its own layer too and choose an affine nonzero value $Z$ at $t$. For a guard use one, for a private coordinate use its variable, for an AND output use the complement of the designated private literal and for a marker raise just that marker in its layer. In the chosen outside layer use marker values $`(1,Z)`$. Their only joint condition holds, and the layer of $t$ has at most one marker raised. The required prohibition becomes $Z$, again impossible in $`W_D(K)`$. This finishes the proof.

## Cost, tests and escape

Every old solution lifts by inserting zeros, also giving a linear map on dummy inputs. Thus an unrestricted corrected choice on these prints gives the same type of choice on the old pair. Use the [bounded generation and screening argument](a-short-test-can-fail-on-a-complete-family-for-the-parity-choice.md#how-small-an-error-is-needed) with the private formula drawn only once. Choose the fixed screening cutoff after the polynomial enlargement and claimed advantage exponent, so the unscreened probability of a bad core is smaller than half the target excess. Rejections get ordinary fair parity. The argument works for any fixed polynomial budget $q$ in the old length. The print grows with that budget.

The [signed test](../experiments/paired_markers_protecting_an_affine_projection.py) uses degree three on the six-variable core with all twenty triple scopes. The third differences are the identity matrix. Each nonzero linear combination of violation rows retains degree three, so no first multiplication is possible. With two affine questions use 19 layers of 94 markers, 2,302 positions and 88,964 proper clauses. Two layers are excluded, the guard changes have rank 14, the two marker pivots occupy two more layers and the very last layer supplies the tested pair.

For each old pair, 0 with 7 and 0 with 6 in three-bit numbering, both reached sides and both literal signs were tested on old positions, guards, private inputs, gate outputs and markers. In each print all 192 arrays, each scoring 64 private strings against every row, gave exactly the predicted violations. Raising both markers without the literal test cost exactly the one additional violation at private strings where that literal was false.

For two chosen independent literals with nonzero product $`LJ`$, all 16,384 choices for the affine marker outputs were compared directly with the degree-three proof space. The first nonmember counts, in order of the four cubic expressions above, were 15,436, 692, 252 and 4. Thus testing just three substitutions can lose this contradiction.

A receiver can instead select the only scope supporting six signed clauses, enumerate its two local possibilities and return a position where they differ. It selected printed addresses 19 and 864 correctly. Even full parity works on the first print, while the second has even distance. This direct escape gives no guarantee on an arbitrary old formula. The barrier concerns certificates for projection and restoration, leaving unrestricted BIAS open.

```sh
python3 -B experiments/paired_markers_protecting_an_affine_projection.py
```
