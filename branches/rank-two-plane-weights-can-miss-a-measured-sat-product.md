# Rank-two plane weights can miss a measured SAT product

Family 001, December 13 UTC. [Evaluator](../experiments/rank_two_weights_of_measured_four_element_products.py) · [Components and twelve tests](../experiments/check_rank_two_weights_of_measured_four_element_products.py) · [Signed chains](../experiments/check_visible_measured_products_in_a_signed_rank_two_chain.py) · [Lean finite calculation](../lean/MeasuredAffinePlaneKernel.lean)

**Decision.** Giving each site an alternating matrix of rank at most two removes the [extra Pfaffian term](an-extra-pfaffian-term-on-two-measured-four-element-sat-products.md). The complete legal parity, including translations and repeated columns, is then polynomial-time evaluable. The admissible weights collectively span all local choices. Nevertheless, on \(2r+1\) sites there is a distribution of feasible instances with the **same observation** for which any one specialization fixed independently of the input coefficients detects a solution with probability at most \((11/12)^r\). This holds over every extension field of characteristic two.

This rules out a polynomial list of such input-independent evaluations as a universal nonzero test. For \(T\) randomized queries even with feedback of earlier parity values, follow the all-zero path after fixing the coins. The probability of ever detecting a nonzero value is at most \(T(11/12)^r\) averaged over the inputs and coins. Some fixed feasible input has at most that probability. The test model obtains only the requested scalars for selecting weights. If the reader uses the linear terms to select local coordinates, weights or intermediate minors, this argument need not apply. The obstructing family itself has a direct solution.

## The legal polynomial and its evaluation

Keep the coordinates, twenty translated field lines per site and one affine observation from the [earlier calculation](an-extra-pfaffian-term-on-two-measured-four-element-sat-products.md). Write \(S\) for the measured solutions and \(w_{iL}\) for local weights. The legal sum of box solution counts in characteristic two is
\[
 P(w)=\sum_{z\in S}\prod_i f_i(z_i), \qquad f_i(z)=\sum_{L\ni z}w_{iL}.
\]
By the earlier isolation lemma this polynomial is nonzero exactly on feasible inputs. An individual field line suffices to represent each coordinate vector of the weight space.

For each line take the two binary derivative columns of \((x,y,xy)\) on its ordinary parameter basis \(1,\omega\), where \(\omega^2=1+\omega\). Use the weighted sum of their wedges as the \(6\times6\) alternating matrix \(W_i\). The hypothesis is \(\operatorname{rank}W_i\le2\) before the linear map to the equations. Its image still has rank at most two. Any such matrix \(W\) equals a single wedge. For a nonzero entry \(W_{ab}\), take columns \(W_{:a}\) and \(W_{:b}/W_{ab}\), using the two zero columns for a zero matrix.

In a box of \(n\) lines there are \(2n\) binary parameters and \(2n+1\) equations. Expand the product of their affine satisfaction indicators and sum over all parameters. A surviving term uses every parameter, either once each with a constant or with one parameter repeated. The former sum is the determinant of the \(2n\) columns with one extra column of all ones plus the target plus the box offset. The latter is a sum over the repeated column \(u\) and unordered pairs of rows \(a,b\), weighted by \(u_au_b\), of the determinant with \(u\) replaced by the two unit columns at \(a,b\). Each injection of the remaining parameters is counted once.

For the determinant with the fixed final column use one compressed wedge per site by multilinearity. For each offset contribution expand that site's line explicitly. For each repeated parameter expand its site explicitly too, in a separate sum. All other sites in each determinant still contribute one compressed pair apiece. This is the [minor summation identity](https://arxiv.org/pdf/math/0312358#page=10) with one pair available per remaining site, or just determinant multilinearity. The direct implementation takes \(O(n^6)\) field operations. At a nonzero evaluation, try one line at a time at a site with its weight unchanged and all other local weights zero. At least one choice preserves nonzero value and the rank bound. Iterate and solve the resulting affine system to recover a verified word. The missing ingredient is a first nonzero evaluation.

## Seven possible local spaces

Extend scalars to include \(\mathbb F_4\). Split the six coordinates in order as \(a=x,b=y,c=\bar x,d=\bar y,p=xy,q=\overline{xy}\), where a bar squares an input field element. The basis change has determinant one in each pair. In this paragraph write \(ac\) and similar expressions for **matrix entries**. Direct expansion gives
\[
 ab=cd=0,\quad ap=bc=dq,\quad bp=ad=cq.
\]
Moreover
\[
 f(x,y)=(ac+bd+pq)+ bq\,x+aq\,y+dp\,\bar x+cp\,\bar y+
 bd\,x\bar x+bc\,x\bar y+ad\,\bar x y+ac\,y\bar y .
\]
For a finite slope \(y=sx+t\) the two columns after the parameter basis change are
\((1,s,0,0,t,\bar s)\) and \((0,0,1,\bar s,s,\bar t)\). For \(x=t\) they are \((0,1,0,0,t,0)\) and \((0,0,0,1,0,\bar t)\). Substitution gives the displayed formula from \(1+u\bar u\), with \(u=y+sx+t\) or \(x+t\). Linearity proves it for arbitrary weights. Thus the kernel of the bivector cannot provide additional readouts. The binary incidence, wedge and joint matrices each have rank nine.

Now factor the matrix as a wedge and regard each coordinate letter as a two-entry row. The matrix entries are their two-row minors. Each of \((a,b)\), \((c,d)\) spans at most one dimension.

* If \(ac\ne0\), normalize it to one and choose a basis with \(a=(1,0),c=(0,1)\). Then \(b=s a,d=u c\), and the identities give \(p=(t,s),q=(u,v)\). Consequently \(s^2=u,\ u^2=s\), so \(s\in\mathbb F_4\). The formula for \(f\) depends only on \(y+sx\), its conjugate and their product, with arbitrary constant term.
* If the four input rows span two dimensions but \(ac=0\), then \(a=0\) or \(c=0\). The equations \(ap=bc,\ cq=ad\) force both zero. The result depends only on \(x\).
* If their joint span is one-dimensional, only one of the two pairs can be nonzero. Otherwise the same identities force both \(p,q\) into that line. With just the first pair nonzero the result lies in the span of \(1,x,y\), and with just the second in the span of \(1,\bar x,\bar y\). Zero input rank gives a constant.

In particular even a family over a rational function field is confined to one of these seven linear spaces wherever the formulas are defined. Both affine spaces occur. For example, sum line indicators for \(x=t\) with weights \(A+Bt\) and \(y=t\) with weights \(Ct\). The resulting \(A+Bx+Cy\) has a wedge supported on row and column \(q\), hence rank at most two. Conjugate for the other affine space. Each parallel space is spanned by its four admissible lines. This distinguishes a spanning union from one dense rationally parameterized choice.

## Twelve tests at the same measured bit

Chain two-site modules. Each takes a bit \(e\), imposes two product equations with binary affine terms and outputs an affine bit \(d\). For every type \(d=1\) requires \(e=1\). Start with \(e=1\) and pass \(d\) to the next module. On a final extra site impose \(XY+(Y\mathbin{\&}2)=2+3e\) in packed binary digits with field addition by XOR, and measure the low bit of \(X\) to be one. Here \(Y\mathbin{\&}2\) keeps only its high bit. There are then exactly two terminal states \((1,1),(1,3)\), both requiring \(e=1\). The measured solution set therefore factors into the product of the \(e=d=1\) fibers and that terminal pair.

1. Ten choices select one of the two sites and one of five slopes. For a finite slope take \(X=y+sx,Y=x\), for the vertical take \(X=x,Y=y\). Use the terminal equation at that site and output the low bit of \(X\). Its quadratic part remains \(xy\) up to the binary linear term \(sx^2\). Use the equation \(xy=0\) on the other site. The fourteen active roots vanish in the weighted parity whenever the selected site's readout is in the chosen parallel space, because its two active points have identical \(X\).
2. Pack the two pairs of field inputs in an integer \(z\) with low-to-high two-bit digits \(x,y,u,v\). Pack the products \(xy,uv\) in the same order into four bits. Add the binary linear map with successive low-to-high columns \((1,3,15,10,4,4,5,1)\), and require this sum to equal \(8+e\). Output one exactly when the two bits of \(v\) agree. At \(e=0\) the active list is empty. At \(e=1\) it is \(9,11,57,59,220,223,252,255\). The nine sums of products from \((1,x,y)\) and \((1,u,v)\) all vanish in \(\mathbb F_4\). This kills the two first affine spaces together, and by conjugation also the two conjugate spaces together. In [Lean 4.19.0](../lean/MeasuredAffinePlaneKernel.lean), MeasuredAffinePlaneKernel.transfer and allNine check these lists and nine moments at trust zero with only propext.
3. Conjugate the second input pair of the preceding module and conjugate the second output equation back, preserving its \(uv\) quadratic part. This kills the two opposite affine choices.

For every fixed pair of local spaces at least one of the twelve types gives a zero factor, even allowing a scalar extension and arbitrary coefficients within those spaces. Choosing the types independently and uniformly proves the stated bound. After reading this system, one can choose an active point per module for a direct witness. To select nonzero line weights instead, enumerate the 400 local line pairs for odd active parity and the twenty terminal lines. A nonzero choice exists by isolation and the product structure. No general lower bound on constructing the measured word follows.

## Verification

The evaluator and checker at 4244e1e4 enumerate 364 decomposable images including zero among the \(4^9\) possible local images over four elements. All 49 ordered component pairs were tested against all twelve types. Twenty pairs see eleven types, sixteen see ten, nine see eight and four see nine. On the original fifty signed triples the [low-rank cut method](linear-coupling-between-recovered-quadratic-sat-factors.md) recovered all 25 words and the bad simultaneous-plane weight was rejected. On both signs and disturbed right sides, all 784 weighted evaluations matched the direct sum over roots. Omitting the offset changes 307 answers, and omitting the repeated term changes 376. On the original right sides the nonzero counts were 120 and 117 among 196 trials per sign.

The signed chain check at 62bba9e6 used a functional printer with fresh private product and XOR outputs. Both observed signs were compared against direct enumeration of every 12-bit input. The ten forced-slope examples gave 35 and 28 words per sign, the two affine tests 17 and 16, with all 696 complete assignments checked against their original triples. In one chain of all twelve types the measured backtrace used 271 names and passed all 862 signed triples. The cut solver reported width three there. The older [unobserved Schur construction](quadratic-pair-dichotomy.md) has no obligation to hit the additional bit.
