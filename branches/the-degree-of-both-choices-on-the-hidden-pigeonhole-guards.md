# The degree of both choices on the hidden pigeonhole guards

The [public matching reader](../experiments/matching_the_affine_syndromes_of_hidden_choice_blocks.py) makes an integer capacity comparison on the [printed choice problem](../experiments/choosing_a_parity_branch_on_mixed_pigeonhole_guards.py) at `d56cef8de`. Here is a degree comparison on those very files. With $k$ holes the wrong pin needs binary polynomial calculus degree $`\Theta(k)`$ to refute. On the good pin a particular forced **linear** equation still needs $`\Theta(k)`$, even though the reader can give a witness. The open parent has the same cost for fixing the pin. All three have last fall degree and solving degree $`\Theta(k)`$ under the conventions below. These orders persist through the signed gates, the [fixed polar construction](what-a-hidden-quadratic-map-tells-us-about-a-witness.md#a-paired-proof-test) and invertible affine changes of variables including the free bits.

This prices the algebraic inference on the input equations. The comparison grants the reader's acquisition and menu alignment on its recognized inputs. It gives no time lower bound for general witness search and uses no complexity class equality.

## Source and decision

Use `holes(k,pin,copies=1)`. On $k$ holes indexed from zero there are $`k+1`$ labels. All rows vanish over the binary field. The core rows for the unpinned problem are

```math
\begin{aligned}
x_{ij}\sum_{r=i+1}^k x_{rj}&=0 &&(0\le i,j\lt k),\\[0pt]
1+\sum_{j=0}^{k-1}x_{ij}&=0 &&(0\le i\lt k),\\[0pt]
z+\sum_{j=0}^{k-1}x_{kj}&=0 .
\end{aligned}
```

At most one choice occurs in each hole. With two or more, the second highest chosen index violates its guard. Each of the first $k$ labels must occur an odd number of times. This uses every hole exactly once, in any permutation, leaving $`x_{kj}=z=0`$ for every $j$. Attach either $z$ or $`1+z`$ as one more row for the two trials.

In the signed run the physical sign varies the polarity of a mixed primary. The trial is a row mixed **before** printing. The reader gets the clauses, recovers products and parity consequences, splits the local rows before imposing the global affine constraints, and finds the local choice vertices. Translating and aligning the local syndrome menus identifies ordinary labels whose parity is odd. Each needed label needs a different hole. Conversely assigning one occurrence per such label and leaving the other holes empty realizes the target. On the wrong trial the Hall test asks for $`k+1`$ distinct holes. On the good trial the reader verifies a word.

The local exclusions and linear changes can be derived cheaply as shown below. It is the conversion from aligned binary parities to **integer** demand and capacity that supplies a contradiction here. Even with the alignment given for free, bounded-degree binary derivations from these rows cannot give that conclusion. Low degree in fresh variables describing how to *find* a chart would be a different calculation.

## Which degree

Use formal polynomial calculus with each $`u^2+u`$ included, linear combinations and multiplication by a variable. Charge total degree before reducing powers. Any row whose degree has fallen can be multiplied again. The resulting space at cap $d$ is $`V_{\mathcal F,d}`$ of [Huang, Kosters, Yang and Yeo, v2, Section 2](https://arxiv.org/pdf/1505.02532v2#page=4). Multiplication by a polynomial within the degree budget expands into successive single-variable products and additions. Last fall degree is the least $D$ such that every ideal member $f$ is derivable at cap $`\max(D,\deg f)`$. Boolean field equations identify this ideal with all polynomials vanishing on the common Boolean points. Indeed, squarefree reduction identifies the ambient quotient with functions on the cube, where the indicator of each excluded point is a multiple of a violated equation.

I checked dynamic PC, graph FPHP, mutant Macaulay matrices, last fall and solving degree against the [earlier pin transfer](the-degree-of-a-false-pin-after-the-fixed-prime-thirteen-compiler.md) and the computational algebra definitions. [Caminata and Gorla, v2, Theorem 3.1](https://arxiv.org/pdf/2112.05579v2#page=11), [published version](https://doi.org/10.1016/j.jsc.2022.05.001), give the maximum of last fall degree and largest reduced Gröbner basis degree for their solving degree with degree-compatible order. This is the convention here, including reuse of new low rows. A one-pass Macaulay certificate or a first fall can give different information. [Salizzoni, v1, Theorem 1.1](https://arxiv.org/pdf/2304.13485v1) bounds solving degree given a degree of regularity hypothesis. The issue here is a lower bound and an upper bound in the number of holes, even when the encoding has many more variables. I use the ideal directly. The [existing comparisons](what-a-hidden-quadratic-map-tells-us-about-a-witness.md#a-literature-comparison-before-a-new-algorithm) on hidden systems also apply. No product decomposition algorithm or means of finding the hidden affine substitution is required to transport a proof.

Reducing all lines to multilinear representatives maps a formal proof to a proof in the Boolean quotient. In the other direction a quotient proof at cap $d$ can be simulated at cap $`d+1`$ above input degree by forming each product then reducing powers with Boolean equations. For a formal product the current nonzero parent already has degree below the cap. In all these comparisons the current row, including its cancellations, is the one reused.

## Hard restrictions on both trials

Use [Mikša and Nordström, JACM 71, article 37, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38), the journal form of the graph functional pigeonhole degree lower bound. For left degree at most $b$ and $`(s,\delta)`$ boundary expansion the degree required exceeds $`\delta s/(2b)`$. We only transfer degree. A substitution could greatly change the number of monomials.

For completeness, on $h$ holes take either $`h+1`$ or $`h+2`$ pigeons, each independently choosing three distinct neighbors. If a set of $t$ pigeons has fewer than $`t/2`$ unique neighbors, its neighborhood has size at most $`a=\lfloor 7t/4\rfloor`$, by counting incidences. For $`t\le c h`$ the union bound at that size is at most

```math
\binom{h+2}{t}\binom{h}{a}(a/h)^{3t}
\le \left[C(t/h)^{1/4}\right]^t .
```

Use the usual binomial upper bound and monotonicity of $`(eh/a)^a`$ up to $h$. Choose absolute $c$ small enough that the bracket is at most one half. The sum tends to zero by splitting at $`\sqrt h`$. This supplies graphs for all large $h$, with $`s=\lfloor ch\rfloor`$ and $`\delta=1/2`$. Existence suffices for a lower bound on the complete family.

On the wrong trial restrict nonedges to zero on the first graph with $`h=k`$ and set $`z=1`$. Guards become sums of products of two distinct pigeons occupying a hole, each a forbidden pair. For the three neighbors of a pigeon, the graph axiom $`(1+a)(1+b)(1+c)`$ together with that pigeon's functionality pairs gives $`1+a+b+c`$ by canceling pair and triple terms at degree three. All rows after restriction are available at degree at most three. Any derivation of $1$ therefore refutes the graph at the same cap or three, whichever is larger. The same restriction sends the parent target $z$ to $1$.

On the good trial target $`x_{k0}`$ and set $`z=0`$. Force the final label into **two** distinct holes, zero and one, with no other occupant there, and set all its remaining bits to zero. Its parity holds. On the remaining $`h=k-2`$ holes restrict the first $k$ labels to the second graph. Again every row is available at degree three and the target is $1$. This is a restriction of a hypothetical derivation, so the restricted instance may be empty. The original instance has $`k!`$ points. Each target is in its respective ideal and each needs degree linear in $k$.

## Upper bound for every ideal member

For a hole derive all pairs $`x_{ij}x_{sj}`$ with $`s\gt i`$ by descending $i$. Multiply the guard by $`x_{sj}`$, reduce the square and cancel each remaining triple by a later pair times $`x_{ij}`$. This costs degree three. Substitute the last parity for $z$, reduce powers, and remove all pairs. Any monomial of degree $d$ reduces at cap $`\max(3,d)`$ to a combination with at most one variable per hole. Use a derived pair only after it has fallen to degree two.

Each local choice has a linear indicator, the corresponding bit or $`1+\sum_i x_{ij}`$ for the empty choice. Products of one indicator per hole form an evaluation basis for the reduced space. They are point indicators there and their number equals the number of reduced monomials. Expand a vanishing polynomial in this basis. Every term remaining violates an affine row after eliminating $z$, including its pin if present. Multiply that row by the corresponding product of indicators and reduce. This derives the indicator itself at cap $`\max(3,k+1)`$. Hence all ideal members satisfy this last fall bound. All monomials of degree $`k+1`$ reduce to degree at most $k$, so a degree-compatible reduced basis has degree at most $`k+1`$ as well.

## Transporting through the actual gates

An invertible affine substitution preserves formal caps above the input degree. Multiply a current row of degree at most $`d-1`$ by an affine form by expanding into separate products. A transformed Boolean axiom is a sum of Boolean axioms. Reducing a transformed quadratic costs at most two in either direction. Replacing rows by generators of the same linear span is also reversible at the input cap. This is the affine and span comparison of Huang and coauthors, Proposition 2.3. Full affine elimination is harmless for the lower bound too. In coordinates adapted to the consistent linear subsystem, substitute its fixed bits. A proof on the smaller system lifts back by deriving the restricted inputs with the linear pins at the input degree. The restricted affine target differs from the original by the same pins. This says nothing about whether a particular chart finder succeeds after the elimination.

Take the actual [signed writer](../experiments/testing_public_signed_triples_without_a_complete_border.py) with an invertible input mixing and row additions. Its bounded random basis preparation can decline. The degree result applies to each completed print. A growing family does not require assuming that every seed works. For $`k\ge7`$ take a sum of seven guards on distinct holes of polar rank two each. Its rank is fourteen. Include it in a basis, then add it to any other member of rank below eight. The new rank is at least seven, hence at least eight by alternation, so at least four quadratic monomials occur. This supplies the writer's required basis before routing. There are $`O(k^2)`$ rows of $`O(k^4)`$ terms each, giving $`O(k^6)`$ signed names and clauses.

Interpret each signed clause by the product indicating its forbidden corner. Undoing signs is affine. Seven forbidden pad patterns leave three zero pads. For each pad sum the four excluded patterns with that bit one to derive that pad. Thus a padded binary row can be shortened at cost three. For a signed product $`w=AB`$ the three shortened equations are

```math
(1+w)AB,\qquad w(1+A),\qquad w(1+B).
```

Add the first two and $A$ times the third to obtain $`w+AB`$. For each XOR triple the four forbidden products sum to its affine parity equation. This can also be seen by evaluation since both sides are squarefree. The gates only multiply signed **primary** bits. The long XOR chains have private prefix wires, each defined from earlier terms, with one final parity check per independent input equation. Thus linear combinations give every private wire as a polynomial of degree at most two in the core variables, and recover the core row span, at cap three. All private values are forced.

For the other direction substitute those primary polynomials in a signed proof. Pads and product equations reduce to zero at degree at most six with Boolean axioms. For an XOR corner let $f,g,h$ indicate agreement with the three forbidden values. Their sum is exactly the violated-parity indicator, now a defining zero or a row of the core span modulo Boolean reduction. Derive the corner by

```math
fgh=fg(f+g+h)\pmod{u^2+u\text{ for all }u}.
```

The two multiplications and reductions cost at most six. Field equations of the new names reduce at degree at most four. Every formal proof at cap $d$ now maps to one at cap $`\max(6,2d)`$. For a product step the parent has image degree at most $`2(d-1)`$, even when that parent was obtained after a previous drop. This shows why charging the long chain as a sequence of new nonlinear powers would misprice this print.

The [Lean check](../lean/QuadraticGuardSubstitution.lean) works with functions on the entire Boolean cube. It gives a reusable $`\max(6,2d+2)`$ transport bound when even a parent at cap $d$ may be multiplied subject to the reduced result meeting the cap. It assumes the input simulations. It checks the parity corner separately. The graph restriction, writer analysis, formal degree, interpolation and Gröbner basis argument here are written proofs.

## A fixed polar matrix and genuinely free coordinates

Wrap the signed file in the displayed construction at `720076cd9`. With $N$ signed names write $`p=\binom N2`$ and $`t=\binom N3`$. The outer system has $`3+N+p+9t`$ names and $`2+N+2p+10t`$ nonfield equations. The anchors satisfy $`ab+1=ar=0`$, forcing $`a=b=1`$ and $`r=0`$. The pair and triple monomials are defined, and $r$ times every signed, pair and triple name vanishes. Each activation uses $`r w_C+\alpha_C L_C`$ where $`L_C`$ linearizes the relevant forbidden corner and $`\alpha_C`$ is its inclusion bit. Every $`w_C`$ is completely free. The counts are polynomial in $k$.

Use the [displayed comparison](what-a-hidden-quadratic-map-tells-us-about-a-witness.md#a-paired-proof-test) as given. Substitution of the monomials, anchors and zero slack carries a formal proof at degree $d$ to cap $`3d`$ on the signed file. Conversely the signed equations are derivable at degree three. This works for the three targets because they use only the core primaries in an affine chart. The affine transport above covers a subsequent invertible mixing of all names and a change of row basis. Thus the wrong refutation, the good forced bit and the parent pin each retain their linear lower bound. Unrestricted nonlinear extensions would need a new accounting.

Here is why even the **upper** bounds on last fall and solving degree survive the many additional names.

1. Exclude the free bits for the moment. Every remaining name has a derived value of degree at most $q$ on the core, with $`q=2`$ for the signed file and $`q=6`$ for its outer host. These derivations cost at most $`\max(3,q)`$. For instance replace a pair and then its third factor using the signed values, multiplying the corresponding equalities by the other factors. The total degree is at most six.

2. In any invertible affine coordinates on these active names, every monomial of degree $d$ reduces to a core expression of degree at most $k$ at cap $`\max(3,k+q,d)`$. Reduce the prefix first. Multiply its equality by the next variable only after the previous fall. Substitute that variable's core polynomial against the reduced prefix, paying at most $`k+q`$, then reduce in the core. Every core solution extends. Thus every vanishing polynomial reduces to a vanishing core expression and the indicator argument finishes the derivation. Every degree-compatible reduced basis on the active variables has degree at most $`k+1`$.

3. With free bits restored, reduce their powers and collect by squarefree slack monomial. Each active coefficient vanishes separately by evaluation over the entire slack cube. Derive each coefficient first, then multiply by its slack monomial after the fall. The cap for a target $f$ remains $`\max(3,k+q,\deg f)`$. Invertible mixing preserves this bound.

4. To check the reduced basis bound after mixing, echelonize the affine active coordinates from the greatest variable down in the chosen order. Their leading terms are distinct pivots. The remaining variables can be chosen freely together with any solution of the active system in this new active chart. Use the induced order on the pivots. Substitution of the echelon forms into a reduced active basis preserves the leading monomial of each member in pivot names, since all other terms in each form are smaller and distinct monomials have distinct pivot products. Include the nonpivot Boolean squares as leading terms. The resulting monomial ideal leaves exactly the active quotient dimension times two per free bit in standard monomials. This is the dimension of the full quotient by the Boolean point description. Hence there are no further leading monomials needed, also in the empty case. Degree compatibility gives the claimed basis bound.

Combining the two degrees via Caminata and Gorla proves the stated orders. On the empty system the reduced basis alone is even $`\{1\}`$.

## Received controls and limits

The [dynamic calculation](../experiments/dynamic_degree_on_both_exclusive_choice_pins.py) uses squarefree monomials ordered by degree and multiplies every new pivot below the cap. Those pivots span all rows below the cap, because elimination uses greatest monomials first. At caps at least two this gives exactly the squarefree image of formal PC here. Each product can be reduced with field equations within the cap and formal products always start below the cap. The first successes for parent, good and wrong in the tested range are $`(3,2,2)`$ at two holes and $`(3,3,3)`$ at three and four. At five none succeeds through degree three. The three degree-three dimensions are $`3966,4192,4192`$.

The [gate audit](../experiments/checking_every_gate_on_the_exclusive_choice_pin.py) checks 24 signed files at two through five holes, both signs, both trials and the open parent. It uses the input chart only for auditing. The matching call sees the received clauses alone. The audit reconstructs a section for every physical name, verifies the residual polynomial span, and checks all 608 lifted permutation words against every clause. At five holes the parent has 28,047 clauses. Each child has 27,607 clauses on 7,016 names, with 456 product definitions, 6,526 independent private XOR wires and 32 residual checks. The two positive calls project back to core masks 71336002 and 71311873. Both negative calls return six demands against five holes. Thus on this same input even a complete degree-three search for the indicated core target misses a decision the reader makes.

The [fixed polar replay](../experiments/putting_the_two_signed_guards_in_one_fixed_polar_host.py) starts at the two 460-clause children on each physical sign. It evaluates all 2,822,802 nonfield rows on 2,534,823 names with all slack zero and again with all slack one. The two siblings differ on 32 activation bits. The lifted positive word has zero failures on its own trial and four on the sibling. The independent Hall argument rules out every word on the latter. At five holes the corresponding outer counts, 517,839,197,679 names and 575,398,759,858 nonfield rows, are arithmetic only. No large outer print or general hidden-host receiver is claimed.
