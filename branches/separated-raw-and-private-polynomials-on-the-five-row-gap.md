# Separated raw and private polynomials on the five-row gap

On the same expanding single-corner source there is a large explicit space of polynomials over \(\mathbb F_2\) disjoint from all bounded-degree polynomial-calculus consequences. The space also exists after an affine substitution of the two full native formulas that preserves one independent private switch per clause. This gives a second proof of the exponential lower bound for DAG resolution over parities. It also proves that every **semantic** refutation by sums of products of affine forms uses \(\exp(\Omega(s))\) distinct nonzero product terms, even with every two-premise inference valid on the Boolean cube available. Here \(s\) is the number of original clauses. [Source family and genuine gap](linear-degree-zero-loss-on-the-printed-five-row-gap.md) · [All-field syntactic degree–size transfer](polynomial-calculus-degree-on-both-full-five-row-gap-printers.md)

## Coordinates and the separated space

Write \(q\) for the number of old sites and \(b_0=\lfloor\beta n\rfloor\) for the linear small-set expansion range. The raw incidence graph has bounded degree, girth greater than eight for large \(n\), and at least \(15u/8\) sites on each set of \(u\le b_0\) clauses. In the ordinary case use its \(v=q\) raw coordinates. In the native case set the anchor to zero. For signed truths \(u,v_2,w\) in one clause \(C\), let its four path signals be \(0,u,y_C,1\), with its own free coordinate \(y_C\). Both helpers are one, every closing pad is zero and a triangle bit is the complement of its left path endpoint. This is an affine map from \(v=q+s\) bits into the actual native names. Its nontrivial projected clauses have failure polynomials

\[
 (1-v_2)u(1-y_C),\qquad (1-v_2)(1-u)y_C,\qquad (1-w)(1-y_C).
\]

These describe each individual row up to a tautology. At the first port a change is enabled by \(u\). The middle and final ports give the three displayed directed failures, and the closing rows pass. Thus width at most three suffices for the projected input. Affine preimages preserve all binary semantic affine-clause inferences and also all two-premise semantic inferences between sums of products of affine forms. Substitution can only identify or remove distinct product terms. The resulting tautological axioms are allowed or follow by weakening in the respective systems. [Exact native section checker](../experiments/check_native_polynomial_calculus_sections.py)

Associate a raw name to its variable vertex and a private name to its clause vertex. Let \(U_k\) be the span of the squarefree degree-\(k\) monomials whose centers have pairwise incidence distance at least twelve. Take \(C_*=(\max\{3,\Delta\}+1)^{12}\), where \(\Delta\) bounds raw occurrences. At most \(C_*\) candidate centers are lost per choice, in either ambient space. Hence

\[
        \dim U_k\ \ge\ {1\over k!}\prod_{j=0}^{k-1}(v-C_*j).
\]

The ordinary bounded-occurrence principle that distant monomials give rank also appears in Lemma 5.5 of the November semantic-PC preprint. The private switch requires treating both sides of the incidence graph simultaneously. The projected native clauses can include binary clauses and repeated variable pairs, so the original raw expansion does not directly supply their rank. [EXT-SEM-PC, Alekseev, Gryaznov, Itsykson, Pitassi, Robere and Tzameret, November 10, 2026, Lemma 5.5](https://eccc.weizmann.ac.il/report/2026/316/)

## A simultaneous restriction freeing each center

Fix a selected monomial support \(T\). At each selected raw site \(t\), for each incident clause choose a literal among its first two whose site differs from \(t\), and pin that bit to make the literal true. At a selected switch \(y_C\) pin its second and third source literals true. Call the pinned sites \(P\). The local scope is linear and the centers are separated, so each blocker is distinct and no pinned raw site is a center. All source clauses meeting selected raw sites and the clauses of the selected switches are now satisfied.

Erase satisfied source clauses and delete false pinned literals in all others. Every surviving clause is ternary or binary. All the surviving binary clauses have **pairwise disjoint remaining pairs**. To prove both statements, the blockers of one raw center lie on different incident clauses, joined in its star by a path of length four. For a private center its two blockers are joined through its own clause by a path of length two. A surviving clause through two blockers, or two surviving clauses through different blockers and a common unpinned site, gives a second path of length at most four. The internal clause vertices of the original path were all erased. Two different paths of this kind would contain a cycle of length at most eight. For blockers from different centers, the same surviving connection puts the centers at distance at most eight. For two binary clauses sharing the same blocker, linearity forbids a second common site. These arguments allow an arbitrary number of clauses through one blocker.

In a subfamily of \(a\le b_0\) surviving clauses let \(b\) count the binary ones. Its remaining sites number at least \(\max(2b,15a/8-b)\) by pair disjointness and original expansion. It has \(3a-b\) incidences. Its number of degree-one sites is therefore at least

\[
            \max(5b-3a,3a/4-b)\ \ge\ a/8 .
\]

The two expressions agree at \(b=5a/8\). The residual CNF requires PC refutation degree strictly greater than \(b_0/16\), by the singleton-clause boundary theorem with parameter \(1/8\). If it is satisfiable, every degree is refutation-free. The same boundary argument peels any entire residual with fewer than \(b_0\) clauses. [STD-PC-BOUNDARY, Corollary 4.14](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegreeJournal.pdf)

For the native input, give every nonselected switch whose clause touches a selected raw site the value one. The pinned first or second literal then guarantees all its projected clauses, independently of the selected site. A selected switch is itself unconstrained because its second and third literals are true. To each remaining switch give the quadratic Boolean value \(u\lor v_2\). Those clauses contain no selected raw site. Every input coordinate outside \(T\) now maps to a polynomial independent of *all* the variables of \(T\). On the Boolean cube every specialized axiom is zero or exactly the failure of its surviving ordinary clause. The same assertion for the ordinary input uses just the raw pins. All these substitutions outside \(T\) are held fixed across the \(2^{|T|}\) choices of the free center values.

## Isolating a coefficient of an arbitrary consequence

Let \(f\in U_k\) be nonzero and choose a monomial on \(T\) with coefficient one. Suppose there were a degree-\(B\) derivation of \(f\) from the projected formula. We allow PC in the multilinear Boolean ring, including multiplication by a variable whenever the *reduced* result still has degree at most \(B\). An ordinary-ring derivation simulates one reduced multiplication through degree \(B+1\) by forming the product and reducing powers using the Boolean axioms. Apply the preceding section and each of the \(2^k\) assignments to \(T\) to this ordinary derivation. As in the all-field section, each specialized initial polynomial follows through degree six, and each polynomial image of a variable has degree at most two. The specialized consequences all have derivations from the same residual formula through degree \(\max(6,2B+2)\).

Add these consequences over \(\mathbb F_2\). The coefficient-one term on \(T\) gives one. Any other term omits at least one selected variable because it is squarefree of degree \(k\). Pairing the two settings of that omitted variable gives zero, since the substitutions for the other coordinates are independent of it. The sum is the constant one as a polynomial. For \(\max(6,2B+2)\le b_0/16\) this contradicts the residual degree bound. Consequently \(U_k\) meets the degree-\(B\) consequences only in zero, including in the stronger multilinear convention. An all-negative clause gives a nearby cubic monomial as a degree-three consequence. A negative first and second literal in the projected native clause likewise gives the nearby monomial \(x_1x_2y_C\). The separation condition distinguishes the recovered coefficients from these elementary dependencies.

## Two size consequences

For explicit common parameters let

\[
 k=\left\lfloor\min\left({v\over256(C_*+2)},
                         {b_0\over8192(C_*+2)}\right)\right\rfloor .
\]

Then \(k=\Theta(v)\) in either ambient space. Braun's Theorem 9.1 applies to ordinary-ring PC, with the projected clauses themselves as the covering family \(J\), \(w=3,\ h=C_*+2,\ D=4h+1,\ B=k(D+1)\). We have \(h(k+1)+1\le v\) and \(\max(6,2B+2)\le b_0/16\) for all sufficiently large inputs. It gives

\[
     3S+|J|\ \ge\ {\dim U_k\over \binom{v-h(k+1)-1+k}{k}}
                \ \ge\ (1+k/v)^k\ \ge\ \exp(k^2/(2v)).
\]

For the middle inequality bound the numerator below by \((v-C_*(k-1))^k/k!\) and the denominator above by \((v-(h-1)k-h-1)^k/k!\). There are \(O(v)\) initial rows. This proves the unrestricted binary affine-clause bound using the actual separated space demanded by the generic theorem. EXT-PC-SEPARATED is Braun's November 3 arXiv v2, with a Lean formalization reported by the author. Its initial application is the bit pigeonhole principle. [EXT-PC-SEPARATED, Theorem 9.1](https://arxiv.org/abs/2609.23015v2)

For semantic sums of products, use the stronger multilinear consequence space \(E_B\) and the quotient map \(R:\mathcal B_v^{\le B}\to\mathcal B_v^{\le B}/E_B\). Its kernel contains the axioms and is closed under every multiplication by a variable allowed through degree \(B\). This is precisely the pseudo-reduction operator of Definition 4.1 in EXT-SEM-PC. Its rank on polynomials of degree at most \(k\) is at least \(\dim U_k\). Use the singleton-part Corollary 4.6 with bottom degree one, \(r=32C_*k\) and \(B=3(k+\max(3,r))\). The budget above again gives \(B\le v\) and \(\max(6,2B+2)\le b_0/16\). The number of distinct nonzero top product terms in any two-premise semantic refutation satisfies

\[
       S(\pi)\ \ge\ {\dim U_k\over 2\binom vk}\exp(rk/(8v))
              \ \ge\ \tfrac12\exp(2C_*k^2/v).
\]

Here \(\dim U_k/\binom vk\ge(1-C_*k/v)^k\ge\exp(-2C_*k^2/v)\). On the full native inputs apply the affine substitution before counting. This conclusion includes sums with arbitrary cancellations, arbitrarily many products per line and unlimited fan-in of the product or sum gates. A term is counted once across the entire proof. The external preprint already gives this semantic bound on random raw 3-CNFs. The free switches allow it here on the actual complete native printers while preserving the signed source gap. Polynomial SAT decisions, general circuit-valued proof lines and unrestricted quantum rejection remain outside the proved transfer. [EXT-SEM-PC, Definition 4.1 and Corollary 4.6](https://eccc.weizmann.ac.il/report/2026/316/download/)

## Finite controls

    python3 -B experiments/check_separated_coefficients_on_native_gap_sources.py

The checker frees 1,520 separated center sets, including 505 mixed raw/private sets. It verifies 119,154 residual subfamily boundaries and 574,482 projected failures in the signed coefficient differences. Its independent GF(2) closure routine eliminates all high-degree spill terms before accepting a variable product. In 48 exact truncated closures it verifies independence of 936 monomials and both nearby cubic counterexamples. It checks 373 packing counts against Braun's exact binomial denominator, then pulls 256 two-premise sum-of-products inferences through the actual affine map on 4,096 assignments. [Reproducer](../experiments/check_separated_coefficients_on_native_gap_sources.py)
