# Which input bits a proof of rejection must use

**CLOCK.** On almost all inputs of a new family, the [signed exclusion test](which-signed-response-patterns-a-frozen-program-must-hide.md) can use just **one** shorter call to the opponent. Its exponent for proof length increases from any fixed $`\delta\lt 1/C^2`$ to any fixed $`\delta\lt1/C`$. In exchange the inputs have a common variable field. A proof valid at one actual input can force an error at another input differing only at bits the proof never cites. A count below bounds the damage when some shorter answers are wrong.

The unresolved operation remains to force a proof, or another source of error, for every ordinary opponent. I show a genuine exception to the proposed strengthening to **every** field value assuming the existence of a permanent column. That same assumption would be needed for the exceptional example to solve the entire frozen problem.

## The test on the original clock

Adopt the [frozen notation](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#what-has-to-fit). The header $h$ and index $i$ are fixed. Write $`E=i+8`$, $`C=Ek`$, $`X(y)=h0^{|y|^E-|h|-|y|}y`$ and $D$ for the ordinary opponent's prediction up to its full timeout. The truth at $`X(y)`$ is $`U(y)`$. For rational $`0\lt\delta\lt1/C`$ and large $m$ use

```math
b=\lfloor m^\delta\rfloor,\qquad n=\lfloor\sqrt b\rfloor,\qquad
L=b\log^{O(1)}m .
```

Use a mask $`x\in\{0,1\}^L`$. A selector $g$ maps masks to $b$ bits. Fix an integer $`K=o(L)`$ with the property that, after fixing any $`L-K`$ bits of the mask, the remaining choices can yield **every** selector value. We will give an explicit $g$ and lengths with $`b=o(K)`$.

For a given $x$ form $n$ genuine runs of the opponent on

```math
X(y_j(x)),\qquad y_j(x)=\widehat G\,\widehat{z_j(x)}\,1^t,\qquad
t=m-|\widehat G|-|\widehat{z_j(x)}|,\qquad 1\le j\le n .
```

Here $`\widehat v=1^{|v|}0v`$. The input $`z_j(x)`$ consists of the mask in the fixed layout below, followed by $m$ in binary, the label $j$ and genuine text of $G$, with self-delimiting fields. It is essential that the proposal is **not** an extra input field. The mask positions are fixed. Each variable physical bit is one mask bit, possibly repeated at a second location. All $n$ lengths agree and $`t=m-o(m)`$.

A $b$-bit description $c$ is a proposed signed exclusion for the vector $`w(x)=(D(X(y_j(x))))_{j=1}^n`$. Use the [indexed local derivation](which-signed-response-patterns-a-frozen-program-must-hide.md#same-inputs-and-proof-budget) of a contradiction from ordinary transition equations, explicit initial bits and specified output bits. Allow stars and use the same deterministic completion $`v(c)`$. Reserve descriptions beginning with zero for malformed proposals, with completion zero. For this test use one initial axiom per bit, reading a constant explicitly printed on that line. A reference to the **name** of an initial bit elsewhere supplies no axiom for its value. The generator has the line index as input, with no access to the actual mask. Represent each input symbol by a nonblank bit and a separate value bit. The only validity checks that consult mask bits are those explicit axioms. These rules allow arbitrary relations among the computation bits in derived lines.

**Subcube property.** For fixed $c$ let $`V_c`$ be the set of masks on which it is valid. Any syntax error, invalid inference, incorrect fixed premise or conflicting citations gives the empty set. Otherwise $`V_c`$ fixes exactly the distinct cited mask bits to the printed constants. In particular, after seeing the actual mask one can select any generator whatsoever within the budget. The restrictions just described hold for each such choice separately. They would fail for line generators with a mask oracle.

Now $G$ computes $`c=g(x)`$. For this one proposal use a single auxiliary input $`A(x,c)=X(v)`$ where $`U(v)`$ asks for a local defect at this **actual** mask. Include $x$ literally with its fixed length, along with $c$ and the common target parameters. Thus distinct masks give distinct auxiliary words. It is unnecessary to compute $g$ in the auxiliary program. By the [local check](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#local-proofs-on-the-actual-input) the raw auxiliary length can be $`r=b\log^{O(1)}m`$. Regenerating even an input axiom can use a sequential scan of the mask. Choose $r$ with enough unary padding. The only new computation of $G$ after selecting the proposal is to accept on label $j$ exactly if

```math
D(A(x,c))=0\quad\text{and}\quad v(c)_j=1 .
```

It may reject directly for malformed leading zero, for which the second condition always fails. The time including the full shorter clock is $`m^{C\delta+o(1)}=o(m)`$, with the selector cost justified below. Both lengths $`m^E`$ and $`r^E`$ eventually exceed any fixed interval start. This procedure changes neither $U$ nor its universal bound of exponent six.

## What one proof buys

Suppose $`x\in V_c`$ and there are at least $K$ uncited bits. Designate any $K$ of them and change only these to obtain $`g(y)=c`$. Thus $`y\in V_c`$. An accepting prediction on $`A(y,c)`$ is a false positive. Otherwise the true main vector is $`v(c)`$, which differs from $`w(y)`$ by proof soundness. This forces an actual error. For $d$ uncited bits with $`d\ge K`$, first fixing the other $`d-K`$ bits arbitrarily gives at least $`2^{d-K}`$ distinct faulty masks.

More generally let $B$ count all masks with a main error or a wrong answer on their selected auxiliary input. Let $P$ count all masks admitting **any** valid signed exclusion within budget. Then

```math
P\le 2^K(2^b+B).
```

Indeed, the cubes with at most $K$ free bits together cover at most $`2^{b+K}`$ masks. For every larger nonempty cube choose the same $K$ free positions for its entire membership. The preceding operation sends each mask in the cube to a faulty mask, modifying just those positions. The faulty mask identifies $c$ through $g$, hence identifies the chosen positions. It has at most $`2^K`$ preimages, with no extra factor for the possible descriptions. This counting argument requires no independent errors or reliable auxiliary oracle.

Consequently on a permanent interval at most $`2^{b+K}=2^{o(L)}`$ masks admit **any** short exclusion. On every other mask all main predictions are zero because even the selected proposal has a defect. Nevertheless no permitted proof excludes even one impossible pattern such as a one in the first position. Every survivor proof must cite more than $`L-K`$ distinct mask positions. These conclusions only need agreement on this bank and its selected auxiliary questions.

## A selector that fits the clock

This is a zero-error disperser for an oblivious bit-fixing source. [Gabizon and Shaltiel, Theorem 3](https://www.cs.haifa.ac.il/~ronen/online_papers/ZeroErrorProceedings.pdf) already give linear output in the entropy above a polylogarithmic threshold in polynomial time. The exponent in a generic polynomial-time assertion need not fit $G$. The weaker construction here gives an elementary tape bound, an algorithm for completing the mask, and a large explicit exception.

Choose a prime $q$ between $`\lceil\log_2 m\rceil`$ and twice that integer by trial division and Bertrand's postulate. Put

```math
A=q^r,\qquad qb\le A\lt q^2 b,\qquad
H=4q\lceil\log_2 A\rceil,\qquad R=AH,\qquad
L=Rq^2,\qquad K=4L/q .
```

Here $r$ denotes just the extension degree in this construction. Work over the prime field of order $q$ and its extension of degree $r$. Order the $A$ extension elements by their base-$q$ digits. Write $Z$ for the last $`A/q`$ elements.

**Outer code.** As an ordered basis of a $b$-dimensional space over the prime field use the polynomials

```math
\prod_{z\in Z}(X-z),\quad 1,\ X,\ \ldots,\ X^{b-2}.
```

They are independent since $`A/q\ge b`$. A nonzero combination evaluates to zero at at most $`A/q`$ of the $A$ elements.

**Inner code.** Encode each extension symbol by $H$ prime-field dot products on its digits. Choose the linear forms successively, minimizing the sum over nonzero symbols of two to the power of the accumulated number of zeros. A uniformly chosen next form multiplies the potential in expectation by $`1+1/q`$. Thus on completion the potential is at most

```math
(A-1)(1+1/q)^H\lt 2^{2H/q}.
```

Indeed $`\log_2 A\le H/(4q)`$ and $`\log_2 e\lt 3/2`$. Every nonzero symbol has fewer than $`2H/q`$ zeros. The combined code has a $`b\times R`$ matrix $M$ with fewer than $`3R/q`$ zeros in every nonzero row combination. In particular **any** set of more than $`3R/q`$ columns spans the full prime-field output. The first row is zero throughout the final $`R/q`$ columns.

**Mask.** Give each column a block of $`q^2`$ mask bits. Let $u$ be the vector of block sums modulo $q$. Map $`Mu`$ to bits, taking one exactly on field value one. If $K$ mask bits are free, more than $`3R/q`$ blocks have at least $`q-1`$ free bits. Otherwise even allowing all positions in those blocks the total is at most

```math
(3R/q)q^2+(q-2)R\lt K .
```

A block with $`q-1`$ free bits can realize any residue despite its fixed bits. Fix the remaining blocks, then solve a full-rank linear system to hit the desired binary vector as a field vector. This proves the selector guarantee and gives a polynomial-time way to change just the specified positions. The linear system is used by the investigator, outside $G$.

**Cost of $G$.** Arithmetic on field elements and counters uses $`\log^{O(1)}m`$ bit operations per elementary field calculation. Enumerate monic polynomials of degree $r$ and trial divisors of degree at most $`r/2`$ until finding an irreducible one. This takes at most $`O(A^2)`$ trials. For each inner form try all $A$ options by scans of $`A-1`$ counters of $`O(H+\log A)`$ bits. Store the minimizing form, update and repeat. For each evaluation point, form the product and successive powers and accumulate an output vector by sequential scans over its $b$ entries for each inner form. The mask positions are in point and form order, so their sums take one pass. Even with an extra full scan of $`b\log^{O(1)}m`$ bits per arithmetic operation the cost is $`b^3\log^{O(1)}m`$. Since $`C\ge8`$ the opposing call dominates.

## Why exceptional masks matter

Put the first $`L-L/q`$ mask bits first in $`z_j(x)`$, each written twice consecutively, then the delimiter $10$ and the remaining mask bits singly before the metadata. Start $G$ with a deterministic scanner of pairs. It skips $00$, rejects on $10$ and otherwise continues to the rest of the algorithm, retaining the input for a rescan. On the actual inputs, early rejection occurs just when the prefix of the mask is zero. In this case the first selector bit is zero **for all** $`2^{L/q}`$ choices of the remaining bits by the roots of the first polynomial. Hence this implementation is faithful. The other selector bits can still depend on those positions.

Assume there is a permanent interval somewhere, hence an ordinary polynomial solver $S$ for $U$. Construct another ordinary program as follows. It works on the first occurrence of its own header, with a sufficiently generous polynomial clock. It agrees on **every** tested payload there at all sufficiently large lengths. This is a statement about the frozen predicate, with no promise that the actual schedule visits that occurrence.

1. Read the header and enumerate the fixed list up to its first occurrence. Compute its index and hence the correct padding exponent. This is constant work on the fixed header, however large. Count the full input length, take the required integer root, and retain the last raw payload. Leave the raw payload on the input tape, with a known length. This procedure does not need to locate the start of a possibly malformed payload by scanning for the first one.
2. Before invoking $S$, recognize programs whose initial few states implement the specified deterministic scan, with no other nondeterministic choices on that path. This is a finite transition-list check for the fixed scanner convention. On an inner input starting with some $00$ pairs and then $10$, reject directly for these programs. An earlier timeout is also rejection. Otherwise use $S$. Require the scan to leave all work tapes unmodified at their initial blank symbols. For the relevant input symbols and these fixed work symbols check that the listed transitions give exactly the scan, including deterministic rejection at the delimiter. Choose $G$ with precisely those moves before the scan exits. On other programs and on inputs where the shortcut declines, invoke $S$ on a new copy of the payload, including any malformed strings.
3. Choose the clock exponent after fixing this program. The enumeration on the actual header is constant, operations on its binary exponent and the binary length have polylogarithmic cost in the full length for this fixed header, and the remaining scans and solver use a polynomial bound with exponent independent of the chosen header. Thus there is no circular clock requirement.

For the fixed $G$ all the masks with zero prefix now have a common short indexed proof excluding a one at the first output. Here are details of the uniformity in this observation. Choose the shortcut implementation to find the header index and count the full length first. A binary tape counter can increment at cell $a$ in a fixed constant number of steps plus twice the number of trailing zeros of $a$. The total number of carries through cell $a$ is $`a-\mathrm{popcount}(a)`$. Invert the schedule by binary search. The fixed enumeration and root arithmetic can be indexed by direct simulation in $`\log^{O(1)}m`$ time. Choosing a one-way scan followed by a rewind gives a known head schedule. To reach the computed payload position one can again count the distance with a binary tape and stop on a marked high bit or a final carry by starting at a preset offset. Equivalently, move by powers of two indicated by its binary digits with fresh counters. Locations and times in each such pass are indexed by the same carry formula.

Parse the two unary lengths with countdown tapes as in the [explicit scans](which-signed-response-patterns-a-frozen-program-must-hide.md#deriving-even-parity-without-evaluating-the-solver). The selector program text is fixed for this header. On these inputs check the scanner and run the zero-prefix shortcut **before** copying the rest of the payload. There is no need to check trailing syntax on the rejection path. Use a read-only input and ignore the value bits during length counting and positioning. The nonblank bits are fixed independently of the mask. The ordinary local proof derives control and head locations by the stated schedules. For each read scan gate at a cell known to be unmarked, its zero contribution follows without any symbol premise. Even at the marked cell a symbol ignored by the transition need not be proved. Cite the necessary initial value bits only through the delimiter. Use the persistence of the rejecting halt for the remaining steps. The resulting index circuit takes $`\log^{O(1)}m=o(b)`$ bits and has no dependence on the final $`L/q`$ mask bits. Thus the possible exception count under the hypothesis is at least $`2^{L/q}`$, within a constant factor in the exponent of the bound above.

## Evidence

* [FrozenSubcube](../lean/FrozenSubcube.lean), signed at `5cd8263ac`, proves `force` and `count` for the finite table with the subcube shape, selector, soundness, defect and response hypotheses explicit. They passed a clean Lean 4.19.0 build with mathlib `c44e0c8ee`, `--trust=0 -DwarningAsError=true` and only standard axioms. The machine, selector and indexing arguments are handwritten.
* The [signed replay](../experiments/check_free_bits_in_a_frozen_signed_proof.py) at `281b60c86` checks 292 large faces, 800 misses on smaller faces and 1,000 unions in a tiny model. For $`q=5,7`$ with extension degree two and three target bits the maximum zero counts were $840$ of $2{,}500$ and $2{,}058$ of $8{,}232$. All 64 completions kept the cited bits. The signed XOR gate leaves every pair unrestricted. The two scanners checked 18 raw payloads each at lengths $`350{,}018`$ and $`2{,}304{,}978`$, with $`12{,}500`$ and $`57{,}624`$ free positions. The scanner uses a miniature program tag, the gate test uses prescribed local equations, and the counter test inverts sample times on 127 lengths. This is not a compiled simulation at the asymptotic padded clock.
