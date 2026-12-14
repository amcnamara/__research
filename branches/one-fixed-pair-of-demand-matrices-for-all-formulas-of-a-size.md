# One fixed pair of demand matrices for all formulas of a size

**One choice of coefficients serves every proper 3-CNF over a fixed set of names.** Only one right-side entry in the ternary field depends on each possible input clause. The quinary system is unchanged when the formula varies. Both prime tests separately admit either trial bit. As before, a solver needs to identify the bit only when the two systems together force it.

There is also an ordinary SAT form. The positions of the variable names stay fixed across formulas, choices of the bit to ask about and every possible sequence of earlier replies. Switching a clause on or off costs one sign change. If every signed pair count must stay fixed it costs four, attaining the minimum. The cost concerns the base ternary clauses before regularization.

The [previous signed transfer](choosing-a-protected-marker-in-two-affine-demand-kernels.md) used coefficients built from the input formula. Its ordered support certificate applies here unchanged. Every draw has kernel rate $`1/100`$ and minimum nonzero check support greater than $`N/262144`$ at both primes. With high probability one draw works simultaneously for **all** formulas on $n$ names. Having the right draw as advice and having a uniform solver for its promised queries are distinct assumptions.

## What is granted

[Feige and Jozeph, Theorem 1 and Appendix A](https://arxiv.org/pdf/1204.6484#page=12) give a universal factor graph for 3-SAT. [Bruck and Naor, sections III and IV](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/hardness_of_decoding_with_preproc.pdf#page=3) use a fixed code and vary the received word to test nonuniform preprocessing for maximum-likelihood decoding. The present output is a forced sign for simultaneous coverage, with no closest-word objective.

The [prime-thirteen construction](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md) already fixes its weighted matrix by input size and preserves every signed literal and pair count. Its partner search has bounded incidence and short checks. Moving a center can change actual Boolean scopes. We need two primes, certified **long** checks and the marked bit of a common solution. The present construction makes no bounded-degree claim. The finite test fixes even the unsigned positions in every clause.

## The only formula change is at three

Use $`n\ge 3`$ named variables and the ordered list of all $`M=8\binom n3`$ possible signed proper triples on them. Remove duplicate clauses and tautologies. Short clauses can be expanded over additional names by conjoining all choices of their padding signs. A false original clause then fails at one padding choice for every assignment to the new names. A true one passes every choice. This also handles the empty clause. Three spare names fixed in advance suffice. Unused variables are allowed. For a family indexed by bit length first relabel the occurring names densely and pad up to a fixed polynomial bound for the length.

Write $`a_C\in\{0,1\}`$ for membership of a possible clause $C$. In $`\mathbb Z/15`$ take the previous thirteen exclusion coordinates $`x_i-u`$ for each name, with $`2\le u\le14`$. Retain the $n$ query positions. One is $`x_i-6`$ when unused and $`x_i+b-1`$ for a retained or live answer $b$. The other $M$ entries are

```math
             s_C(x)+10(1-a_C),\qquad
             s_C(x)=\sum_{\ell\in C}\ell(x),
             \qquad (\neg x_i)(x)=1-x_i .
```

For each prime take these coordinates modulo that prime. The Chinese remainder theorem combines any two choices of field variables into one input over the ring. Simultaneous coverage means each combined coordinate is nonzero. The exclusion coordinates force all variables Boolean, and the query positions then have exactly the stated effect. An inactive clause contributes one of $`10,11,12,13`$. An active clause contributes a number from zero to three and fails exactly when the source clause fails. Thus even the unamplified number of covering pairs is the number of matching assignments, counting named padding bits. The exclusion coordinates recover all variables so no two assignments give the same pair. This counting statement concerns the outer pair alone.

Use the canonical offset at zero variables with no clause active. An activation subtracts ten, hence subtracts one at three and changes nothing at five. Retaining or querying a bit adds $`5+b`$ at its own position. All these changes are affine translations on fixed coefficients.

## One draw for all histories and formulas

The outer size is $`d=14n+M`$. If needed pad to $`d\ge66`$ using additional unused names. Take the [two evaluation spaces](certifying-linear-check-support-at-both-demand-primes.md#two-evaluation-spaces), including the padding blocks. Thus

```math
           D=256d,\qquad m=4000\lceil\log_2(D+1)\rceil,\qquad N=Dm .
```

Use the fixed old linear image of the variables, plus the one padding scalar per field. Its dimension at each prime is $`h=n+1`$. Keep the first $`31N/4000-h`$ upper rows. The kernels and their ordered certificates depend only on $n$ and the generated multipliers. Offset vectors repeat the old coordinates on their blocks and vanish on padding blocks.

Let $A$ be either full-rank check matrix. Form the matrix $E$ of the $n$ query directions followed by all $M$ clause directions, each a constant one on its own block and zero elsewhere. The columns of $E$ are independent modulo the kernel. In fact their span is contained in the old envelope allowing arbitrary symbols on the first $d$ blocks. The new linear extensions intersect this envelope only at zero by the [padding and interpolation argument](certifying-linear-check-support-at-both-demand-primes.md#two-evaluation-spaces). Thus an intersection with the kernel could only be an old variable change and a padding scalar. Its padding vanishes, and its thirteen unchanged exclusion coordinates per variable force every variable increment to vanish too.

Consequently $`AE`$ has full column rank. Use invertible row operations on $A$ so that $`AE`$ becomes the identity above zero rows, recomputing the neutral right side in that basis. This takes polynomial time before the formula is supplied. It preserves the entire check space. The changes computed above now use one designated row each. Both field arms pass separately because these affine right sides always have solutions. Within the signed printer each field residue separately has an admissible count of sites, as in the [two field trials](choosing-a-protected-marker-in-two-affine-demand-kernels.md#actual-clauses-and-the-two-separate-field-trials).

Any outer covering pair extends on every draw by taking the padding scalars one and the new messages zero. For the converse use [the estimate over the enlarged message space](certifying-linear-check-support-at-both-demand-primes.md#pricing-the-new-pairs). The exceptional event permits **arbitrary** old symbols at both primes on the first $d$ blocks, and includes the entire available upper prefix. Its probability is at most

```math
                     3\cdot 2^{-9N/10000}+2^{-N}.
```

Outside this event every cover has zero upper messages. The local middle spaces then preserve at least one common zero in any old block with an old simultaneous zero. This proves the converse for every activation vector, every history and either trial, all on the same draw. There is no multiplication of the error by the number of formulas. Generating a draw uses $`O(N)`$ fair bits and polynomial time, including the short-space construction. Recognizing the support bound is deterministic. The certificate does not test whether the converse holds.

## Fixed positions in the signed print

The [constructor](../experiments/one_pair_of_signed_demand_matrices_for_every_formula_size.py) starts with the [133-site construction](choosing-a-protected-marker-in-two-affine-demand-kernels.md#actual-clauses-and-the-two-separate-field-trials) on the blank matrix pair. It uses the same two banks of sixty tokens per group. For a coordinate with nonzero residue $w$ modulo fifteen take $`59+w`$ positive sites, in the allowed interval $`[60,73]`$. The two banks then have enough destinations. Shifted packets check each field sum, and the opposite link literals cancel in the sum along the chain. This gives the entire base word, including the private fillings. The joint implication in the other direction uses the two bounds on each pool as before.

The direct mode leaves the header alone. Each activation changes the leading zero control of one ternary equation to a one, subtracting one from its right side. The fixed-false control is replaced by its own negation at one shift. This costs six changed clauses. Changing which bit is queried still uses the previous sixteen clauses.

For fixed positions over the entire task, add $`M+3n`$ Boolean parameters and $`2n`$ gate outputs. They are fresh names after the link names. Each formula parameter serves directly as the leading shift of its ternary row. For each variable use three parameters $`(l,c_3,c_5)`$, initially $`(0,0,1)`$. Use $`l=1`$ at the live position and $`(0,1-b,1-b)`$ for an earlier reply $b$. The two leading shifts are new outputs $z$ for the two primes. In each case write $c$ for the selected prime's parameter. Use the four proper clauses

```math
   (\neg l\vee\neg\beta\vee\neg z),\quad
   (\neg l\vee\beta\vee z),\quad
   (l\vee\neg c\vee z),\quad
   (l\vee c\vee\neg z).
```

These impose $`z=\neg\beta`$ if live and $`z=c`$ otherwise. Once the marker is fixed all new controls are uniquely fixed by the header. One parameter changes when moving one position from neutral to live or from neutral to a frozen zero or one. The original marker equality remains intact. Assigning the header on either trial allows the same shifted-packet and moving-defect arguments. In particular the [protected regular transfer](choosing-a-protected-marker-in-two-affine-demand-kernels.md#actual-clauses-and-the-two-separate-field-trials) still applies to satisfiable forced-mark inputs. We claim fixed name positions and exact edit counts only on the base print. That print has $`O(N^2)`$ variables and clauses.

The original seven header clauses force variables 3 and 4 to zero. For parameter name $p$ write one clause on names $`(3,4,p)`$, with positive literals on the first two and the literal of $p$ that enforces its value. Alternatively encode their XOR equal to that value, using four clauses forbidding the four inconsistent triples. Index them by the four values of the first two variables. Toggling the parameter changes just the last literal in each affected clause. The four signed clauses give all four possible signs on each fixed pair exactly once. Thus after any changes the complete signed singleton and pair counts stay fixed, including multiplicities. The parity version adds $`4(M+3n)+8n`$ clauses before a possible duplication of an invariant clause to keep the length even. The single-sign version adds $`M+11n`$ before this padding.

### Why four is sharp

This is the minimum-volume trade bound at strength two. Compare [Hwang's classification](https://doi.org/10.1016/0378-3758(86)90131-X) and [Ghorbani, Kamali, Khosrovshahi and Krotov on trades](https://arxiv.org/pdf/1810.02296v2#page=1). Here is a direct argument allowing repeated proper clauses.

Cancel the common multiset of signed triples between two different multisets with the same signed pair counts. Use signed literals as points. Every singleton count is fixed because a literal in a triple contributes twice to its incident pairs. The volumes agree too. Choose a remaining old triple $B$. Let $`d_i`$ be the difference of the two remaining counts of triples meeting $B$ in exactly $i$ points, old minus new. Then $`d_3\ge1`$, and

```math
 d_0+d_1+d_2+d_3=0,\qquad
 d_1+2d_2+3d_3=0,\qquad
 d_2+3d_3=0.
```

Thus $`d_1=3d_3`$. At least $`4d_3`$ old clauses remain. At least that many positions must change even if the original list order is freely chosen. A semantic change always changes the multiset. In the balanced mode activating the last missing input clause can turn a satisfiable instance into an unsatisfiable one at exactly four changes on a good draw. At fixed question, two opposite forced answers require at least two changes of the source clause set on a good draw. Adding a single clause can only shrink the outer solution set. The singleton examples below attain two.

## Uniformity and preprocessing

Use a uniform polynomial clock on every string. On a promised query exactly one trial admits simultaneous coverage. The solver's success there must be at least $`2/3`$. It can answer arbitrarily elsewhere. The same promise on base prints refers to satisfiability with the indicated mark.

* If the solver is uniform for generated promised inputs, draw the matrix pair once, specialize the input and ask for a bit at a time. On a good draw any reply at a flexible bit has a continuation. On a forced bit use fresh executions and amplify to error at most $`1/(16n)`$. The conditional union bound applies even if the prefix depends on earlier replies. Check the final assignment directly, which prevents false acceptance on every draw. Thus SAT is in BQP for a quantum solver, or in RP for a randomized classical one. With the external premise $`P=BQP`$ the quantum case implies $`P=NP`$. The [fixed-tape control](when-reusing-the-solver-tapes-breaks-the-affine-marker-search.md) shows why reusing marginally reliable votes needs its own argument.
* Suppose instead that for each size there merely exists one good draw and a polynomial-size classical advice string enabling the promised replies on that draw. Supply the matrix description or generator tape along with the advice. The adaptive proof gives $`\mathrm{NP}\subseteq\mathrm{BQP}/\mathrm{poly}`$ for a bounded-error quantum procedure with classical advice. In the classical case it gives $`\mathrm{NP}\subseteq P/\mathrm{poly}`$. For randomized classical calls, amplify to error less than $`2^{-M-2n-4}`$ per forced input. There are at most $`2^M n 2^n`$ prefix queries. By a union bound one fixed polynomial panel works for all of them and may be included in the advice. Equivalently nonuniform circuits can be supplied for a fixed good pair. This reasoning requires correctness on all promised queries to the chosen pair. It gives no uniform solver.
* A polynomial-size response circuit for each input formula separately would not meet this advice condition. Even the entire satisfying assignment could then be supplied separately. No deterministic construction of a good draw or algorithm for the forced answer follows from the fixed-support theorem.

## Reproduction

```sh
python3 -B experiments/check_fixed_demand_indices_on_every_signed_triple_mask.py
lean --trust=0 -DwarningAsError=true lean/FixedFormulaOffsets.lean
```

The [finite checks](../experiments/check_fixed_demand_indices_on_every_signed_triple_mask.py) at `a5ed382a5` use the writer at `9c8f7d645` without the growing distance extension. On the three-variable cube all 256 masks use the very same two matrices with 50 columns and 47 rows each. Direct augmented-kernel counts matched every requested source count. Of 768 single-bit questions 45 force each sign, 675 allow either and three allow neither. With arbitrary earlier replies the 1,792 questions give 734 forced, 769 flexible and 289 empty cases. Threefold repetition with two extra columns and scrambled bases passed 1,024 checks. Dropping a clause direction caused rejection. All 256 subsets of the eight proper sign choices on a fixed scope give 255 signed pair censuses. The only collision is the two balanced pins.

Masks 251 and 223 have the single satisfying words 010 and 101 respectively. For each mode the test issued the first question and then the third with both preceding replies frozen for both masks. It checked both projected systems under either trial, using the construction's pool partition and the forced control substitution. It produced twelve complete assignments. At the first question, activating the last missing clause changes the mask to 255. The two final columns are the only failing clause numbers under those edits, keeping the formerly satisfying assignments intact.

| Mode | Bits | Clauses | Edits per activation | From 251 | From 223 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct | 3,062,637 | 40,615,714 | 6 | 260,814 | 481,040 |
| Single sign | 3,062,660 | 40,615,756 | 1 | 2,750 | 2,753 |
| Balanced | 3,062,660 | 40,615,806 | 4 | 2,783 | 2,795 |

[Lean 4.19](../lean/FixedFormulaOffsets.lean) checks `activation`, `pin`, `balance`, `controlled` and `pairTrade` with trust zero and at most `propext`, `Classical.choice` and `Quot.sound`. The last declaration uses the three intersection-count equations as hypotheses. The code generation, asymptotic probability and complexity transfers are mathematical arguments. No large amplified code or final regular lift was materialized.
