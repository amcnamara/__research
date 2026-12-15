# What can certify a wrong answer on a public history?

December 15, 2026 · Family 947 · Protected investigation `MISS`, board `r1853`. This is the preselected test of full public access.

**Status.** `MISS` remains open. The input can be narrowed to one visible, satisfiable signed formula per size, one probe and one list of binary row supports. There is an exact matching algorithm on one side of a local occurrence restriction. On the other side the complete public decision already includes the ordinary $P$ versus $NP$ problem. A polynomial list of reported failures and a short tree certifying rejection have different costs. The proofs below specify what each stronger transfer would establish.

## Which promises must survive

Use the [original two trials](one-witness-from-the-average-over-forced-histories.md#one-activated-input). Each legal input $x$ supplies the full proper source, public history, gates and both signed trial arrays, or the standard polynomially equivalent encoding. Write $`V(x,b)`$ for feasibility of trial $b$. This is an $NP$ predicate. At least one trial is feasible on a **live** input. Exactly one makes it **forced**. Both answers are legal on a **flexible** input or on a **dead** one, where neither is feasible. In particular a dead bucket can come from a satisfiable source. Malformed encodings can be recognized and left out.

A reader is one deterministic uniform bit algorithm with a polynomial clock on all inputs, including all preprocessing. It can inspect any public bit. Only a wrong answer on a forced history counts against it. The [probe comparison](buying-the-public-hash-signal-with-only-classical-probes.md) grants membership access with a different output and cost. It imposes no such clock lower bound on the reader here.

Write $n$ for the number of original names. For $`q=2^{\lceil\log_2(n+2)\rceil}`$, supply $`q-1`$ affine binary rows, take width selectors $`(m,4)`$ and set unused rows to zero. The first $m$ rows must vanish. The marked bit is $`z+h\cdot E(w)`$ for a surviving old word $w$, where the binary tag starts with a constant one followed by $w$ in the public field basis. A unit mask can therefore read an actual old coordinate, with optional complementation. No random-history guarantee is claimed.

**Baseline.** Grant Even, Selman and Yacobi, Theorem 4, in [Goldreich, TR05-018, Theorem 5.1](https://eccc.weizmann.ac.il/report/2005/018/download/#page=19). The choice between two SAT predicates when exactly one is true is usually called xSAT. Two branch predicates implement it. Conversely, selecting the next bit with all earlier bits pinned finds a satisfying assignment on YES. Every prefix reached on YES is live, so an arbitrary answer on a flexible prefix is safe. On NO, evaluate the proposed final word and reject. This uses a total polynomial clock and no forced-input promise on NO. This direction and `EXACT` give

```math
\mathrm{MISS}\quad\Longleftrightarrow\quad P\ne NP .
```

The point to check is which restrictions keep this implication on the actual public strings.

## Direct access on the same visible cross

Take [the signed cross and its recovered center](which-word-survives-the-mixed-public-hash.md#the-signed-input-and-the-reader). There are $k$ trits, each encoded by three signed indicators with exactly one true, and $f$ binary names. The source enforces $`x=u`$ or $`y=v`$ for the binary vector $x$ and trit vector $y$. The clauses and signs expose the center $`(u,v)`$. Its $`M=2^f+3^k-1`$ witnesses are easy to count and sample. The earlier mixed reader solves binary equations on one arm and ternary equations on the other. Here every restriction is binary, even on individual trit indicators.

First try the arm $`y=v`$ by binary elimination. If it fails, substitute $`x=u`$ and undo literal signs. On the remaining binary matrix $A$ over $`3k`$ columns let

```math
e=\#\{\text{distinct nonzero columns of } A\}-\mathrm{rank}_2(A).
```

**Reader.** A feasible old word or a correct report of emptiness takes at most $`2^e`$ ordinary graph matching calls and $`2^e\,\mathrm{poly}(\lvert x_{\rm in}\rvert)`$ deterministic time on the public input $`x_{\rm in}`$. From a word compute the marked bit, restore all gates and verify. The parameter is unchanged by invertible mixing of rows or adding dependent equations with consistent right sides.

Group positions of each equal nonzero column. Each group contributes just the parity of its selected indicators. The system on group parities has nullity $e$, so enumerate its solutions. The parity for a last group of zero columns, possibly empty, is fixed by total parity $`k\bmod 2`$.

For each target vector create one vertex per trit adjacent to its own three distinct ports. Make each parity group a clique on its ports. Include one extra dummy in the clique exactly when its original size has parity different from the target. Each trit must use one port. The remaining clique size is even exactly when the group has the requested parity, and then it pairs internally. Empty groups and size-one groups obey this same rule. Apply [Edmonds' maximum matching algorithm, Sections 4.16–4.20](https://ftp.eecs.umich.edu/~pettie/matching/Edmonds-paths-trees-flowers.pdf). [Kazda, Kolmogorov and Rolínek, Theorem 8](https://arxiv.org/pdf/1602.03124#page=5) also covers the bounded even delta-matroid edge constraints. The clique construction pays polynomially for a long parity without listing its truth table.

For pair equations on trit positions forming disjoint paths, a two-position path has one distinct column and rank one. A three-position path has three and rank two. Hence for paths on at most three positions, $e$ counts the latter paths. This handles logarithmically many of them under the public clock. The algorithm does not require the original path basis.

## Three positions suffice at the count width

Grant the [binary NOR and original padding argument](choosing-a-hash-that-preserves-three-way-affine-choices.md#why-the-boolean-restrictions-suffice-for-circuits) at `e326275cc`. It already gives the decision implication, fixed supports and exact width on a product of one-hot triples with unbounded occurrence paths. Also grant [Moore and Robson, Section 3.1](https://arxiv.org/pdf/math/0003039#page=7) for hardness of cubic monotone exact-one feasibility. Feasibility alone does not say what to do with a reader that can answer arbitrarily on the negative controls.

**Transfer.** Use $`f=\lfloor\log_2(3^k)\rfloor`$, center trits all at letter zero and fixed known signs. Then $`m=\lfloor\log_2 M\rfloor=f+1`$. The following restrictions still suffice together.

- The cross source, width, row supports, probe and shift depend only on the simulated problem size. A program bit changes one active RHS. The complete print is uniform.
- Each row joins two positions in **different** triples. The row graph is a union of paths on at most three positions. All rows are independent even jointly with the $k$ one-hot parity rows.
- The same fixed marked position selects between two programmed feasibility predicates. Each accepting input assignment has exactly one surviving old word. The public completion is deterministic.

Take a fixed list of all signed proper clauses on the input names of a small verifier, including selector bit $p$. A program selects the active clauses. Arbitrary two $NP$ predicates on a common instance can be represented with a polynomial-size uniform verifier that checks the predicate chosen by $p$. Use disjoint witness and gate positions or one fixed-length witness, and compile to a proper ternary CNF. For example, remove tautologies, simplify repeated literals and pad a short clause on fresh names with all choices of signs. This preliminary conversion need only preserve feasibility. Multiplicity below is counted from the assignments of the resulting programmed CNF. Fix the size by padding before compilation. The support list is polynomial and includes every input name. Repeated slots can be given distinct activations.

Write $`E(a,b,c)`$ here for an exact-one trit. Every occurrence has a separate position. Link occurrences with XOR displacements for the literal signs, also translating the two public physical signs. Compute the falsity of a slot $`(a,b,c)`$ in two NOR gates, first $`t=\neg(a\lor b)`$, then $`v'=\neg(\neg t\lor c)`$. A gate with inputs $i,j$ uses $`E(i,r,t),E(j,s,t),E(r,s,d)`$ from the earlier construction. Its output and other bits are unique. Add $`E(v',A_i,w_i)`$, which has a unique slack unless both the slot is false and its activation $`A_i`$ is one. Thus an inactive slot still evaluates both gates.

For a wire with $`r\gt3`$ uses, form $`r-2`$ copies in a chain. The two endpoints have two old uses each and each internal copy has one. Use one relay
```math
E(c_j,\neg c_{j+1},0)
```
per neighboring pair. The copies agree and each now has three occurrences including the relays. No triple has two occurrences of the same copy. Join each occurrence class internally by a path of pair equations.

Supply constants with disjoint blocks
```math
E(T,a,b),\qquad E(T,a,c),\qquad E(T,b,c).
```
In any actual word $`T=1`$ and $`a=b=c=0`$. The latter three have **one spare position each** before the three-use bound. Attach each relay zero or activation by a single equation to one of these slots, with displacement equal to the desired bit. Each activation therefore changes exactly one row. In the pure signed frame these equalities are applied after undoing the known signs. The arm $`y=v`$ violates a fixed equality in the first NOR. There $r$ is the second position in its first triple and the first position in its third. A vector selecting letter zero everywhere gives them different bits.

For rank, first assign **arbitrary** right sides to all path rows. Each component now has one free variable, with known offsets at all its positions. Allow arbitrary right sides on the trit parity equations too. Each anchor has three independent rows on four variables. Fix its free value, which fixes the attached constants. Each relay determines the next copy from the first. Supply the primary input values. Each NOR has a free output and then two determined residual variables and a determined final slack. The slot check has its private slack. This solves the parity relaxation with arbitrary right sides, proving full joint row rank.

Adjust the number of equations after doing the wiring. If it is too small, add a private three-trit anchor with five rows. If it is too large, add that anchor plus one trit whose first position must be one by a complemented link to a spare zero of the anchor. This adds four trits and six rows. Both fillings are unique and both extensions preserve joint rank. The target width increases by four or five in the first case, six or seven in the second. No step overshoots. Since $`6/4\lt\log_2 3\lt5/3`$, linearly many additions suffice. Choose $f$ from the final $k$.

Read one fixed occurrence of the selector $p$ and correct its two signs with $z$. All positions, rows, field operations and both prime offsets can be generated in polynomial time by the [original activation body](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py). Replacing the selector by a required next witness bit is just the programmed relation $`p=w_i`$ with earlier bits pinned. Use the same number of names for every step and change only activations. A hypothetical exact reader thus gives the baseline SAT search even with the source, supports, active width, probe and polarity fixed within a size. A preprocessor acting on those common data is charged once at its actual polynomial cost. Unrestricted advice depending on length is outside the uniform statement.

## One certificate or a list

Consider transferring a mistake through efficiently checkable test data. A **list** $L$ consists of forbidden answers $`(x,b)`$, meaning that the proposed answer is $`1-b`$. It is sound if at least one forbidden answer is infeasible and its opposite feasible. The confirming position need not be named. Other entries may concern flexible or dead histories. If a reader returns all the forbidden answers, it has made a genuine error. A family defeats the readers if for each polynomial reader some list has that property. The reader acts on a single public input and never needs to know the list.

Require membership in the family to be in $NP$ with total list and certificate length polynomial in the length of **each** listed input. This balance is needed when one position must guess the whole challenge. It holds for the equal-size comparisons here. Allow arbitrary polynomial list length, merge repeated pairs, and count a distinct pair $`(x,b)`$ once when $`V(x,b)`$ fails. Call that count $`d(L)`$. This counts a dead position even though neither answer there forces an error.

**Bounded case.** For any fixed $`k\ge 1`$, existence of a defeating sound family with $`d(L)\le k`$ is equivalent to existence of a disjoint $NP$ pair with no $P$ separator. This includes polynomially many simultaneously supported allegations with only a bounded number of infeasible answers. The hardness direction already works with singletons. Given disjoint $NP$ sets $`A_0,A_1`$, compile their two membership predicates as the fixed public choice above. Guess an input and a certificate of membership in $`A_i`$. Emit the one forbidden answer $`1-i`$. Every accepted list is sound, and a reader avoiding every failure would separate the two sets in $P$. Use polynomial padding of the public query to bound the certificate length by its length.

Here is the converse. Suppose all disjoint $NP$ pairs admit $P$ separators. Write $`E(a)=V(x,b)`$ for $`a=(x,b)`$ and $`\bar a=(x,1-b)`$. Grow a $P$ set $D$ of prohibited answers, initially empty. Preserve
```math
a\in D\quad\Longrightarrow\quad \neg E(a)\quad\text{and}\quad \bar a\notin D .
```
After $j$ stages require $D$ to intersect every list with $`d(L)\le j`$. The initial requirement is vacuous by soundness.

At the next stage define $B$ to contain $a$ if some list $L$ contains $a$, avoids $D$, and has at most $j$ infeasible answers **among its other entries**. This last condition is in $NP$. Guess the exceptional entries and feasible assignments for everything else. The polynomial balance pays for guessing the list and checking that it avoids $D$. If $`E(a)`$ held, the same list would have had to meet $D$ already. Thus $B$ and $E$ are disjoint. Take a polynomial separator $S$ containing $B$ and disjoint from $E$, and set
```math
D'=D\ \cup\ \{a\in S:\bar a\notin S,\ \bar a\notin D\}.
```
This preserves the prohibition rule. Any previously unhit list with $`d(L)\le j+1`$ has a genuine forced error $a$. It belongs to $B$ since deleting it leaves at most $j$ infeasible answers. Its opposite is feasible, so neither $S$ nor $D$ contains that opposite. Now $`a\in D'`$. The induction uses one separator per pass, with no need to decide deadness or to identify the forcing position in polynomial time.

After the fixed number of stages, answer one exactly when $`(x,0)\in D`$. This single polynomial reader avoids every challenge. The assumption grants each of finitely many separators separately. It supplies neither a uniform sequence of separators nor an exponent that can be iterated polynomially many times. [Beyersdorff, Theorem 3](https://eprints.whiterose.ac.uk/id/eprint/74444/2/tuples_journal.pdf#page=6) separates fixed disjoint tuples evaluated on **one input** by pairwise comparisons. The extra issue here is consistency on individual public inputs occurring in different lists, including dead entries.

**Scope for black-box transfers.** A polynomially checkable accepting transcript of an adaptive challenge can be guessed, checking consistency of repeated replies and determinism of every public computation given the guessed coins. If acceptance soundly certifies some forced error on the indicated entries for **every** deterministic polynomial reader giving that transcript, the list is sound. A finite table of replies on that particular transcript extends to a polynomial reader by hardcoding. This applies subject to the same balance and bound on $`d(L)`$. It need not apply if the test can inspect the reader's code, uses a separately fixed time exponent with no hardcoding guarantee, or requires success of the same reader over infinitely many checks at once.

**Unbounded case.** The list assertion with no fixed bound on $`d(L)`$ is equivalent to `MISS`. One implication holds by soundness. For the other, guess a formula $F$, one satisfying word and a different proposed path $y$ failing $F$. Include the next-bit queries at successive prefixes of $y$ with forbidden answers the bits of $y$. The first step leaving the live prefixes is forced against its proposed bit. Every later prefix is dead. Thus there is exactly **one** forced error among the proposals, regardless of how many are infeasible. If a polynomial reader never follows one of the failed paths completely, simulate its answers starting at the empty prefix. Every satisfiable input then yields a verified word. This contradicts `MISS` via the baseline. The query positions can all be on the same fixed cross, padded to the input length. The witness for the list is not supplied to the reader.

In particular, counting only the number of genuinely forced wrong answers instead of counting all infeasible answers would change the hypothesis of the bounded result.

## When short rejection trees would already prove closure under complement

Now test a different transfer. A deterministic polynomial-time SAT reduction $A$ may inspect its entire input and use public questions adaptively. Require correctness with **every** total oracle satisfying the forced promise, including noncomputable choices between legal answers. The decision problem on the ordinary public inputs is fixed. The oracle is a comparison device. A polynomial algorithm can cache exact repeated queries without changing behavior against any such oracle.

Grant Grollmann and Selman, Theorem 2, as stated in [Goldreich, TR05-018, Theorem 5.2](https://eccc.weizmann.ac.il/report/2005/018/download/#page=19), for the smart case with no queries violating the promise. Here there can be polynomially many flexible questions and empty buckets. Measure empty buckets only on NO inputs.

Unroll the computation on a fixed input, with repeats answered out of the cache. Select one feasible child at every live node, with the choice allowed to depend on the prior transcript. At each fresh dead node take both children, giving each weight one half. Put $D$ equal to the number of dead splits on the resulting random path. Define
```math
Z_A(F)=\min_{\text{live selections}}\ \mathbf E[2^D].
```
The selections here need not be efficient. No live truth or reliable emptiness test is supplied to the reduction or certificate verifier. The expectation describes the tree, not a promise about how an algorithm behaves on a dead history.

**Exact cost.** On any NO input the minimum number of leaves in the following public proof of rejection is $`Z_A(F)`$.

1. Simulate the deterministic computation including its direct inspection, cache and time bound. Accept a leaf only at rejection.
2. On a fresh query either supply a feasible trial with its assignment and follow that reply, or include proofs for both possible replies. There is no certificate that a split was necessary.

For soundness suppose $F$ were satisfiable. At an uncertified split follow any legal child. A certified child is legal, since a feasible trial never chooses against the only feasible answer. For each path, freshness permits extending the choices to one total legal oracle. Rejection contradicts correctness for every such oracle. Checking freshness matters. A machine asking the same flexible question twice and rejecting only on the pair one then zero always accepts a consistent table. Two separately valid witnesses for that inconsistent path would give a false rejection proof.

For completeness on NO, all legal paths reject. Every live selection gives a proof with the indicated splits by supplying the existing trial witnesses. A leaf reached after $D$ splits has path probability $`2^{-D}`$. Its contribution to the expectation is one. Conversely prune each split at a live question to one feasible child, filling in a witness. The pruned proof is a selection tree with no more leaves than the initial proof. This proves equality. Only individual paths need be consistent. Different subtrees below an uncertified split may use different completions of a query that neither shared prefix has asked.

Consequently a robust reduction with $`Z_A(F)`$ polynomial on every NO input exists **if and only if** $`NP=\mathrm{coNP}`$. The forward direction uses a polynomial bound per path, per trial assignment and per leaf. A proof with $L$ leaves has at most the maximum path length times $L$ nodes up to the root. Thus these are ordinary polynomially verifiable polynomial-size UNSAT proofs. The reverse direction takes a witness for $F$ on one side and a witness for its complement on the other. It needs one forced question even under the three-position public restrictions above. In particular, an upper bound of logarithmically many distinct dead questions on every legal NO transcript is already sufficient.

There is a local version useful for testing proposed hard controls. For any set $C$ of NO inputs there exists a robust reduction with polynomial $`Z_A`$ on $C$ exactly when there is an $NP$ language $B$ with
```math
C\subseteq B\subseteq\mathrm{UNSAT}.
```
Take the inputs with a polynomial-size proof of rejection for one direction. For the other, use the pair of predicates SAT and $B$, immediately reject if the reply is for $B$, and run the ordinary prefix search otherwise. On every member of $C$ this first question forces rejection. On YES it forces the other answer. The remaining NO inputs can follow either route. In particular, a fixed, efficiently generated negative family with polynomially balanced construction certificates can always be bypassed in this way, even if it defeats a particular search procedure. This concerns the cost of a reduction with **access** to a correct reader. It does not give a correct polynomial reader.

## A lower exponential base misses the cost

For each constant $`1\le a\lt2`$ there is unconditionally a robust polynomial reduction with bounded $`\mathbf E[a^D]`$, even for every live selection. Use $g$ distinct guard questions. Each asks for selector zero on proof of a satisfying word and has no accepting input with selector one. A reply one rejects immediately. After $g$ zeros execute the next-bit search on $r$ witness bits, with a final literal verification.

All guards are forced zero on YES and all visited prefix questions there are live. On NO each visited question is dead. To make the guards distinct even with fixed supports, require the auxiliary tag to equal the guard number, changing the corresponding active parameters. Prefix questions use a different bank for the relation of the selector to the next witness bit and fix the tag separately. Keep the prefix length and values in a distinct encoding even on NO. A verifier with separate active slots for the formula, the guard flag and number, and the prefix pins suffices. This needs only polynomially many slots and a polynomially constructible common print. The histories differ syntactically as required for distinct free oracle entries.

At a fresh fair dead reply, the rejection probability of that guard is one half. On NO,
```math
\mathbf E[a^D]
=\sum_{i=1}^{g}(a/2)^i+(a/2)^g a^r .
```
For $`a\lt 2`$, take $g$ a sufficiently large constant multiple of $r$. The bound is constant. For $`a=3/2`$ and $`g=2r`$ it is at most four. At $`a=2`$ the same calculation gives $`g+2^r`$. Even the expected number of dead questions is bounded for $`g=2r`$. An actual oracle is free to answer zero at every guard, forcing all $`g+r`$ questions on NO. This is a particular failure of average charging for worst-case exactness.

## The point where hidden access stops

For a direct check, replace visible formula inspection by at most $Q$ individual membership probes on any path and promise either the empty set or one marked point of $N$ possibilities. Demand a robust decision, allowing any additional binary choice questions that are dead on the empty set and admit some legal reply for a singleton. This is a different comparison from the earlier positive-population, expected-cost search bound.

The empty-input tree has at least $`N/Q`$ leaves for $`Q\ge 1`$. For any singleton follow the replies of a legal oracle for it, using the same answers in the empty tree. Until an actual probe of that address the two computations coincide. So the union of ordinary probes on the empty leaves covers every address. A prefix choice search plus one membership test per path attains equality on a full Boolean cube. The same argument with public gate inspection lacks this indistinguishability step. On the signed cross an activation changes an **actual numbered offset**. It can be read even when no candidate address has been checked. On the small truth tables below, the original SAT set follows directly from the active bits. For growing clause systems these bits still recover the program, leaving its satisfaction problem.

## Exact scope of these stronger routes

There are two tests that would each suffice to prove `MISS`.

- A defeating polynomially balanced $NP$ family with boundedly many infeasible answers. This asks exactly for a polynomially inseparable disjoint $NP$ pair.
- A superpolynomial worst-case lower bound on the minimum rejection leaf cost for every robust reduction. This asks exactly for $`NP\ne\mathrm{coNP}`$.

Their disjunction is equivalent to `MISS`. Indeed if $`P\ne NP=\mathrm{coNP}`$, SAT and UNSAT already supply the pair. Neither alternative can be inferred on its own by a proof relativizing to arbitrary verifier gates. In [Homer and Selman, JCSS 44, 287–301](https://www.sciencedirect.com/science/article/pii/002200009290023C), the oracle separates $P$ from $NP$ but all disjoint $NP$ pairs have polynomial separators. In [Baker, Gill and Solovay, Theorem 5](https://cse.ucdenver.edu/~cscialtman/complexity/Relativizations%20of%20the%20P%3DNP%20Question%20%28Original%29.pdf#page=7), $P$ differs from $NP$ while $NP$ is closed under complement. These comparisons relativize **both** the verifier and the algorithms, for example using polynomial oracle circuits for the two feasibility predicates. They say nothing about adding an oracle only to a reader of an unchanged finite CNF syntax.

The outstanding step is to force an infeasible choice with a feasible opposite against each polynomial computation that sees every public bit. The explicit prefix construction locates an error given a failed search. It gives no reason every polynomial search must fail. The two stronger routes above diagnose extra demands a proposed transfer may impose. Neither demand has been established.

## Replays and verification limits

[Cross reader and compiler](../experiments/reading_a_signed_cross_through_binary_hash_paths.py), `1a8802b88`. The [guard and separator checks](../experiments/checking_rejection_trees_for_exact_public_choices.py), `e4b4a1249`, import the same receiver. Run each with Python 3 and NetworkX from the repository root. The signed archives ran on NetworkX 3.6.1. The tests receive both sparse signed arrays on the small physical cases. The larger cases operate on the projected binary indicators and active rows. They do not enumerate the large gate arrays.

- On the eight-name cross of the earlier mixed test the visible center is 185. For the original binary row encoded by 19 with low bit as the RHS, the survivors are 140, 161, 167 and 188. Mask 18 forces the opposite of the center's answer at either polarity. Directly reading the row solves this particular probe. The test restored and checked 48 actual marked words on 4,103 physical names and 15,353 active clauses.
- On 13 names with 42 old words, take three trits, four binary bits, sign mask 173, binary center 10 and all center letters zero. In unsigned indicator coordinates the five coefficient masks are 9, 72, 18, 132 and 288. The syndrome is the five RHS bits, least significant first, before translating the signs. All five rows and the three parity equations are independent. Both answer values survive the parity relaxation at mask 4. Among the 32 true panels there are nine dead, eighteen singleton, four double and one with sixteen survivors. Starting at syndrome 10, a single RHS flip produces syndromes 11, 8, 14, 2 and 26. At zero polarity these have respective answer sets $`\varnothing,\{0,1\},\{0\},\{1\},\{0\}`$. All 64 polarized panels and 292 marked lifts passed on 17,983 names and 70,094 active clauses. The reader checked its returned words against the regenerated signed arrays.
- The separate one-bit rejection test on that same print uses mask 8 and normalizes to the complement of the indicated bit. In input order empty, zero only, one only, both, the two guard banks have syndromes $`(6,7,22,23)`$ and $`(17,21,1,5)`$. The final selector has $`(11,10,9,8)`$. Each of the two input bits changes one RHS per bank. These twelve panels are distinct. At each polarity all 16 simultaneous legal oracle tables give the right decisions on all four inputs. On the empty input the frequencies of one, two and three dead queries are 8, 4 and 4. Another 88 actual lifts passed. The public bits identifying the selector panel already give a direct bypass.
- There were 500 comparisons of one-hot feasibility against enumeration including invertible changes of basis, alongside mixed-arm checks. A 96-indicator control with all coordinates repeated still cost one matching. The scripts retested the prohibition rule over 90,160 reachable separator transitions on 19 small test families, including families with no list having just one infeasible answer.
- One projected program uses 231 trits and 366 binary names at width 367. All 256 activation codes have the correct unique extensions, including the 15 codes forcing each bit and one dead code. On every failed two-bit path the first error is forced, with 16 paths having one infeasible answer and 12 having two. Eleven additional four-input programs ran on 1,233 trits. In the two-witness-bit reduction, all 112 panels on 850 trits were distinct. Of 176 legal tables across the 16 SAT sets, 128 were on NO. The critical moment was 8 and the moment at base $`3/2`$ was $`2829/1024`$.
- The particular group-parity enumeration has an exponential **algorithm-specific** loss even on forced instances. The compiler uses at least one anchor per three activations. The three $T$ ports of each such anchor have three distinct nonzero columns of rank two with their own two rows. One independent guess for them must be one in every solution. With $a$ such anchors, an increasing binary counter of the free class bits therefore visits at least $`2^a`$ patterns before a match, counting the matching guess. The program size is linear in the number of slots. Activate all clauses excluding assignments other than one to force either bit. On the 231-trit instance with 133 free guesses, the first matches for singleton codes 254 and 239 are both after $`2^{40}`$ patterns. Their indices were computed symbolically from the unique words. Those loops were not run to completion. Detecting the private anchors first avoids this particular overhead.

The [bounded-prohibition induction](../lean/PublicForcedLists.lean), `b957a5297`, checks `bounded_reader` with abstract predicate classes. Its explicit assumptions are deterministic Boolean closure for the freezing operation, nondeterministic feasibility and projection, and separation. The [cached tree calculation](../lean/PublicChoiceTrees.lean), `e4b4a1249`, checks `sound`, `complete`, `prune`, `exact_budget`, `guard_critical`, `guard_cheap` and the invalid repeated-query construction `repeat_control`. In the latter file `Proof` uses truth of the selected feasibility predicates at unary nodes. Polynomial verification of their witnesses, machine unrolling, padding, class consequences, matching and the program compiler are handwritten.

From the sibling math workspace use the pinned Lean 4.19.0 environment.

```sh
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PublicForcedLists.lean
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PublicChoiceTrees.lean
```

Both signed archive runs passed. The displayed top-level declarations use only `propext`, `Classical.choice` and `Quot.sound`, with `safe_extend` and `repeat_control` using only `propext`. The prior search used xSAT, smart reductions, disjoint tuples, disjoint pair separation, off-promise oracle queries, edge constraint satisfaction and cubic exact-one satisfiability. The comparisons above delimit the transfers tested here. Priority beyond those comparisons has not had an independent review.
