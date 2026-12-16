# Which clause data are lost even with all signed pair counts?

December 16. FIND, family 947, r1862. The [safe prohibition problem](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md) asks for one pair and pattern that can be deleted while retaining an actual solution. The [clocked caller](what-a-single-safe-pair-reply-suffices-to-compute.md) only needs this guarantee on the successive live calls it makes.

I tested whether the [reader based on the signed occurrence graph](choosing-a-safe-pattern-when-every-pair-test-survives.md) can extend to a general rule by retaining **all** signed pair counts and testing polynomially many words. Here is the limitation, and an algorithm on the same instances.

* Fix the grouping, every triple of groups, every signed literal count and every signed pair count of the decoded clauses. At one legal history, **every** setting at **every** eligible pair is the unique true setting in exponentially many members with distinct target words. Thus even adaptive exact membership checks of polynomially many complete targets are insufficient. All four settings pass the previous joint local tests.
* Even from an empty history, a deterministic reader restricted this way encounters a first failure on **its own run** for some live member. A randomized version making $q$ tests finds the answer with average probability at most $`(q+1)/M`$ over a suitable uniform set of $M$ members.
* Read the actual triples and this changes. They determine precisely which groups differ from a reference. On a wider family allowing arbitrary choices in blocks with an omitted colour the remaining work is binary satisfiability. This recovers a verified solution for **every** live binary history on that family.

The limited reader gets the decoded projection described below. In particular it cannot see the different gate traces of earlier physical words or inspect the failure location of a tested candidate. Neither restriction occurs in the original obligation. I have no algorithm for all its live calls. No class conclusion follows.

## The local trade and the input

Use the standard [Pasch trade, section 3, page 8](https://arxiv.org/pdf/1412.3792#page=8), also [the trade on six points, page 240](https://ajc.maths.uq.edu.au/pdf/19/ocr-ajc-v19-p239.pdf#page=2). Four triples on one side and four on the other agree on the multiplicity of each pair. That identity is prior. The test here is simultaneous rigidity, survival at any chosen pair and actual decoding in the presence of the history. In particular, a block active at the solution and one satisfied by an omitted colour behave differently.

Use $n$ groups, each with three positive Boolean indicators for labels $`0,1,2`$. Include a positive triple in each group. All other decoded clauses are negative triples on distinct groups. Apply any common permutation and sign changes of the Boolean names. Polarity below refers to the orientation before these changes.

Each scope consists of three distinct groups with one common two-label alphabet $D$. The labels are local names, with their identification across groups hidden. Form the eight choices in $`D^3`$. Give the two labels ranks zero and one, using the same order in each group. Require a specified parity of the three ranks **when all three chosen labels belong to the alphabet**. Implement this by putting in exactly the four negative clauses forbidding choices of the other parity. Call the required bit the phase. For any given two positions and two labels in their alphabets, exactly one forbidden choice extends them. Each name used in the block occurs twice. All these counts are independent of phase, also after any common relabelling. They remain so even if the counts are kept separately for each scope.

## The scopes

Use $`r=4096`$ and sufficiently large $n$ divisible by three. For each $`D=\{0,c\}`$, $`c=1,2`$, take $r$ independent permutation layers with scope $`(i,\pi(i),\sigma(i))`$ at every tail $i$, and $`3r`$ independent uniform partitions into triples. For $`D=\{1,2\}`$ take $`2r`$ permutation layers. All choices are independent before conditioning on distinct positions in each scope. Each alphabet occurs at $`6r`$ scopes per group. There are $`6rn`$ scopes and each indicator occurs in $`24r`$ negative clauses.

Choose a realization with the following properties.

1. For some fixed $`\alpha\gt0`$, every nonempty family $J$ of at most $`\lfloor\alpha n\rfloor`$ scopes has $`4|V(J)|\gt 7|J|`$ on the groups it meets. In particular the scopes are distinct. Two groups meet in at most two scopes, since three would span at most five groups.
2. Given any nonempty $S$ of at most $`n/3`$ groups, and any choice $`c_i\in\{1,2\}`$ for each, some $`i\in S`$ has more than eight tail scopes in the $`\{0,c_i\}`$ layers with both heads outside $S$.
3. For either $c$, every set of at least $`n/6`$ groups contains a whole triple of the partitions for $`\{0,c\}`$.
4. Each alphabet connects all groups via its scopes.

The first three hold simultaneously with probability tending to one by the [small-scope bound](choosing-a-safe-pattern-when-every-pair-test-survives.md#sparsity-of-the-group-scopes) and [tail and partition estimates](choosing-a-safe-pattern-when-every-pair-test-survives.md#robust-uniqueness-even-before-the-history). Those estimates count scopes, irrespective of their clauses. This is the same sampling with fewer mixed layers, and $`r/512=8`$. For the fourth, a component of size $`j\le n/2`$ must be invariant under the first permutation of every one of at least $r$ layers. Before the constant-cost conditioning, a union bound for each alphabet is

```math
             \sum_{j=1}^{\lfloor n/2\rfloor}\binom n j^{1-r}\le n^{2-r}.
```

The algorithm gets none of this construction data.

## How to allow alternatives without losing the support

Take a word $z$ of group labels. Put $`T=\{i:z_i\ne0\}`$. Require these three conditions.

* $`|T|\le n/24`$.
* At each group at most six incident scopes contain **another** member of $T$.
* No scope lies entirely in $T$.

For every scope on which all three labels of $z$ belong to its alphabet use their required parity. Else allow **arbitrary phase**, independently. Choosing only the indicated labels satisfies the resulting formula. Call the special case with phase

```math
                   [z_i=c]+[z_j=c]+[z_k=c]\pmod2
```

on **every** scope with alphabet $`\{0,c\}`$ the rigid case, including scopes with labels outside the alphabet. The phases in alphabet $`\{1,2\}`$ remain arbitrary.

Take any satisfying Boolean assignment before imposing the history. Select one true label $`w_i`$ per group. The negative clauses still hold after switching off the unselected ones. Let

```math
                   S=\{i\notin T:w_i\ne0\}.
```

If $S$ is nonempty and small, use property 2 with $`c_i=w_i`$. More than eight tail scopes have both heads outside $S$, and at most six touch $T$. In one remaining scope the required parity is even, while just the tail uses the other label. If $`|S|\gt n/3`$, one colour occurs at least $`n/6`$ times within $S$. Property 3 gives an even requirement and three hits. Thus **every** choice of true labels agrees with zero outside $T$.

At $`i\in T`$, choose a tail scope with alphabet $`\{0,z_i\}`$ missing the rest of $T$. Its phase is one and both heads have label zero. Thus $`w_i`$ is nonzero, even though it can use the omitted label. In the rigid case the tail scope for the other colour with the same avoidance has phase zero and rules that colour out. This proves the following.

1. In the general case the zero indicators are forced everywhere, and the remaining indicators outside $T$ are forced false. Inside $T$ at least one of two indicators must be true, possibly both.
2. In the rigid case every active Boolean bit is determined and agrees with $z$.

The force proof up to this point did not need the final condition on $T$, except that all phases must still allow $z$.

## Decoding without the names

The [reader](../experiments/choosing_a_safe_pattern_from_four_triples_at_a_time.py) begins on the decoded clauses with tautologies removed. The less frequent sign is positive. Its triples identify the groups. Gather the four negative rows with the same group scope. In each group in this block the two participating indicators define a marker consisting of an unordered pair of names. Check the entire parity table, and connect its three markers. By property 4 there are three components, each containing one marker per group.

Try each component in turn. Treat the label its marker omits in each group as the reference. One trial takes exactly the true zero labels. For this trial consider the two markers at each group containing the reference. Separately for each marker count how often its blocks reject the all-reference assignment.

* Outside $T$, only scopes meeting $T$ could reject, at most six.
* At $`i\in T`$, at least $`6r-6`$ blocks on the marker containing $`z_i`$ reject.

Declare a group changed when one of the two counts strictly exceeds half the blocks of its marker. This recovers $T$ without knowing $r$, the permutations or the phases in advance. Set all now forced bits. In an unchanged group the positive clause is satisfied. In a changed group at most two literals remain free. In a negative clause at most two groups can be changed. Append **all** history clauses and solve by implication graphs, including units for the forced bits. Check the candidate against every row and ban. A successful trial lets us forbid a setting differing from the candidate on the first site of any eligible pair.

Parsing and the three trials use polynomial time in the decoded input length, even by exhaustive comparisons of pairs of rows to group identical scopes. The only searches are for connected components and binary satisfiability. Use the [original polynomial recovery](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md#public-input-and-one-actual-signed-name) for the stipulated strip. The callback `as_given` follows that convention. For any live history a true solution agrees with the forced bits of the right trial, so that trial succeeds if none did earlier. Outside these assumptions a failure to return a word gives no decision. The checks of successful words do not require the structural hypotheses.

## Why the entire signed pair table can still lose

Use the [same padding and legal history](choosing-a-safe-pattern-when-every-pair-test-survives.md#why-all-eligible-pairs-can-be-tested-in-vain). There are $`1+24r`$ decoded clauses per group on average. Round the number of target bits $H$ up to the next allowed twice-square size at least this row count. A dummy implies all three indicators of a group. Then ban simultaneous truth within each group. The full pairs are exactly the cross-group indicator pairs and survive logarithmic peeling. Their four earlier lists each admit at least $`4^{n-2}`$ targets, and the same legal prefixes work regardless of phase. Use a fixed ordering of the earlier Boolean vectors. True targets in the rigid case now have all dummies false, hence are unique.

Fix **any** one of these pairs and either desired truth value of each named bit. In each of its groups choose a label that gives the desired bit. Let $P$ be a packing of further groups at graph distances at least three from one another and from the two named groups, using adjacency in a common scope. The maximum degree is at most $`36r`$, so greedy deletion of radius-two balls supplies $`\Omega(n)`$ such groups, also after truncating at $`\lfloor n/24\rfloor-2`$. Independently choose zero or one as the label at each member of $P$, zero elsewhere apart from the two earlier choices. No scope lies in $T$. Each group is adjacent to at most one member of $P$ and at most two other special groups. Each adjacent pair meets in at most two scopes, as required.

Use rigid phases. The resulting $`2^{|P|}`$ unique targets all have the prescribed pair setting in one and the same summary. This works for **all** pairs in that summary. A deterministic rule can see the entire group and alphabet structure, all signed pair and singleton counts even by block, the full binary history and earlier target sets. Allow adaptive yes or no membership tests of complete targets. Follow its all-negative transcript. At the final proposed prohibition choose one of the exponentially many matching true targets avoiding the polynomial list of tests. Any invalid output already fails. The same transcript is realized and the valid prohibition deletes the only true target.

### Start the same rule with an empty history

The previous argument tests a particular legal input. There is also a failure from the actual start of the [iterated search](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md#algorithm-and-cost-on-both-cases), under the same information restriction **throughout**.

Keep just one such packing and the corresponding $`M=2^{|P|}`$ members. They have distinct forced **active** words before any history, with unrestricted dummies. Thus each complete-target test, even just against the source, can accept in at most one member. A check against the history is already public. Whether a history is still live is not supplied. Probes made by the caller on short lists and at termination count too.

Fix the algorithm's coins. On the common transcript of failed tests all lists of relaxed targets, eligible graphs, guesses and histories are determined. A successful run either had a first successful test on that transcript or guessed the right active word at the end. There are at most $`q+1`$ such members if there are at most $q$ tests. This proves the average bound also after averaging over coins. Here $q$ can be any polynomial in printed size, since that size is polynomial in $n$. In particular a deterministic uniform rule in this model fails on some member. If it always provided a valid safe response on the actual live calls, short-list exhaustion and the terminal bound would give success. Consequently there is a first invalid answer or a first prohibition destroying all extensions on an actual live call. One need not steer the caller to the designed history.

This is an information bound on the specified summary. A bit of a full earlier physical witness or the identity of a false row might reveal a phase. Counting only membership checks is inappropriate if those data can be read. The reader above directly uses the larger input.

## Survival even after fixing the two groups

Use the [same small closures and budgets](choosing-a-safe-pattern-when-every-pair-test-survives.md#start-the-common-extension-at-the-chosen-pair) with a **scope** in place of each row in the closure construction. For the base closure of the two fixed groups the same Hall bound assigns each scope a distinct fresh group. Select the omitted label there. This satisfies its four clauses simultaneously, regardless of all the other choices.

For a scope with banned tuples $B$ and omitted labels $`a_i`$ put mass $`1/27`$ on each tuple touching an omitted label, mass $`2/27`$ on each allowed tuple of the binary cube and zero on the four banned ones. Each pair marginal is $`1/9`$, since a pair inside the cube has one legal continuation inside and one outside. Each legal tuple has positive support.

For the signed version use $`w=(1,1,-1)`$ and weight

```math
        \prod_{i=1}^3 w(x_i)-
        \sum_{b\in B}\left(\prod_{i=1}^3w(b_i)\right)
        \prod_{i=1}^3\big([x_i=b_i]-[x_i=a_i]\big).
```

Each correction sums to zero over any one coordinate. On a banned tuple only its own correction remains, so the weight vanishes there. All singleton weights are units. This supplies the hypotheses of the [two-way elimination and extension kernels](one-false-pin-for-local-real-and-dynamic-field-tests.md#extension-kernels). Every legal assignment of a scope simultaneously satisfies all four rows, so the [same multiplication and transfer](choosing-a-safe-pattern-when-every-pair-test-survives.md#transfer-even-after-importing-zero-payments) apply. In particular each wrong trial at **any** eligible pair in the designed rigid case survives the combined real, signed, positive semidefinite and dynamic polynomial calculus tests with the previous linear budgets and exchange restrictions. This includes local tests on the printed names with zero payments supplied, charging five groups per name as before. This assertion concerns the existence of local extensions. It does not hide the identity of the clauses from a solver that reads them.

## Checks and limits

The [reader and controls](../experiments/testing_a_safe_pattern_with_the_same_signed_pair_counts.py) are signed at [04e5bc4c8](https://github.com/amcnamara/__research/commit/04e5bc4c88257230f3c8ea5db685029d0f9b1a3c). Run the latter file with `python3 -B`. These are signed and shuffled decoded input checks. They do not materialize the much larger physical strips. The finite scope systems use translates and partitions with smaller $r$. They test the predictions directly, without assuming that the asymptotic expansion estimates apply at these sizes.

* All 1,458 pair marginal comparisons passed for the two weights over all omitted labels and phases.
* For 30, 36 and 54 groups, on seeds 37 and 38, separately force each of the four answers at the lexicographically first full pair. All **24** choices were confirmed unique by exhaustive search on labels and recovered from the decoded data. On 54 groups the same 11,615 signed pair counts were retained at each of the four choices on each seed. The selected pair was $`(188,250)`$ or $`(133,140)`$ in one-based names. At 489 groups and 24,200 targets all eight requested settings were recovered and verified among 69,666 earlier prohibitions with 71,883 signed pair counts. I did not exhaust the larger solution spaces.
* Six further trials with two choices at one group force either option using one more ban, or allow both to be required under a different history. On the designed history requiring both gives no word. The third layer has a single flipped phase that makes its equation system inconsistent if one ignores omitted labels. Imposing odd parity on all true literal counts also fails. The binary completion uses actual rows. These additional binary tests exercise the reader and make no eligibility claim for an arbitrary synthetic history.

[ParityTrade](../lean/ParityTrade.lean) at [84d26c44c](https://github.com/amcnamara/__research/commit/84d26c44c51500d5845bf8dbdcaf73cb6b49469c) checks `samePair`, `outside`, `support`, `unique` and `detect`. The exposure and clean tests of each changed site are hypotheses, derived from the scope properties above. `Run.fail` and `Run.found` check the two transcript counts for a deterministic equality tree. A complete Boolean test can be simulated by checking the active word and applying the public history. The random construction, estimates, local transfer, translation to that tree and algorithmic costs are mathematical arguments here.

A clean archive reproduced the Python log and Lean output byte for byte. Ruff passed. I used Lean 4.19.0 with `lake env lean -t0 -DwarningAsError=true` and [mathlib c44e0c8ee](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b). The axiom reports use at most `propext`, `Classical.choice` and `Quot.sound`. The remaining issue is how to derive a safe answer for arbitrary clause systems when neither the structure nor the summary restriction is available.
