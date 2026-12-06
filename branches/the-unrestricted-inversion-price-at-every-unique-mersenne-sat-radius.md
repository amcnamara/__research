# The exact inversion price of a unique SAT witness on every Mersenne address set

Let the variable names be \(1,\ldots,n\) in ordinary binary, with one negative-sign bit per literal. The input contains \(7\binom n3-r\) indexed, distinct signed clauses. Each row has three distinct names. Clause positions and literal order are free. Write \(B=\binom{n-1}{2}\). At \(0\le r<B\) every satisfiable input has a unique word. The output gives all its positive bits. Count shared NOT gates in deterministic AND/OR circuits with constants.

**Theorem.** For \(n=2^p-1\ge3\), let \(D=\min_i D_i\) be the exact threshold for a positive complemented site readout. The size-unrestricted minimum for returning the whole word is \(p\) for \(r<D\) and \(p+1\) for \(D\le r<B\). For a name with \(l\) strict bitwise subsets and \(u\) strict supersets among the names,
\[
 D_i=\binom{n-1-\min(l,u)}2+\max\left(0,lu-\binom{\max(l,u)}2\right).
\]
The earlier polynomial-size compiler attains the answer throughout the first interval and on a specified part of the second. The construction below attains the exact price on the remaining interval by using positive upper sets on the finite promise. Their gate count can be exponential. All lower bounds here use freely indexed lists. [Positive-address theorem](sharp-positive-address-comparisons-on-punctured-sat-lists.md) · [Polynomial three-stratum circuit](three-positive-strata-for-the-last-unique-indexed-sat-witness.md)

## Matching missing addresses along a chain

A satisfying word allows seven signed rows on every unsigned triple. At each point \(t\) of any increasing chain of satisfiable inputs, let \(h_t(i)\) be the number of omitted occurrences of **unsigned** name \(i\), relative to the satisfying catalogue there. This equals \(7B\) minus its received multiplicity, even when the word changes. There are \(3r\) omitted occurrences. For an upper set \(U\) in the bitwise inclusion order, received slots in \(U\) stay in \(U\). Hence \(h_{t+1}(U)\le h_t(U)\).

Match all final omitted occurrences to initial occurrences with a weakly larger name. For any subset of final copies with name set \(S\), its entire mass fits in the initial copies over the upper closure of \(S\), by the displayed dominance. Hall's theorem gives an integral matching. Compose the matchings at consecutive times into \(3r\) descending paths. Let \(\Delta\) be the gain of total unsigned address Hamming weight in the received slots from first to last. Since every saturated unsigned inventory is the same, this equals the cumulative Hamming-weight drop on those paths. Each strict move consumes at least one. Each path can therefore visit at most one more distinct name than its total drop. In particular,
\[
               \sum_i\max_t h_t(i)\le 3r+\Delta .
\]

Let \(a\) be the total number of witness-bit rises, counting simultaneous rises separately. At a rise of site \(i\) from zero to one, its saturated negative count changes from \(4B\) to \(3B\). At least \(B-h_t(i)\) negative literals at that site must leave. Their sign bits stay negative, so each departure strictly increases its unsigned address. Different sites and transitions charge distinct slot increments, with total weight at most \(\Delta\).

Each site can rise at most twice. Indeed the first active stratum in the three-stratum construction is the length of a true prefix of at most two positive tests. It can only increase. While that index is fixed, the positive test for the complement cannot go down. Every rise of the original bit therefore consumes one index advance. This also applies to chains that visit the site repeatedly or change several sites in the same step. Combining the charges gives
\[
           Ba\le \Delta+2\sum_i\max_t h_t(i)\le 6r+3\Delta .
\]

## From an unsigned census to shared NOTs

Form the multiset containing seven copies of \(|i|+|j|+|k|\) for every \(i<j<k\), where bars denote binary Hamming weight. Let \(W\) be the sum of its \(r\) largest elements less the sum of its \(r\) smallest. Then \(\Delta\le W\), regardless of how signs or row positions change. Put
\[
                   A=\left\lfloor\frac{6r+3W}{B}\right\rfloor .
\]
The total number of falling witness bits is at most \(n+a\) by telescoping their sum. Consequently no chain has more than \(n+A\) transitions at which an output decreases.

For completeness, on a finite promise let \(d(s)\) be the maximum number of such decreases over chains ending at \(s\), and let \(d=\max_s d(s)\). For each \(1\le j\le d\), extend the test \(d(s)\ge j\) by the positive upper closure of the qualifying inputs. This agrees on the promise by monotonicity. Complement these unary threshold wires with a shared inverter at cost \(\lceil\log_2(d+1)\rceil\), and form the exact level indicators. At each level, for each output bit take the positive upper closure of the promised inputs there whose bit is one. Among comparable inputs at the same level that bit cannot fall, since appending a falling endpoint would increase \(d(s)\). Selecting its level gives the requested bit. Conversely \(q\) NOTs permit at most \(2^q-1\) decreasing transitions on any increasing chain, by splitting each interval of monotonicity once per NOT. This is the decrease characterization on the promise. It gives the unrestricted upper \(\lceil\log_2(n+A+1)\rceil\). The implementation constructs all upper closures explicitly on the finite controls. [Markov's decrease bound](https://www.mathnet.ru/eng/dan22436) · [Executable construction and integer transport](../experiments/coupling_missing_addresses_in_punctured_sat_lists.py)

Every name has weight between 1 and \(p\). Hence \(W\le3(p-1)r\) and \(A\le9p-4\). For \(p\ge6\) this is at most \(2^p\). At \(n=31\) only 70 multiset entries have the maximum weight 13, and only 70 have the minimum weight 3. All the others have weights from 4 through 12. Thus \(W\le8r+140\), giving \(A\le30\) through \(r=434\). At this last radius the exact census gives \(W=3612\). The three-stratum compiler there uses 76 rails and seven NOTs. The theorem gives six, with the six-NOT lower already valid from \(r=354\). At \(n=7,15\) the prior compiler and lower settle every radius. At \(n=3\) only saturation occurs. This proves the upper for Mersenne sizes. The all-ones to all-zeros sign chain gives the lower \(p\) everywhere. For \(r\ge D\) a comparable pair at a minimizing site can be extended on both sides by sign moves to give \(n+1\) decreasing transitions and force \(p+1\).

## A site that rises twice

The factor two in the site accounting is attained. Fix \(i\) and let \(x\) have ones on its strict upper names only. Put \(y=x\cup\{i\}\). Keep all \(7\binom n3-B\) signed rows common to their satisfying catalogues. Match \(h=\min(l,u)\) distinct strict lower names to strict upper names. For a pair of lowers \(a,b\) with respective mates \(s,t\), use the following single indexed row in four successive arrays:
\[
 (-i,a,b)\ \le\ (-s,i,b)\ \le\ (-s,-i,b)\ \le\ (-s,-t,i).
\]
The signs and addresses are individually increasing. The row is satisfied, respectively, by \(x,y,x,y\), and fails on the other word in each case. At each time the exceptional rows have distinct scopes. Initially and finally the unordered pair identifies the choice, and in the middle the upper mate identifies the first lower while the second lower is still present. Choose any \(B-r\le\binom h2\) pairs. Together with the common rows these give the required length, proper signed distinctness and uniquely forced words. The designated bit has risen twice. Adding the sign-only prefix and suffix for the prescribed first and last arrays gives \(n+2\) decreasing transitions, including the middle \(y\to x\).

In particular take \(n=2^p-2, p\ge6\), and \(i=2^{\lfloor p/2\rfloor}-1\). Both the zero name and the all-ones name are absent. Here \(h=2^{\lfloor p/2\rfloor}-2\). Throughout the last \(\binom h2=\Theta(n)\) unique radii the number of required NOTs is exactly \(p+1\). The two rises give the lower since \(n+2=2^p\), and the same \(A\le9p-4\) gives the upper. Thus these lists can also force an extra NOT at a size where the single-rise whole-word lower rounds down to \(p\).

## Direct checks

At \(n=31,r=434\) an increasing pair of 31,031-clause arrays replaces the positive literal 1 by 5 at one fixed position. Among the omitted addresses the two smallest initial names are 2 and 5, and the two smallest final names are 1 and 2. Lexicographic pairing fails both inclusions. Integral transport matches all 1,302 missing occurrences with a total weight drop of one. This test uses actual signed clauses with a common, checked, unique word.

At \(n=15,30,31\), four-stage detours with the sign prefix and suffix produced 17, 32 and 33 decreasing transitions. Every literal was tested for comparability, signed clause distinctness and the returned word. For fifteen names the checker also exhausted all assignments. Across the three chains it scored 2,159,541 signed clauses. On the seven-name one-rise chain the executable finite-promise extension returns every named bit with four NOTs. The checker exercises 255 different nonempty partial domains and 4,495 direct puncture censuses. [Signed-list and circuit checker](../experiments/check_omission_transport_on_last_unique_sat_lists.py)

Two calibrated raw counts now attain the unrestricted price with explicit polynomial-size circuits throughout the unique range for all Mersenne widths p≥14. The concrete 31-name six-NOT implementation remains a smaller open control. [Efficient gate construction](polynomial-size-inversion-optima-for-dense-mersenne-sat-lists.md)
