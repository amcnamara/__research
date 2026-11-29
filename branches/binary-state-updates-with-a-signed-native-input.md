# Binary state updates with a signed native input

On the expanding 3-CNF gap and both full native prints, name the outputs of a Boolean circuit with \(M\) gates. Each gate applies any two-bit truth table to one earlier state and one signed original coordinate. The first state on a path may be an original bit or a constant. A computed state can feed any number of later gates. For \(M=O(q)\), where \(q\) counts raw variables, every fixed-degree syntactic polynomial-resolution refutation over \(\mathbb F_2\) has \(\exp(\Omega(q))\) nodes. This includes all sixteen tables and arbitrarily long intervals of XOR and XNOR. At other fixed primes the same proof-size conclusion holds for the fourteen tables remaining after exclusion of XOR and XNOR. All original variables, gate truth-table clauses and intermediate state names are present in the input.

The predecessor result covers linearly many signed conjunction lists of arbitrary length over every fixed prime. Here the bound counts gates because a state may stop depending on its earlier state and then begin accumulating new inputs. The proof uses the separated satisfying restrictions of that result and Pang's external fixed-prime degree–size theorem. [Restriction and ordinary PC degree](hard-restrictions-for-overlapping-native-conjunction-chains.md) · [Pang v2, Theorem 1.1 and Remark 1.2](https://arxiv.org/html/2610.00837v2)

## The two-state recurrence in characteristic two

Take the same common native section and separated satisfying restriction. Its remaining old signals have raw Boolean degree at most two. Before the restriction every nonconstant signed coordinate has a designated raw or clause center with at least a \(1/7\) chance of taking either requested value when that center is selected. Every realization retains raw ordinary PC refutation degree greater than \(L=\Theta(q)\). A gate \(f(s,\ell)\) with old signed signal \(\ell\) has the identity

\[
         f(s,\ell)=A(\ell)s+B(\ell),\qquad
         A(b)=f(0,b)+f(1,b),\quad B(b)=f(0,b)
\]

in \(\mathbb F_2\). Each unary function \(A,B\) is constant, its argument or its complemented argument. A side value with \(A=0\) erases the incoming state. XOR and XNOR have \(A=1\) for both sides and a nonconstant \(B\).

Trace one output backwards along its unique state-parent path. Write \(P\) for the product of the \(A\)'s already passed, starting at one. Add \(PB\) to the output's expression, replace \(P\) by \(PA\) and continue. At the initial state add \(P\) times that state. Terms past a zero suffix vanish. Let \(J\) count the distinct centers of still nonconstant selectors \(A\) encountered while \(P\ne0\). Its tail obeys \(\Pr[J\ge j]\le e^{-cj}\) with the same fixed \(c>0\) as in the conjunction theorem. To see this, scan the first occurrences of distinct centers of originally nonconstant selectors backwards, ignoring globally constant-one selectors and terminating at a constant zero. On \(J\ge j\) no designated reset among the first \(j\) has succeeded. At least \(j/A_2\) of their radius-eight mark neighborhoods are disjoint and a given stop has probability at least \(1/(28A_1)\), where \(A_i\) bound radius-eight and radius-sixteen balls respectively. Thus \(c=1/(28A_1A_2)\) works uniformly. Constant-true selectors or a long string of parity gates cost no centers.

Group the terms by their identical nonzero suffix functions. There are at most \(8J+1\) groups. Each strict change of the running conjunction shrinks the permitted table at a center of at most three raw bits, at most eight times per center. The union of the supports of all suffix products has at most \(3J\) sites. For each suffix function \(P\) its coefficient \(D_P\) is the sum of the corresponding \(B\)'s, including the initial state if it has this suffix. Consequently

\[
                       y=\sum_P P D_P,\qquad \deg D_P\le2 .
\]

The degree bound on \(D_P\) is independent of its raw support and of the length of a parity interval. In particular \(y\) has degree at most \(3J+2\). To determine a state with \(J>d\), it suffices to learn its at most \(3J\) selector-support bits and the Boolean values of at most \(8J+1\) raw polynomials of degree at most two. Treating all the underlying sites in these latter polynomials as separate reads could cost \(q\) for a single long parity.

## Paying the degree-two questions in a syntactic proof

Call a state low when \(J\le d\). The tail sum gives one hard restriction for which all remaining states are determined by a common list of \(u\) Boolean questions, each of raw degree at most two, with

\[
                   u\le 12M\left(d+2+{1\over1-e^{-c}}\right)e^{-cd}.
\]

This follows by summing \(12(J+1)\mathbf1_{J>d}\) over the actual gate nodes, including nodes reused by multiple paths. Further copies of a question can be identified. Give each question a fresh formal bit. Keep the old original or physical names and at most one formal bit per low state. On the common tree of \(2^u\) possible answer strings replace every other state by its constant computed from that answer string. For inconsistent answers the expression still gives a bit. No raw degree is charged to this syntactic substitution and the proof degree stays \(r\).

As projected input keep the original clauses and each leaf's projected defining and Boolean clauses with the disjunction of its opposite **question-bit** literals. This is an ordinary input for the mixed-axiom argument. In the PC lower-bound substitution send the old names to their true restricted physical section, the low bits to their true functions and each question bit to its raw signal. The map has maximum degree \(a=3d+2\). The multilinearized product of each guarded defining input then vanishes on the entire residual cube. Every inconsistent answer string has a true guard somewhere on every raw word. Consistent answer strings reconstruct the state values exactly. The old inputs specialize to zero or a residual failure. Thus ordinary PC on this enlarged input has no refutation of degree \(D=\lfloor L/a\rfloor\) if \(a(u+3)\le L\). Boolean polynomial reduction and simulation of a variable multiplication cost at most that degree after back-substitution, as in the predecessor's mixed-axiom proof.

Weakening the original proof on each leaf and resolving opposite question-bit guards between siblings gives a refutation on \(N'\le N_0+M+u\) formal bits using at most \(C2^u(S+1)(u+2)\) nodes, where \(N_0=O(q)\) is the old name count. The input width in Pang's polynomial-clause version is at most \((p-1)(u+3)\). Hence

\[
 \ln\!\big(C2^u(S+1)(u+2)\big)\ \ge\
       {D\over32p^2r}\left({D\over16N'}\right)^{(p-1)r}
\]

whenever \(D\ge\max(32(p-1)^2r,8(p-1)(u+3))\). For the sixteen-table result take \(p=2\). At \(M=O(q)\) and large fixed \(d\) the lower exponent is \(\Omega(q/d^{(p-1)r+1})\). The exponentially decreasing tail pays the full input width and \(\ln(2^u)\). This proves the stated exponential lower bound. For \(M\le q^{1+\delta}\), choose \(d=\lceil(3+\delta)\ln(q)/c\rceil\). A union bound gives a hard restriction with every state low, so the same calculation gives \(\ln(S+1)=\Omega(q^{1-\delta(p-1)r}/(\ln q)^{(p-1)r+1})\). This is superpolynomial in \(q\) for \(\delta<1/((p-1)r)\).

## The other characteristics

The Boolean sensitivity \(A\) still describes a reset regardless of the proof field. Exclude the two tables XOR and XNOR. A step with \(A=1\) identically after restriction either uses a fixed side value or implements a fixed identity or negation on the state. In both cases it introduces no new support. A step with nonconstant \(A\) uses the side signal at its designated center. At the first identically zero \(A\), or at the initial state, at most one further local signal is required. For this support proof stop only at an individual zero selector or the root. Its count \(J\) has the same tail, since a designated successful reset makes the individual selector identically zero. Thus any state depends on at most \(3(J+1)\) raw sites. Keeping the low states at degree \(3(d+1)\) and using the exceptional raw sites as questions proves the same size bounds over every fixed prime. The harmless change from \(3d+2\) to \(3d+3\) only alters constants.

For an explicit boundary, run XOR through all distinct raw bits. Any restriction preserving ordinary residual refutation degree \(\Omega(q)\) by literal pins leaves \(\Omega(q)\) free bits, since algebraic enumeration refutes any unsatisfiable CNF on \(v\) bits through degree at most \(v+1\). The surviving parity has degree one over \(\mathbb F_2\). Over every odd prime its polynomial is \((1-(-1)^b\prod_{i\ {\rm free}}(1-2x_i))/2\) for a fixed parity offset \(b\). Its top coefficient is nonzero and its degree is exactly the number of free bits. The low-degree argument on pin-only restrictions cannot price this state over odd primes. The possibility of freeing raw pivot sites and then assigning functions to them is a different transfer.

Each gate here has a single computed parent along the traced path. Two computed parents can produce many paths and large products without a single local selector at which a separated cluster can erase dependence. A simulation of an arbitrary polynomial-time SAT decider by small proofs of the kind analyzed here remains an additional obligation.

## Reproduction

    python3 -B experiments/check_binary_state_updates_on_the_native_gap.py

The exact checker verifies all 64 local transition entries, 1,728 intermediate grouped states and 221,184 actual signed state/query evaluations, including both printed modes, both anchors and shared state parents. It checks 67,584 original native row evaluations and 131,072 instances of a guarded gate row in a control with a dense parity bias. Four-field controls give 336 nonparity support bounds and 48 exact surviving parity degrees. At the predecessor's symbolic \(q=2^{20000}\), the binary floor of the upper question-count bound is 4,022. The smallest remaining exponent floor in the six listed comparisons is 14,552; the odd-prime comparisons use the fourteen-table support bound with the conservative count and its \(3d+3\) degree cap. [Binary recurrence](../experiments/suffix_selectors_of_binary_state_updates.py) · [Checker](../experiments/check_binary_state_updates_on_the_native_gap.py)
