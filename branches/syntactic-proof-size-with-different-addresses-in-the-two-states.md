# Syntactic proof size with different input addresses in the two states

On the expanding single-corner gap and both complete five-row prints, augment the input by a strict deterministic two-state branching program. At each time the two states can read **different signed old coordinates**, with arbitrary Boolean destinations on their two branches. Reads may recur in any order. Allow a DAG of such instructions with one previous state per instruction, a fixed start, arbitrary state fanout, and all intermediate state bits named in the proof. For \(M=O(q)\) instructions, every fixed-degree syntactic \(\operatorname{Res}(\mathrm{PC}_r/\mathbb F_2)\) refutation has \(\exp(\Omega(q))\) nodes. Here \(q\) counts raw variables and \(r\ge1\) is fixed. There are no early terminal branches. The result also holds if both outgoing bits are arbitrary affine forms of the old bits, with unlimited shared affine gates, provided the difference of the two forms at every instruction has at most \(k\) normalized native atoms for a fixed \(k\).

Borodin, Dolev, Fich and Paul's width-two characterization supplies the last-reset recurrence for state-dependent addresses. The project previously used it to construct canonical multilinear arithmetic circuits for the final decision. Here the whole original or physical gap CNF is present, every intermediate name may occur in an arbitrary syntactic refutation, and a new residual restriction controls the rank of the affine tests. The proof-size theorem used at the final step is an external preprint. [Borodin et al., SIAM J. Comput. 1986](https://doi.org/10.1137/0215040) · [Canonical decision polynomials](canonical-polynomials-of-strict-two-state-decisions.md) · [Hard forest restriction](satisfying-forest-restrictions-against-sparse-native-parities.md) · [Pang v2, Theorem 1.1 and Remark 1.2](https://arxiv.org/html/2610.00837v2)

## What an instruction reads

Instruction \(i\) has incoming bit \(y\). Its outgoing bit on state zero is \(a_i(x)\), and on state one is \(c_i(x)\). A row reading one old bit realizes an arbitrary constant or signed copy of that bit. Thus \(a_i+c_i\) is a parity on at most two old signals for the unrestricted strict two-state model. More generally print XOR, complement and constant truth tables on old coordinates to supply any affine \(a_i,c_i\). Name the output of the actual ternary multiplexer \(\mathrm{mux}(y,a_i,c_i)\). All defining clauses have width at most four. The side circuits can be shared among instructions. None of their inputs is a computed state. In the binary field the state satisfies
\[
       y_i = B_i+A_i y,\qquad B_i=a_i,\quad A_i=a_i+c_i .
\]
On the true physical section combine aliases and constants and identify the independent native dictionary of raw bits and one quadratic signal per clause. Require the support of each normalized \(A_i\) in that dictionary to have size at most \(k\). There is no support bound on \(B_i\). Each affine old form has raw degree at most two. The conditions allow a dense term in both branch outputs cancelling from their difference. The section is fixed for all instructions.

## Rank of the surviving suffix

Take a sample of the hard forest restriction and trace one state backwards along its unique state-parent path. Begin with \(P=1\); at each step add \(PB_i\) to the accumulated expression and replace \(P\) by \(P A_i\). At the root add \(P\) times the starting bit. Stop when \(P=0\) identically on the residual cube. The suffix \(P\) asks that every selector already passed take value one.

Let \(J\) be the greatest **original formal rank** of a suffix of continuation equations having a nonzero restricted \(P\), including the empty suffix. Its rank is computed on the normalized atom columns before the pins. For the event \(J\ge j\), the first suffix of original rank \(j\) must have a raw extension after the pins. This is a fixed system independent of the random restriction. If the rank is never reached the event is empty. The forest theorem therefore gives \(\Pr[J\ge j]\le e^{-c_k j}\). Repetitions, shared addresses and a hub used in every equation satisfy the same estimate. [Sparse-rank theorem and dense countercontrol](satisfying-forest-restrictions-against-sparse-native-parities.md)

There are at most \(J+1\) distinct nonzero specialized suffix indicators. A new equation dependent on its predecessors either is implied, giving the same suffix, or contradicts them, giving zero. In a feasible suffix of rank \(j\), take a basis of \(j\) of its original sparse equations with the given right sides. Their \(j\) Boolean satisfaction indicators multiply to its suffix indicator, of raw degree at most \(2j\). A basis of the longest feasible suffix involves at most \(kJ\) atoms and therefore at most \(2kJ\) raw sites. All earlier equations belong to its linear span up to constants. In particular **all** nonzero suffixes for this output can be evaluated from the same \(2kJ\) raw sites.

Group the terms in the state recurrence by identical nonzero \(P\). The coefficient \(D_P\) is the sum of corresponding \(B_i\)'s and possibly the start. This sum is Boolean over \(\mathbb F_2\) and has raw degree at most two, regardless of how many sites it uses. Hence
\[
           y_{\rm out}=\sum_P P D_P,\qquad
           \deg y_{\rm out}\le 2J+2 .
\]
At \(J>d\) one can instead determine the output with at most \(2kJ\) raw site questions and \(J+1\) degree-two coefficient questions. At \(J\le d\) keep the state as an input name of back-substitution degree at most \(2d+2\).

## Proof with the displayed input clauses

Eliminate the affine side gates from proof syntax by substituting their affine forms in the **old formal names**. The bottom degree stays \(r\); any Boolean or defining premise of those gates has a product vanishing on the entire old Boolean cube. Keep the old names, up to \(M\) low state names and the common list of exceptional questions as formal bits. By summing the rank tail over the actual \(M\) instruction nodes there is one hard restriction with
\[
         u\le(2k+1)M
            \left(d+2+\frac{1}{1-e^{-c_k}}\right)e^{-c_kd}
\]
questions in total. No independence across outputs is required.

On each complete question string replace the high state bits by the constants decoded from that string and form the guarded projected input. The decoder always gives a bit, even on inconsistent answers. The proof on that leaf ends with its guard; combining siblings derives the empty clause at the root. Under the true old/low/question substitution, each guarded projected definition has multilinearized product zero on the residual cube. Old inputs give zero or residual source failures. These facts also cover a high state adjacent to a low state in either direction. Independently setting a retained state incorrectly can falsify a projected definition in the enlarged cube. Consequently its guarded clause is included in the PC input used to apply the degree theorem. [Mixed-axiom construction](hard-restrictions-for-overlapping-native-conjunction-chains.md) · [Affine substitution for side gates](shared-gate-names-in-native-polynomial-resolution.md)

With \(a=2d+2\), \(D=\lfloor L/a\rfloor\) and \(N'=N_0+M+u+2\), \(N_0=O(q)\), the resulting inequality is
\[
 \ln\big(C2^u(S+1)(u+2)\big)
   \ \ge\ \frac{D}{128r}\left(\frac{D}{16N'}\right)^r ,
 \qquad a(u+4)\le L,\quad D\ge\max(32r,\,8(u+4)).
\]
It uses \(L=\Omega(q)\) for every forest residual. The degree cap on the substitution pays both the multilinearized guarded premises and any simulated PC multiplications. The syntactic proof keeps the original bottom degree. The input weight parameter includes all \(u\) guard literals and the width-four multiplexer, also after the affine sides become polynomial equations.

For \(M=O(q)\), choose \(d\) a sufficiently large constant. The right side is \(\Omega(q/d^{r+1})\); the exponentially decaying tail pays the proof duplication and the width thresholds. For \(M\le q^{1+\delta}\), a union bound with \(d=\lceil(3+\delta)\ln(q)/c_k\rceil\) gives a hard restriction having every state low. Then
\[
        \ln(S+1)=\Omega\big(q^{1-\delta r}/(\ln q)^{r+1}\big).
\]
This is superpolynomial in \(q\) for each \(\delta<1/r\), and in the full input length when the additional affine side descriptions have polynomial length.

A related consequence prices every prefix of \(B\) arbitrary-length conjunction lists of sparse affine tests, even if the lists print many more than \(B\) gates. A feasible prefix of rank at most \(d\) has degree at most \(2d\). A low list has at most \(d+2\) distinct prefix functions, including the possible terminal zero. The high prefixes of an exceptional list are determined by its at most \(2kJ\) raw sites. Keep distinct low prefix functions, apply the same guards to the exceptional raw sites, and substitute the affine side names as above. Here \(N'=O(q+(d+2)B+u)\) and \(a=\max(2,2d)\). For \(B=O(q)\) the lower exponent before case charges is \(\Omega(q/d^{2r+1})\), again giving exponential size with a sufficiently large fixed \(d\). This prefix count uses the monotonic loss of feasible words within each list.

A named parity through all raw sites has full degree over every odd prime on a pin restriction with linearly many free bits. The coefficient argument above uses characteristic two. A program with an additional absorbing rejection state can scan all clauses of the input formula with linearly many primitive tests. Its actual verifier output can have high-degree prefixes and the argument here does not price its arbitrary rank-two updates. A transfer from unrestricted efficient SAT decisions into a restricted syntactic proof remains open. [Two-state early exits](canonical-polynomials-of-strict-two-state-decisions.md) · [All-prime read-once case](functional-pivots-for-reused-binary-state-programs.md)

## Reproduction

    python3 -B experiments/check_state_dependent_addresses_on_the_native_gap.py

The checker covers both old-address choices, dense common biases, shared state parents and both physical modes and anchor values. It compares 87,552 directly routed state outputs with the rank-based reconstruction, evaluates 202,752 original native rows, and checks 14,352 printed side and state clauses. Exact enumeration of a finite compatible-cluster law gives all 258 rank-tail probabilities by two methods, with 12,900 pinned rank comparisons. The proof control gives 13,824 guarded gate rows and eight mixed premises falsifiable on independent retained states. [Compiler and rank reconstruction](../experiments/state_dependent_addresses_on_sparse_affine_continuations.py) · [Exact native checks](../experiments/check_state_dependent_addresses_on_the_native_gap.py)
