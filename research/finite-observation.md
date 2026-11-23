# What could a finite universe tell us from observed answers?

Suppose we know the correct yes/no answer for **every** binary input through length $N$. For any assignment of those answers, there is a single tape machine that matches them and halts in $n+1$ steps on every length-$n$ input. There is also a language that matches the same answers and lies outside NP. The Lean theorem `opposite_completions` gives both simultaneously. `finite_samples` extends the conclusion to any finite collection of tested inputs. [FiniteObservation.lean](../PhysicalPnp/FiniteObservation.lean)

## A real machine for the finite table

Imagine a binary tree, with an edge for each choice of the next input bit. Each node through depth $N$ stores the answer for the word spelled on the way to that node. A scanner starts at the root. For every input bit it follows the corresponding edge. A further bit after depth $N$ sends it into a state that always rejects. Upon reaching the delimiter, the scanner returns the label of its current state.

`linear_scanner` compiles this kind of finite-state rule into the tape machine used to define P in this repository. Its head moves one square to the right per bit, preserves the tape, and halts when it reads the delimiter. `finite_observation_linear` proves the clock for the tree construction, including the empty input. `truncated_inP` packages the single machine and its polynomial clock. The finite-control model goes back to the classical work on automata. [Rabin and Scott, *Finite Automata and Their Decision Problems*](https://doi.org/10.1147/rd.32.0114)

Time is cheap here because the answers reside in the machine description. The tree contains at least $2^N$ distinct prefix states just at its deepest level (`prefix_state_count`). A new cutoff can require building a different table. A physical universe with a state capacity might have room for only a fraction of this tree. Mathematical P permits any one finite machine description that works at all lengths. For the truncated language, the chosen cutoff stays fixed while its input length grows without bound.

## A completion that defeats every NP verifier

Each proposed verifier has a finite transition table, a polynomial witness-length bound, and a polynomial time bound. These triples can be numbered by natural numbers. Beyond $N$, reserve the all-zero word of length $N+1+i$ for triple $i$. Give that word the opposite answer to “does this verifier accept some allowed witness before its clock expires?” Triple $i$ then fails on its reserved word. `outside_np_completion` retains the observed answers and carries out this diagonal argument for the repository's definition of NP. It uses a classical enumeration and proves existence. The proof supplies no time upper bound for this completion. The use of numbered machine descriptions and diagonalization dates to Turing. [Turing, *On Computable Numbers*](https://theory.stanford.edu/~trevisan/cs172-07/turing36.pdf)

This is a limitation of inference from **finite input/output data**. A proof based on a physical principle that applies at all scales can address arbitrarily long inputs if its hypotheses and its simulation of algorithms can be justified. The hard completion here lies outside NP. To separate P and NP, the remaining task is to exhibit a particular NP language and prove a lower bound across unbounded input lengths.
