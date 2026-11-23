# Investigation log

## 2026-11-22 · Opening the question

Could the amount of information that fits in a region decide whether finding a solution takes longer than checking one? A good first test is to ask what an observer must recover. Storing the answers to every possible follow-up question is a different physical task from answering the one question “Does a solution exist?” We started with both tasks because a lower bound for one could easily be mistaken for a lower bound for the other.

The physics–complexity connection has a history. Seth Lloyd estimated how energy and degrees of freedom constrain a computer. Alvy Ray Smith demonstrated how local finite-state systems can simulate a Turing machine. Those results suggest a control experiment. Put an ordinary algorithm inside a model with limited information per cell and finite signal speed, then see which algorithms the proposed limits actually exclude. [Lloyd](https://arxiv.org/abs/quant-ph/9908043) · [Smith](https://alvyray.com/Papers/CA/UniversalCA_1D.pdf)

## 2026-11-22 · Choosing what counts as a computation

The first Lean result fixes one machine, with one finite transition table, across all input lengths. A verifier gets a second binary string, a proposed certificate. With an empty certificate it can perform exactly the original decision computation. Lean checked this inclusion of P in NP. Using the same input layout for both also gives us a fair test when we give physical devices the task.

Three experiments are taking shape. One gives a device questions *after* it has stored the data. One puts a communication channel between the two halves of an input. One asks an observer to distinguish a rare positive signal from silence. Each specifies the observer's access to the input as well as the resource being counted.
