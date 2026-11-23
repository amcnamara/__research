# Reading a local observer with one tape head

One fixed finite transition table can evaluate a radius-one rule at the center of a supplied row of $2t+1$ states. Its first halt occurs after exactly $(t+1)(t+2)$ transitions on the repository’s one-tape machine. The result is the observer's reading of the infinite line after $t$ local updates. The surrounding tape can contain arbitrary symbols past the row’s delimiter. [`sweep_once`, `read_cone` and `no_early_halt`](../PhysicalPnp/TapeSweep.lean)

For a local alphabet of size $k$, the machine allocates $k$ work symbols and $1+2(1+k+k^2)$ live control codes, independent of the row length. The head begins by scanning left to right. It replaces the first two symbols with delimiters and remembers their old states in finite control. On every subsequent symbol, it has the three old states needed for one update. It writes their result into the square it just read, keeps the two most recent old states and moves on. At the far delimiter it reverses direction. The outputs are now a contiguous row bounded by the new delimiters, with the head already on its first symbol. Scanning west requires the rule's arguments in reverse order, which matters even for a rule as simple as “copy the left neighbor.” Every cell outside the supplied data symbols retains its contents through the pass. [`sweep_once` and `sweep_outside`](../PhysicalPnp/TapeSweep.lean)

A pass over $n\geq2$ states takes $n+1$ transitions and leaves $n-2$ outputs. The last singleton takes two transitions to read its state and recognize the delimiter. Adding these costs over widths $2t+1,2t-1,\ldots,1$ gives the stated first halting time. The earlier list evaluator counted exactly $t^2$ applications of the local rule. The tape bound also charges reading the first two symbols of each contracting row, changing direction and reading the final state. Alternating tape sweeps are classical. Poupet gives the general time-times-space upper bound for simulation of finite one-dimensional cellular automata by a one-tape Turing machine. [Previous cone evaluator](../PhysicalPnp/Locality.lean) · [Poupet, Proposition 5](https://www.lirmm.fr/~poupet/recherche/files/RR-06.pdf)

## Two input interfaces

- `prepared_device` accepts the $2t+1$ states obtained from the device’s origin-marked loader on $x$. Its clock starts with those work symbols on the tape. The machine discovers when to stop from the shrinking row itself.
- `binary_cone` starts with the ordinary binary input layout. It applies a fixed map from bits to local states during the first scan. It covers a word that itself supplies the full cone, with one bit selecting each state. [Both machine interfaces](../PhysicalPnp/TapeSweep.lean)

For an arbitrary device deadline $p(|x|)$, the raw word can have a different length and content from its cone. A second construction computes the deadline on that raw tape, preserves its marks, and folds the two sides of the cone together. Its clock includes preparation, the origin and delimiter, and all sweeps through readout. The construction applies equally to a public word followed by a certificate. [Raw-input loader and class equivalences](cone-loader.md)

## An asymmetric rule as a control

For the five bits $1,0,0,0,0$, copying the left neighbor twice makes the center true. Starting on the first bit, the observed head positions were $0,1,2,3,4,5,4,3,2,1,2,3,3$. The first twelve configurations had live controls. The thirteenth held a true halt after twelve transitions. Exhaustive execution also checked every one of the 256 Boolean radius-one rules against the list evaluator on every binary cone through depth three. All 43,520 runs were live one transition before the predicted deadline and halted with the expected answer at that deadline. The following code reproduces the asymmetric trace.

```lean
import PhysicalPnp.TapeSweep
open PhysicalPnp PhysicalPnp.TapeSweep

#eval (List.range 13).map fun step =>
  let M := binaryMachine finTwoEquiv.symm (fun l _ _ => l) id id
  let c := M.run (M.initial [true,false,false,false,false] []) step
  (c.pos, match c.control with | .live _ => none | .halt b => some b)
```
