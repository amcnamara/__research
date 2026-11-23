# Research index

The unit of evidence here is a theorem with its hypotheses. Module paths and declaration names are search keys. The companion notes record the physical interpretation, counterexamples and sources.

| Route | Working question | Evidence or next obligation |
| --- | --- | --- |
| Machine model | Which quantifiers make a physical bound relevant to uniform P and NP? | `PhysicalPnp/Machine.lean` defines `InP`, `InNP` and `PEqualsNP` on a finite-table deterministic tape machine. `p_subset_np` uses the empty certificate. |
| Locality | Does finite density and signal speed preserve ordinary polynomial-time computations? | Compile a machine into a finite-state radius-one line, return its answer to a fixed observer and account for the finite causal region. |
| Capacity | Which future queries force an exponentially large summary? | Vary the number of witness coordinates available to the observer. |
| Transmission | Can a communication lower bound survive reverse signalling or preloading? | [Proof and sources](transmission.md). `protocol_exists_iff` characterizes one feedback and one reply for pinned CNF. `description_bound` and `send_input` cap the single-cut argument in ordinary input bits. |
| Precision | When does a one-bit decision itself require very many measurements? | Compare robust coordinate readout and a device exposing only independent witness samples. |
