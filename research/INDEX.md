# Research index

The unit of evidence here is a theorem with its hypotheses. Module paths and declaration names are search keys. The companion notes record the physical interpretation, counterexamples and sources.

| Route | Working question | Evidence or next obligation |
| --- | --- | --- |
| Machine model | Which quantifiers make a physical bound relevant to uniform P and NP? | `PhysicalPnp/Machine.lean` defines `InP`, `InNP` and `PEqualsNP` on a finite-table deterministic tape machine. `p_subset_np` uses the empty certificate. |
| Finite universe | Can a bounded set of observed answers determine asymptotic membership? | [Finite-data counterexample](finite-observation.md). `finite_observation_linear` hardwires a table in a tape machine with clock n+1. `finite_samples` also constructs a compatible language outside NP by diagonalization. |
| Locality | Do finite cell capacity and signal speed admit every uniform polynomial-time decider? | [Construction and transfer](locality.md). `origin_output` returns a tape result at the origin in 2t + 1 ticks. `contract_cone` counts t² finite updates. `local_lower_bound_separates` gives the missing universal lower-bound condition. |
| Capacity | Which future queries force an exponentially large summary or memory? | [Counts, area assumption and probe bounds](capacity.md). `projected_fits_iff` and `indexed_projection_fits_iff` distinguish arbitrary predicates from short descriptions. `projected_area_lower_bound` transfers a stated entropy cap. `one_probe_cell_bound` and `linear_cell_reader` quantify the cost of imposing a deadline. |
| Transmission | Can a communication lower bound survive reverse signalling or preloading? | [Proof and sources](transmission.md). `protocol_exists_iff` characterizes one feedback and one reply for pinned CNF. `description_bound` and `send_input` cap the single-cut argument in ordinary input bits. |
| Precision | When does a one-bit decision itself require many measurements? | [Observation models and their thresholds](precision.md). `sat_shot_budget_iff`, `sat_fraction_precision_iff` and `amplify_satRate` use the same statistic with three different interfaces. `spread_floor_of_cap` identifies the extra assumption needed for a spread floor. |
| Representation | Does a rare satisfying signal measure difficulty invariantly under a cheap rewrite? | [Forced-variable test](precision.md#keeping-every-solution-while-changing-the-measured-rate). `modelsEquiv` and `satRate_pad` preserve every witness and divide its family's satisfying fraction by 2^k with k added unit clauses. |
