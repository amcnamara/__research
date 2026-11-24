import PhysicalPnp.ClauseSyndromeTransversal

/-! Binary basis exchange for a public mixed-column certificate. Each
temporary column belongs to the span of the two rails of its own cell.
If the temporary columns span the whole measured space, restore one physical
rail per cell while keeping that span. Every future target then has a Gaussian
writer on the fixed installation. -/
namespace PhysicalPnp.ClauseSyndrome.Transversal

open scoped symmDiff

inductive Hint | left | right | both
deriving DecidableEq, Repr

abbrev Input (r : ℕ) := Cell r × Hint

def mixed (p : Input r) : Signal r :=
  match p.2 with
  | .left => p.1.left
  | .right => p.1.right
  | .both => p.1.left ∆ p.1.right

theorem span_perm {xs ys : List (Signal r)} (h : xs.Perm ys) : span xs=span ys :=
  Finset.Subset.antisymm (span_le (fun a ha=>generator _ a (h.mem_iff.mp ha)))
    (span_le (fun a ha=>generator _ a (h.mem_iff.mpr ha)))

private theorem cons_subset (a b : Signal r) (xs : List (Signal r)) (h : a∈span (b::xs)) :
    span (a::xs) ⊆ span (b::xs) := by
  apply span_le
  intro t ht
  rcases List.mem_cons.mp ht with rfl|m
  · exact h
  · exact sub_span _ _ (generator xs t m)

/-- A single exchange test on left decides which physical rail to keep.
This requires both physical alternatives to lie in the current span. -/
theorem exchange (p : Input r) (xs : List (Signal r))
    (left : p.1.left∈span (mixed p::xs)) (right : p.1.right∈span (mixed p::xs)) :
    span (Rails.column (p.1,gauss xs p.1.left)::xs)=span (mixed p::xs) := by
  cases h : gauss xs p.1.left with
  | false =>
    change span (p.1.left::xs)=span (mixed p::xs)
    apply Finset.Subset.antisymm (cons_subset _ _ _ left)
    apply cons_subset
    rcases (mem_span_cons ..).mp left with inside|other
    · exact False.elim (Bool.noConfusion (h.symm.trans ((gauss_iff xs p.1.left).mpr inside)))
    · exact (mem_span_cons ..).mpr (Or.inr (by rwa [symmDiff_comm]))
  | true =>
    change span (p.1.right::xs)=span (mixed p::xs)
    apply Finset.Subset.antisymm (cons_subset _ _ _ right)
    apply cons_subset
    have known := (gauss_iff xs p.1.left).mp h
    obtain ⟨c,k⟩ := p
    cases k with
    | left => exact sub_span _ _ known
    | right => exact generator _ _ List.mem_cons_self
    | both => exact span_add _ _ _ (sub_span _ _ known) (generator _ _ List.mem_cons_self)

def exchangeRun (prev : List (Signal r)) : List (Input r) → Counted (List (Cell r×Bool))
  | [] => ⟨[],0⟩
  | p::ps =>
    let others := ps.map mixed ++ prev
    let chosen := (p.1,gauss others p.1.left)
    let next := exchangeRun (Rails.column chosen::prev) ps
    ⟨chosen::next.value,next.calls+1⟩

@[simp] theorem exchange_cells (ps : List (Input r)) (prev : List (Signal r)) :
    (exchangeRun prev ps).value.map Prod.fst=ps.map Prod.fst := by
  induction ps generalizing prev with
  | nil => rfl
  | cons p ps ih => simp [exchangeRun,ih]

@[simp] theorem exchange_calls (ps : List (Input r)) (prev : List (Signal r)) :
    (exchangeRun prev ps).calls=ps.length := by
  induction ps generalizing prev with
  | nil => rfl
  | cons p ps ih => simp [exchangeRun,ih]

def Ready (ps : List (Input r)) (prev : List (Signal r)) :=
  ∀p∈ps,p.1.left∈span (ps.map mixed++prev) ∧ p.1.right∈span (ps.map mixed++prev)

theorem exchange_span (ps : List (Input r)) (prev : List (Signal r)) (good : Ready ps prev) :
    span ((exchangeRun prev ps).value.map Rails.column++prev)=span (ps.map mixed++prev) := by
  induction ps generalizing prev with
  | nil => rfl
  | cons p ps ih =>
    let others := ps.map mixed++prev
    let chosen := (p.1,gauss others p.1.left)
    let a := Rails.column chosen
    have here := good p List.mem_cons_self
    have step : span (a::others)=span (mixed p::others) := exchange p others here.1 here.2
    have swap (vs : List (Signal r)) : span (vs++a::prev)=span (a::vs++prev) :=
      span_perm List.perm_middle
    have next : span (ps.map mixed++a::prev)=span (mixed p::others) := (swap _).trans step
    have rem : Ready ps (a::prev) := by
      intro q hq
      rw [next]
      exact good q (List.mem_cons_of_mem _ hq)
    change span (a::(exchangeRun (a::prev) ps).value.map Rails.column++prev)=span (mixed p::others)
    exact (swap _).symm.trans ((ih (a::prev) rem).trans next)

def prepare (ps : List (Input r)) : Option (List (Cell r×Bool)) :=
  let ys := ps.map mixed
  if (columns (ps.map Prod.fst)).all (gauss ys) then some (exchangeRun [] ps).value else none

private theorem ready_iff (ps : List (Input r)) :
    (columns (ps.map Prod.fst)).all (gauss (ps.map mixed))=true ↔ Ready ps [] := by
  simp only [List.all_eq_true,gauss_iff,Ready,List.append_nil]
  constructor
  · intro h p hp
    have mem : p.1∈ps.map Prod.fst := List.mem_map_of_mem hp
    exact ⟨h _ (List.mem_flatMap.mpr ⟨p.1,mem,by simp⟩),
      h _ (List.mem_flatMap.mpr ⟨p.1,mem,by simp⟩)⟩
  · intro h a ha
    obtain ⟨c,hc,atCell⟩ := List.mem_flatMap.mp ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    rcases (by simpa using atCell : a=p.1.left ∨ a=p.1.right) with rfl|rfl
    · exact (h p hp).1
    · exact (h p hp).2

theorem prepare_iff (ps : List (Input r)) : (prepare ps).isSome=true ↔
    span (columns (ps.map Prod.fst)) ⊆ span (ps.map mixed) := by
  simp only [prepare]
  split
  · have all := List.all_eq_true.mp ‹_›
    simp only [Option.isSome_some,true_iff]
    exact span_le (fun a ha=>(gauss_iff ..).mp (all a ha))
  · have no := ‹¬_›
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    exact fun sub=>no (List.all_eq_true.mpr (fun a ha=>(gauss_iff ..).mpr (sub (generator _ a ha))))

theorem prepare_sound (ps : List (Input r)) (out : List (Cell r×Bool)) (ok : prepare ps=some out) :
    out.map Prod.fst=ps.map Prod.fst ∧ covers out=true := by
  simp only [prepare] at ok
  split at ok
  next h =>
    obtain rfl := Option.some.inj ok
    refine ⟨exchange_cells ..,(covers_iff _).mpr ?_⟩
    rw [exchange_cells]
    have full := (prepare_iff ps).mp (by simp [prepare,h])
    have same := exchange_span ps [] ((ready_iff ps).mp h)
    simp only [List.append_nil] at same
    rw [same]
    exact full
  next => contradiction

/-- A deterministic test with no supplied advice. The temporary XOR is used
only during setup and every returned orientation uses physical rails. -/
def xorPrepare (cs : List (Cell r)) := prepare (cs.map (fun c=>(c,Hint.both)))

end PhysicalPnp.ClauseSyndrome.Transversal
