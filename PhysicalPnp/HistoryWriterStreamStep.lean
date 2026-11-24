import PhysicalPnp.HistoryWriterStreamTape

/-! Each streaming instruction has an exact native cost, twice the distance
to the selected cursor plus two steps for the operation and return. -/
namespace PhysicalPnp.HistoryWriter.Stream.Tape

open ConeLoader
open private prefixTape extend from PhysicalPnp.BinarySATLiteralWriter

private theorem fetch [DecidableEq R] (G : Graph R Q) (start pc : Option Q)
    (x : Word) (b : Bank R) (r : Option R) (sel : target G pc=r) (m : Mode Q R) (c : Cell R)
    (act : found G pc (memory x b (at_ b r))=⟨.stay,.inl m,c⟩) :
    (table G start).run (live (memory x b) 0 (.seek pc)) (at_ b r+1)=
      live (Function.update (memory x b) (at_ b r:ℤ) c) (at_ b r) m := by
  have h := seek G start pc x b
  dsimp only at h
  rw [sel] at h
  rw [Table.run,h]
  simp [Table.step,table,live,sel,busy_memory,act,Direction.offset]

private theorem via_home [DecidableEq R] (G : Graph R Q) (start pc : Option Q)
    (x : Word) (b : Bank R) (r : Option R) (sel : target G pc=r) (cont : Option (Option Q))
    (c : Cell R) (act : found G pc (memory x b (at_ b r))=⟨.stay,.inl (.home cont),c⟩)
    (same : c.origin=(memory x b (at_ b r)).origin) :
    (table G start).run (live (memory x b) 0 (.seek pc)) (2*at_ b r+2)=
      ⟨0,resume cont,Function.update (memory x b) (at_ b r:ℤ) c⟩ := by
  let v:=at_ b r
  rw [show 2*at_ b r+2=(v+1)+(v+1) by dsimp [v]; omega,Table.run_add,fetch G start pc x b r sel _ c act]
  apply home
  intro j
  by_cases h : j=(at_ b r:ℤ)
  · subst j; rw [Function.update_self,same]; rfl
  · simp [Function.update_of_ne h,memory]

private theorem run_head (P : Table Q A) (c : Frame Q A) (t : ℕ) :
    P.run c (t+1)=P.run (P.step c) t := by
  simpa only [Nat.one_add,Table.run] using P.run_add c 1 t

private theorem erase [DecidableEq R] (G : Graph R Q) (start pc : Option Q) (r : R)
    (x : Word) (b : Bank R) (i : ℕ) (lo : i≤b.reg r) (hi : b.reg r≤i+1) :
    (table G start).run (live (memory x b) i (.erase r pc)) (i+1) =
      live (memory x (set b r 0)) 0 (.seek pc) := by
  induction i generalizing b with
  | zero =>
    simp only [Table.run,Table.step,table,live,memory,Int.natCast_zero,decide_true,if_true,
      Direction.offset,add_zero]
    congr 1
    exact erase_marker x b r 0 lo hi
  | succ i ih =>
    rw [run_head]
    have st : (table G start).step (live (memory x b) ((i+1:ℕ):ℤ) (.erase r pc))=
        live (memory x (set b r (i+1))) i (.erase r pc) := by
      simp only [Table.step,live,table]
      rw [if_neg (by simp [memory]; omega)]
      congr 1
      · simp [Direction.offset]
      · exact erase_marker x b r (i+1) lo hi
    rw [st]
    simpa [set,Function.update_idem] using ih (set b r (i+1)) (by simp [set]) (by simp [set])

theorem instruction [DecidableEq R] (G : Graph R Q) (start : Option Q) (q : Q) (x : Word) (b : Bank R) :
    let z:=next x b (G q)
    (table G start).run (live (memory x b) 0 (.seek (some q))) (2*at_ b (target G (some q))+2) =
      live (memory x z.2) 0 (.seek z.1) := by
  cases op : G q with
  | emit bit p =>
    have sel : target G (some q)=none := by simp [target,op]
    have h := via_home G start (some q) x b none sel (some p)
      {(memory x b b.out.length) with out:=.bit bit} (by simp [found,op,at_]) rfl
    simp only [at_] at h
    rw [append_bit x b bit] at h
    simpa [sel,next,op,live,resume] using h
  | point r choose =>
    have sel : target G (some q)=some r := by simp [target,op]
    cases ans : choose (view x b r) with
    | stay p =>
      have h := via_home G start (some q) x b (some r) sel (some p) (memory x b (b.reg r))
        (by simp [found,op,at_,read_view,ans]) rfl
      simpa [sel,next,op,ans,at_,live,resume] using h
    | bump p =>
      have h := via_home G start (some q) x b (some r) sel (some p) (mark (memory x b (b.reg r)) r true)
        (by simp [found,op,at_,read_view,ans]) rfl
      simp only [at_] at h
      rw [bump_marker x b r] at h
      simpa [sel,next,op,ans,at_,live,resume] using h
    | reset p =>
      have h := fetch G start (some q) x b (some r) sel (.erase r p) (memory x b (b.reg r))
        (by simp [found,op,at_,read_view,ans])
      simp only [at_,Function.update_eq_self] at h
      simp only [sel,at_,op,next,ans]
      rw [show 2*b.reg r+2=(b.reg r+1)+(b.reg r+1) by omega,Table.run_add,h]
      exact erase G start p r x b _ le_rfl (Nat.le_succ _)

theorem finish [DecidableEq R] (G : Graph R Q) (start : Option Q) (x : Word) (b : Bank R) :
    let endTape := Function.update (memory x b) (b.out.length:ℤ) {(memory x b b.out.length) with out:=.delimiter}
    (table G start).run (live (memory x b) 0 (.seek none)) (2*b.out.length+2)=⟨0,.inr true,endTape⟩ ∧
      (fun j=>(endTape j).out)=layout b.out [] := by
  refine ⟨via_home G start none x b none rfl none _ rfl rfl,?_⟩
  have h := extend (b.out.map Mark.bit) .delimiter
  simp only [List.length_map] at h
  funext j
  change (Function.update (memory x b) (b.out.length:ℤ) _ j).out=_
  have format : layout b.out [] j = prefixTape (b.out.map Mark.bit ++ [.delimiter]) j := by
    simp [layout,prefixTape]
  rw [format,h]
  by_cases eq : j=(b.out.length:ℤ) <;> simp [Function.update_apply,eq,memory]

end PhysicalPnp.HistoryWriter.Stream.Tape
