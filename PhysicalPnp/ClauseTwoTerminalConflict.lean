import PhysicalPnp.ClauseTwoTerminalConflictPath

/-! Branch only when a returned undirected path uses both alternatives of
the same indexed switch. Each allowed installation excludes one of those
rails. A successful first branch suppresses evaluation of the second. -/
namespace PhysicalPnp.ClauseTwoTerminal.Conflict

open ClauseSyndrome (Choice reading)

def clash (P : Public) (u : Mask P) :=
  (List.finRange P.switches.length).find? (fun j=>decide ((j,false)∈u ∧ (j,true)∈u))

theorem clash_hit (P : Public) (u : Mask P) (i : Fin P.switches.length) (hit : clash P u=some i) :
    (i,false)∈u ∧ (i,true)∈u := by
  simpa using List.find?_some (p:=fun j=>decide ((j,false)∈u ∧ (j,true)∈u)) hit

theorem clash_none (P : Public) (u : Mask P) : clash P u=none ↔ Safe P u := by
  simp [clash,List.find?_eq_none,Safe]

def Feasible (P : Public) (a : Mask P) := ∃u⊆a,Safe P u ∧ flux P u=P.target

theorem split_iff (P : Public) (a : Mask P) (i : Fin P.switches.length) :
    Feasible P a ↔ Feasible P (a.erase (i,false)) ∨ Feasible P (a.erase (i,true)) := by
  constructor
  · rintro ⟨u,sub,ok,eq⟩
    by_cases left:(i,false)∈u
    · exact Or.inr ⟨u,Finset.subset_erase.mpr ⟨sub,fun right=>ok i ⟨left,right⟩⟩,ok,eq⟩
    · exact Or.inl ⟨u,Finset.subset_erase.mpr ⟨sub,left⟩,ok,eq⟩
  · rintro (⟨u,hu,ok,eq⟩|⟨u,hu,ok,eq⟩) <;> exact ⟨u,hu.trans (Finset.erase_subset ..),ok,eq⟩

inductive Decision (P : Public)
  | reject
  | witness (u : Mask P)
  | conflict (i : Fin P.switches.length)

def inspect (P : Public) (a : Mask P) : Job (Decision P) :=
  let path := route P a
  let outcome := match path.value with
    | none => .reject
    | some u => match clash P u with
      | none => .witness u
      | some i => .conflict i
  ⟨outcome,path.probes,path.work+12*(P.switches.length+1)^2⟩

theorem inspect_no (P : Public) (a : Mask P) (h : (inspect P a).value=.reject) : ¬Feasible P a := by
  rintro ⟨u,sub,_,eq⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ((route_complete ..).mpr ⟨u,sub,eq⟩)
  cases hc:clash P v <;> simp [inspect,hv,hc] at h

theorem inspect_yes (P : Public) (a u : Mask P) (h : (inspect P a).value=.witness u) :
    u⊆a ∧ Safe P u ∧ flux P u=P.target := by
  cases rt:(route P a).value with
  | none => simp [inspect,rt] at h
  | some v =>
    cases cl:clash P v with
    | none =>
      simp [inspect,rt,cl] at h
      exact h ▸ ⟨(route_sound P a v rt).1,(clash_none ..).mp cl,(route_sound P a v rt).2⟩
    | some i => simp [inspect,rt,cl] at h

theorem inspect_conflict (P : Public) (a : Mask P) (i : Fin P.switches.length)
    (h : (inspect P a).value=.conflict i) :
    ∃u,(route P a).value=some u ∧ u⊆a ∧ flux P u=P.target ∧ (i,false)∈u ∧ (i,true)∈u := by
  cases rt:(route P a).value with
  | none => simp [inspect,rt] at h
  | some v =>
    cases cl:clash P v with
    | none => simp [inspect,rt,cl] at h
    | some j =>
      simp [inspect,rt,cl] at h
      exact ⟨v,rfl,(route_sound P a v rt).1,(route_sound P a v rt).2,h ▸ clash_hit P v j cl⟩

def paired (P : Public) (a : Mask P) : Finset (Fin P.switches.length) :=
  Finset.univ.filter fun j=>(j,false)∈a ∧ (j,true)∈a

theorem paired_erase (P : Public) (a : Mask P) (i : Fin P.switches.length) (b : Bool) :
    paired P (a.erase (i,b))=(paired P a).erase i := by
  ext j; by_cases eq:j=i <;> cases b <;> simp [paired,eq,Ne.symm,eq_comm]

structure Result (P : Public) where
  value : Option (Mask P)
  nodes : ℕ
  probes : ℕ
  work : ℕ

def leaf (ans : Option (Mask P)) : Result P := ⟨ans,0,0,0⟩

def first (left : Result P) (right : Unit→Result P) : Result P :=
  if left.value.isSome then left else
    let r := right ()
    ⟨r.value,left.nodes+r.nodes,left.probes+r.probes,left.work+r.work⟩

theorem first_some (left : Result P) (right : Unit→Result P) :
    (first left right).value.isSome=true ↔ left.value.isSome=true ∨ (right ()).value.isSome=true := by
  unfold first; split <;> simp_all

def bill (q : Job (Decision P)) (v : Result P) : Result P :=
  ⟨v.value,1+v.nodes,q.probes+v.probes,q.work+v.work⟩

def node (P : Public) (a : Mask P) (next : Fin P.switches.length→Result P) : Result P :=
  let q := inspect P a
  bill q (match q.value with
    | .reject => leaf none
    | .witness u => leaf (some u)
    | .conflict i => next i)

def run (P : Public) : ℕ→Mask P→Result P
  | 0,a => node P a (fun _=>leaf none)
  | k+1,a => node P a fun i=>first (run P k (a.erase (i,false))) (fun _=>run P k (a.erase (i,true)))

theorem run_sound (P : Public) (k : ℕ) (a u : Mask P) (h : (run P k a).value=some u) :
    u⊆a ∧ Safe P u ∧ flux P u=P.target := by
  induction k generalizing a with
  | zero =>
    cases hs:(inspect P a).value with
    | reject => simp [run,node,hs,bill,leaf] at h
    | conflict i => simp [run,node,hs,bill,leaf] at h
    | witness v => simp [run,node,hs,bill,leaf] at h; exact h ▸ inspect_yes P a v hs
  | succ k ih =>
    cases hs:(inspect P a).value with
    | reject => simp [run,node,hs,bill,leaf] at h
    | witness v => simp [run,node,hs,bill,leaf] at h; exact h ▸ inspect_yes P a v hs
    | conflict i =>
      simp only [run,node,hs,bill] at h
      unfold first at h
      split at h <;>
        (obtain ⟨sub,ok,eq⟩:=ih _ h; exact ⟨sub.trans (Finset.erase_subset ..),ok,eq⟩)

theorem run_complete (P : Public) (k : ℕ) (a : Mask P) (room : (paired P a).card≤k) :
    (run P k a).value.isSome=true ↔ Feasible P a := by
  constructor
  · intro hit; obtain ⟨u,ok⟩:=Option.isSome_iff_exists.mp hit
    exact ⟨u,run_sound P k a u ok⟩
  · intro yes
    induction k generalizing a with
    | zero =>
      cases hs:(inspect P a).value with
      | reject => exact False.elim (inspect_no P a hs yes)
      | witness u => simp [run,node,hs,bill,leaf]
      | conflict i =>
        obtain ⟨_,_,sub,_,left,right⟩:=inspect_conflict P a i hs
        have mem : i∈paired P a := by simp [paired,sub left,sub right]
        exact False.elim ((Nat.not_lt_of_ge room) (Finset.card_pos.mpr ⟨i,mem⟩))
    | succ k ih =>
      cases hs:(inspect P a).value with
      | reject => exact False.elim (inspect_no P a hs yes)
      | witness u => simp [run,node,hs,bill,leaf]
      | conflict i =>
        obtain ⟨_,_,sub,_,left,right⟩:=inspect_conflict P a i hs
        have mem : i∈paired P a := by simp [paired,sub left,sub right]
        have small (b : Bool) : (paired P (a.erase (i,b))).card≤k := by
          rw [paired_erase,Finset.card_erase_of_mem mem]; omega
        simp only [run,node,hs,bill,first_some]
        exact ((split_iff P a i).mp yes).imp (ih _ (small false)) (ih _ (small true))

def report (P : Public) := run P P.switches.length Finset.univ

def solve (P : Public) := (report P).value.map (setting P)

theorem sound (P : Public) (ks : List Choice) (yes : solve P=some ks) : reading P.board ks=some P.target := by
  obtain ⟨u,hit,rfl⟩:=Option.map_eq_some_iff.mp yes
  have info := run_sound P _ _ u hit
  exact info.2.2 ▸ setting_read P u info.2.1

theorem complete (P : Public) : (solve P).isSome=true ↔ P.target∈ClauseSyndrome.outputs P.board := by
  have room : (paired P Finset.univ).card≤P.switches.length := by simpa using (paired P Finset.univ).card_le_univ
  have map_some : (solve P).isSome=(report P).value.isSome := by
    unfold solve; cases (report P).value <;> rfl
  rw [target_iff,map_some,report,run_complete P _ _ room]
  simp [Feasible]

end PhysicalPnp.ClauseTwoTerminal.Conflict
