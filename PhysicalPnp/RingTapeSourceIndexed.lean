import PhysicalPnp.RingTapeSourcePort

/-! A rank requires only three nested loops over raw bit positions. The last-occurrence
test and its rank increment are phrased using actual sign positions on the tape. -/
namespace PhysicalPnp.RingTapeSource.Machine
open BinarySATGrammar

def item (q : State) (w : Word) (i : ℕ) :=
  event ((w.take i).foldl advance q) (high w i) (w.drop (i+1))

theorem events_map (q : State) (w : Word) :
    events q w=(List.range w.length).map (item q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    change event q b w :: events (advance q b) w = _ :: _
    rw [ih]
    congr 1

def keyAt (w : Word) (i : ℕ) : Option ℕ :=
  if signSlot (role w i) then some (remaining w (i+1)) else none

theorem item_key (w : Word) (i : ℕ) : (item .top w i).key=keyAt w i := by
  unfold item keyAt role
  cases (w.take i).foldl advance .top <;> rfl

def Later (w : Word) (v bound stop : ℕ) :=
  ∃i, i<stop ∧ bound< i ∧ keyAt w i=some v

theorem later_succ (w : Word) (v k j : ℕ) :
    Later w v k (j+1) ↔ Later w v k j ∨ k<j ∧ keyAt w j=some v := by
  constructor
  · rintro ⟨i,hi,between,key⟩
    by_cases e:i=j
    · exact .inr (e ▸ And.intro between key)
    · exact .inl ⟨i,by omega,between,key⟩
  · rintro (⟨i,hi,h,key⟩|⟨h,key⟩)
    · exact ⟨i,by omega,h,key⟩
    · exact ⟨j,by omega,h,key⟩

def laterList (es : List Event) (v j : ℕ) := v∈(es.drop (j+1)).filterMap Event.key

private theorem later_eq (w : Word) (v j : ℕ) :
    laterList (events .top w) v j ↔ Later w v j w.length := by
  simp only [laterList,events_map,←List.map_drop,List.filterMap_map,List.mem_filterMap,
    List.mem_drop_iff_getElem,List.length_range,List.getElem_range,Function.comp_apply,item_key, Later]
  constructor
  · rintro ⟨k,⟨i,hi,eq⟩,hk⟩
    exact ⟨k,by omega,by omega,hk⟩
  · rintro ⟨i,hi,between,key⟩
    exact ⟨i,⟨i-(j+1),by omega,by omega⟩,key⟩

def pulseAt (es : List Event) (v j : ℕ) : Word :=
  match es[j]?.bind Event.key with
  | none => []
  | some u => if u∉(es.drop (j+1)).filterMap Event.key ∧ v∈(es.drop (j+1)).filterMap Event.key
              then [true] else []

def iterate (n : ℕ) (f : ℕ→Word) := (List.range n).flatMap f

theorem iterate_succ (n : ℕ) (f : ℕ→Word) : iterate (n+1) f=iterate n f++f n := by
  simp [iterate,List.range_succ]

theorem pulse_sum (es : List Event) (v : ℕ) :
    iterate es.length (pulseAt es v)=List.replicate (rankCount v (es.filterMap Event.key)) true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have shift (j : ℕ) : pulseAt (e::es) v (j+1)=pulseAt es v j := rfl
    change (List.range (es.length+1)).flatMap _=_
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    change pulseAt (e::es) v 0 ++ (List.range es.length).flatMap (fun j=>pulseAt (e::es) v (j+1))=_
    simp only [shift]
    rw [show (List.range es.length).flatMap (pulseAt es v)=_ from ih]
    cases e with
    | quiet | control => rfl
    | name a b =>
      let ks:=es.filterMap Event.key
      change (if a∉ks ∧ v∈ks then [true] else []) ++ List.replicate (rankCount v ks) true=
        List.replicate ((if a∉ks ∧ v∈ks then 1 else 0)+rankCount v ks) true
      split <;> simp [List.replicate_add]

theorem pulse_iff (w : Word) (v j : ℕ) (h : j<w.length) :
    pulseAt (events .top w) v j=
      match keyAt w j with
      | none => []
      | some u => if u∉((events .top w).drop (j+1)).filterMap Event.key ∧
                     v∈((events .top w).drop (j+1)).filterMap Event.key then [true] else [] := by
  have lookup : (events .top w)[j]?=some (item .top w j) := by simp [events_map,h]
  unfold pulseAt
  rw [lookup]
  change (match (item .top w j).key with | none=>_ | some u=>_)=_
  rw [item_key]

theorem later_iff (w : Word) (v j : ℕ) : v∈((events .top w).drop (j+1)).filterMap Event.key ↔
    Later w v j w.length := later_eq w v j

theorem full_rank (w : Word) (i : ℕ) (hi : i<w.length) (name : signSlot (role w i)=true) :
    let v:=remaining w (i+1)
    iterate w.length (pulseAt (events .top w) v)=
      List.replicate (((events .top w).filterMap Event.key).dedup.idxOf v) true := by
  let es:=events .top w
  have size : es.length=w.length := by simp [es,events_map]
  have mem : remaining w (i+1)∈es.filterMap Event.key := by
    apply List.mem_filterMap.mpr
    refine ⟨item .top w i,?_,?_⟩
    · simp [es,events_map,List.mem_map];exact ⟨i,hi,rfl⟩
    · simp [item_key,keyAt,name]
  dsimp only
  rw [←size,pulse_sum,rankCount_eq,if_pos mem]

end PhysicalPnp.RingTapeSource.Machine
