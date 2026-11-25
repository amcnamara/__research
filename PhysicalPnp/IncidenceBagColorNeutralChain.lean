import PhysicalPnp.IncidenceBagColorNeutralBarrier

/-! Replace the shared truth spin in the repeated tautology by m copies on
an open chain. Each private palette still pays the original normalized row
energy, and adjacent truth copies pay a unit when they disagree. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Chain

abbrev Cell := Bool × Barrier.Row
abbrev State (m : ℕ) := Fin m→Cell

def cellCost (z : Cell) := Barrier.cost z.1 z.2
def canonical (b : Bool) : Cell := (b,extendRow Barrier.clause (Barrier.bits b))
def ground (m : ℕ) (b : Bool) : State m := fun _=>canonical b

@[simp] theorem canonical_cost (b : Bool) : cellCost (canonical b)=0 :=
  (Energy.row_zero ..).mpr (preferred_model _ _ (Barrier.clause_true _))

/-- Positive-size open chains have one bond indexed by each strict
predecessor of the final site. The pair is (i,i+1). -/
def ends (i : Fin n) : Fin (n+1) × Fin (n+1) := (i.castSucc,i.succ)

def walls : {m : ℕ} → Bits m → ℕ
  | 0,_=>0
  | n+1,bits=>∑i : Fin n,if bits (ends i).1=bits (ends i).2 then 0 else 1

theorem walls_constant (m : ℕ) (b : Bool) : walls (fun _ : Fin m=>b)=0 := by cases m <;> simp [walls]

theorem walls_zero (a : Bits (n+1)) : walls a=0 ↔ ∀i,a i=a 0 := by
  change (∑i : Fin n,if a i.castSucc=a i.succ then 0 else 1)=0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>Nat.zero_le _)]
  constructor
  · intro h i
    induction i using Fin.induction with
    | zero=>rfl
    | succ j ih=>
      have v:=h j (Finset.mem_univ _)
      have e:a j.castSucc=a j.succ:=by by_contra! no; simp [no] at v
      exact e.symm.trans ih
  · intro h i _
    simp [h i.castSucc,h i.succ]

def energy (s : State m) : ℕ := (∑i,cellCost (s i))+walls (fun i=>(s i).1)

@[simp] theorem ground_zero (m : ℕ) (b : Bool) : energy (ground m b)=0 := by
  simp only [energy,ground,canonical_cost,Finset.sum_const_zero,Nat.zero_add]
  exact walls_constant m b

def rowOrder (m : ℕ) : Fin m ≃ Barrier.Slot m := finCongr (by simp [Barrier.formula])

def fromShared (z : Barrier.Record m) : State m := fun i=>(z.1,z.2 (rowOrder m i))

/-- Restricting the copies to a common truth value exactly recovers the
previous Hamiltonian on every private palette configuration. -/
theorem shared_energy (z : Barrier.Record m) : energy (fromShared z)=Barrier.energy z := by
  simp only [energy,fromShared,walls_constant,Nat.add_zero]
  exact (rowOrder m).sum_comp (fun j=>Barrier.cost z.1 (z.2 j))

@[simp] theorem same_ground (m : ℕ) (b : Bool) : fromShared (Barrier.base m b)=ground m b := rfl

theorem zero_iff (s : State (n+1)) : energy s=0 ↔ s=ground (n+1) (s 0).1 := by
  constructor
  · intro z
    obtain ⟨rows,edges⟩:=Nat.add_eq_zero_iff.mp z
    have equal:=(walls_zero _).1 edges
    have each:=Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>Nat.zero_le _) |>.mp rows
    funext i
    have agree : (s i).1=(s 0).1:=equal i
    have p:=preferred_unique _ _ _ ((Energy.row_zero ..).mp (each i (Finset.mem_univ _)))
    exact Prod.ext agree (p.trans (congrArg (fun b=>extendRow Barrier.clause (Barrier.bits b)) agree))
  · intro eq
    exact eq.symm ▸ ground_zero (n+1) (s 0).1

def truthProjection (n : ℕ) : {s : State (n+1) // energy s=0} ≃ Bool where
  toFun s:=(s.val 0).1
  invFun b:=⟨ground (n+1) b,ground_zero ..⟩
  left_inv s:=Subtype.ext ((zero_iff s.val).mp s.property).symm
  right_inv _:=rfl

theorem ground_count (m : ℕ) (pos : 0<m) : Fintype.card {s : State m // energy s=0}=2 := by
  cases m with | zero=>omega | succ n=>exact Fintype.card_congr (truthProjection n)

theorem source_value (s : State (n+1)) (z : energy s=0) (i : Fin (n+1)) :
    (s i).1=truthProjection n ⟨s,z⟩ := by
  have h:=congrArg (fun x : Cell=>x.1) (congrFun ((zero_iff s).mp z) i)
  exact h

/-- A physical write changes exactly one truth coordinate or exactly one
palette coordinate at the selected row, allowing a write of its old value. -/
abbrev Change := Bool ⊕ Barrier.Edit
abbrev Op (m : ℕ) := Fin m × Change

def update (z : Cell) : Change→Cell
  | .inl b=>(b,z.2)
  | .inr (i,v)=>(z.1,Function.update z.2 i v)

def step (s : State m) (o : Op m) : State m := Function.update s o.1 (update (s o.1) o.2)

@[simp] theorem step_here (s : State m) (j : Fin m) (op : Change) : step s (j,op) j=update (s j) op :=
  Function.update_self ..
@[simp] theorem step_other (s : State m) (j l : Fin m) (op : Change) (apart:l≠j) :
    step s (j,op) l=s l := Function.update_of_ne apart ..

def finish (s : State m) : List (Op m)→State m
  | []=>s
  | o::os=>finish (step s o) os

def peak (s : State m) : List (Op m)→ℕ
  | []=>energy s
  | o::os=>max (energy s) (peak (step s o) os)

private def localFinish (z : Cell) : List Change→Cell
  | []=>z
  | o::os=>localFinish (update z o) os

private def localPeak (z : Cell) : List Change→ℕ
  | []=>cellCost z
  | o::os=>max (cellCost z) (localPeak (update z o) os)

def rowRoute : List Change := Barrier.prepare.map Sum.inr ++ .inl true :: Barrier.release.map Sum.inr

private theorem row_spec : localFinish (canonical false) rowRoute=canonical true ∧
    localPeak (canonical false) rowRoute=2 ∧ rowRoute.length=9 := by decide +kernel

def prefixBits (m cut : ℕ) : Bits m := fun i=>decide (i.val<cut)

/-- Only a bond straddling the prefix endpoint can contribute, even when
the endpoint is either end of the chain. -/
theorem prefix_wall (m cut : ℕ) : walls (prefixBits m cut)≤1 := by
  cases m with
  | zero=>exact Nat.zero_le 1
  | succ n=>
    let f (i : Fin n) : ℕ:=if prefixBits (n+1) cut i.castSucc=prefixBits (n+1) cut i.succ then 0 else 1
    have location (i : Fin n) : f i=if i.val+1=cut then 1 else 0 := by
      simp only [f,prefixBits,Fin.coe_castSucc,Fin.val_succ]
      split <;> split <;> simp_all <;> omega
    change (∑i,f i)≤1
    by_cases found:∃j : Fin n,j.val+1=cut
    · obtain ⟨j,hj⟩:=found
      have same (i : Fin n) : f i=if i=j then 1 else 0 := by
        rw [location]; by_cases eq:i=j
        · subst i; simp [hj]
        · have other:i.val+1≠cut:=fun bad=>eq (Fin.ext (by omega)); simp [eq,other]
      simp [same]
    · have each (i : Fin n) : f i=0 := by rw [location,if_neg (fun yes=>found ⟨i,yes⟩)]
      simp [each]

def front (m cut : ℕ) : State m := fun i=>canonical (prefixBits m cut i)

private def stage (j : Fin m) (z : Cell) : State m := fun i=>
  if i.val<j.val then canonical true else if i=j then z else canonical false

private theorem stage_truth (j : Fin m) (z : Cell) :
    (fun i=>(stage j z i).1)=prefixBits m (j.val+z.1.toNat) := by
  funext i
  rcases z with ⟨b,r⟩
  cases b <;> by_cases h:i.val<j.val <;> by_cases eq:i=j <;>
    simp [stage,prefixBits,canonical,h,eq] <;> omega

private theorem stage_energy (j : Fin m) (z : Cell) : energy (stage j z)≤cellCost z+1 := by
  have terms (i : Fin m) : cellCost (stage j z i)=if i=j then cellCost z else 0 := by
    by_cases eq:i=j
    · subst i; simp [stage]
    · by_cases h:i.val<j.val <;> simp [eq,stage,h]
  unfold energy
  rw [stage_truth]
  simpa only [terms,Finset.sum_ite_eq',Finset.mem_univ,if_true] using
    (Nat.add_le_add_left (prefix_wall m (j.val+z.1.toNat)) (cellCost z))

private theorem stage_step (j : Fin m) (z : Cell) (o : Change) : step (stage j z) (j,o)=stage j (update z o) := by
  funext i
  by_cases eq:i=j
  · subst i; simp [stage]
  · by_cases h:i.val<j.val <;> simp [eq,stage,h]

private def group (j : Fin m) (xs : List Change) : List (Op m) := xs.map (fun a=>(j,a))

private theorem group_spec (j : Fin m) (z : Cell) (xs : List Change) :
    finish (stage j z) (group j xs)=stage j (localFinish z xs) ∧
    peak (stage j z) (group j xs)≤localPeak z xs+1 := by
  induction xs generalizing z with
  | nil=>exact ⟨rfl,stage_energy j z⟩
  | cons a as ih=>
    obtain ⟨e,b⟩:=ih (update z a)
    simp only [group,List.map_cons,finish,peak,localFinish,localPeak,stage_step]
    refine ⟨e,max_le ?_ ?_⟩
    · exact (stage_energy j z).trans (Nat.add_le_add_right (le_max_left ..) 1)
    · exact b.trans (Nat.add_le_add_right (le_max_right ..) 1)

private theorem stage_false (j : Fin m) : stage j (canonical false)=front m j.val := by
  funext i
  by_cases eq:i=j <;> by_cases h:i.val<j.val <;> simp [stage,front,prefixBits,eq,h]
private theorem stage_true (j : Fin m) : stage j (canonical true)=front m (j.val+1) := by
  funext i
  by_cases eq:i=j
  · subst i; simp [stage,front,prefixBits]
  · by_cases h:i.val<j.val
    · simp [stage,front,prefixBits,h,show i.val<j.val+1 by omega]
    · have other:i.val≠j.val:=fun same=>eq (Fin.ext same)
      simp [stage,front,prefixBits,eq,h,show ¬i.val<j.val+1 by omega]

private theorem front_energy (m cut : ℕ) : energy (front m cut)≤1 := by
  change (∑i,cellCost (canonical (prefixBits m cut i)))+walls (prefixBits m cut)≤1
  simpa only [canonical_cost,Finset.sum_const_zero,Nat.zero_add] using prefix_wall m cut

private theorem finish_append (s : State m) (xs ys : List (Op m)) :
    finish s (xs++ys)=finish (finish s xs) ys := by
  induction xs generalizing s with | nil=>rfl | cons x xs ih=>exact ih _

private theorem peak_append (s : State m) (xs ys : List (Op m)) (lo:peak s xs≤k) (hi:peak (finish s xs) ys≤k) :
    peak s (xs++ys)≤k := by
  induction xs generalizing s with
  | nil=>exact hi
  | cons o os ih=>exact max_le (max_le_iff.mp lo).1 (ih _ (max_le_iff.mp lo).2 hi)

private def sweep (m : ℕ) : ℕ→ℕ→List (Op m)
  | 0,_=>[]
  | fuel+1,i=>if h:i<m then group ⟨i,h⟩ rowRoute ++ sweep m fuel (i+1) else []

def route (m : ℕ) : List (Op m) := sweep m m 0

private theorem sweep_spec (m fuel cut : ℕ) (room:cut+fuel≤m) :
    finish (front m cut) (sweep m fuel cut)=front m (cut+fuel) ∧
    peak (front m cut) (sweep m fuel cut)≤3 ∧ (sweep m fuel cut).length=9*fuel := by
  induction fuel generalizing cut with
  | zero=>exact ⟨rfl,(front_energy m cut).trans (by decide),rfl⟩
  | succ n ih=>
    have h:cut<m:=by omega
    let j:Fin m:=⟨cut,h⟩
    obtain ⟨end_,hi⟩:=group_spec j (canonical false) rowRoute
    rw [row_spec.1,stage_true,stage_false] at end_
    rw [row_spec.2.1,stage_false] at hi
    obtain ⟨next,tail,sz⟩:=ih (cut+1) (by omega)
    simp only [sweep,h,dif_pos]
    refine ⟨?_,?_,?_⟩
    · rw [finish_append,end_]
      exact next.trans (congrArg (front m) (by omega))
    · apply peak_append _ _ _ hi
      simpa only [end_] using tail
    · change (group j rowRoute++sweep m n (cut+1)).length=_
      rw [List.length_append,sz,group,List.length_map,row_spec.2.2]
      omega

/-- Process the copies from left to right. At every time at most one row
has positive original energy, and at most one equality bond is broken. -/
theorem route_spec (m : ℕ) :
    finish (ground m false) (route m)=ground m true ∧ peak (ground m false) (route m)≤3 ∧
    (route m).length=9*m := by
  have first : front m 0=ground m false := by funext i; simp [front,ground,prefixBits]
  have last : front m m=ground m true := by funext i; simp [front,ground,prefixBits,i.isLt]
  simpa only [route,first,last,Nat.zero_add] using sweep_spec m m 0 (by omega)

def incident (i : Fin (n+1)) : Finset (Fin n) :=
  Finset.univ.filter (fun j=>(ends j).1=i ∨ (ends j).2=i)

theorem coupling_degree (i : Fin (n+1)) : (incident i).card≤2 := by
  let neighbors : Finset ℕ:={i.val,i.val-1}
  have incl : (incident i).image Fin.val ⊆ neighbors := by
    intro val hit
    obtain ⟨j,h,rfl⟩:=Finset.mem_image.mp hit
    obtain a|a:=(Finset.mem_filter.mp h).2
    · have eq:=congrArg Fin.val a
      exact Finset.mem_insert.mpr (.inl eq)
    · have eq:=congrArg Fin.val a
      change j.val+1=i.val at eq
      exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (by omega)))
  have card : neighbors.card≤2:=(Finset.card_insert_le ..).trans (by simp)
  rw [←Finset.card_image_of_injective _ Fin.val_injective]
  exact (Finset.card_le_card incl).trans card

private def literalPort : Site 1 2→Bool
  | .inl (.inr _)=>true
  | _=>false

/-- Only literal ports in the original bond list and the two routing
preferences inspect the row's truth spin. Each private site belongs only
to its own row's bonds and routing preferences. -/
def truthFactors :=
  (rowLinks Barrier.clause).countP (fun (p,q)=>literalPort p || literalPort q) + Barrier.clause.length

def paletteFactors (i : Local 2) :=
  (rowLinks Barrier.clause).countP (fun (p,q)=>decide (p=.inr i ∨ q=.inr i)) +
    (List.finRange 2).countP (fun j=>decide (i=.inl j.castSucc ∨ i=.inr (j,0)))

theorem incidence (i : Fin (n+1)) (u : Local 2) :
    truthFactors+(incident i).card≤6 ∧ paletteFactors u≤5 := by
  have fixed : truthFactors=4:=by decide
  exact ⟨by have h:=coupling_degree i; omega,(by decide +kernel : ∀u,paletteFactors u≤5) u⟩

def termCount (m : ℕ) := m*((rowLinks Barrier.clause).length+Barrier.clause.length)+(m-1)

theorem resources (m : ℕ) :
    Fintype.card (Fin m × (Unit ⊕ Local 2))=8*m ∧ termCount m=17*m+(m-1) := by
  constructor
  · rw [Fintype.card_prod,Fintype.card_fin,show Fintype.card (Unit ⊕ Local 2)=8 from by decide,Nat.mul_comm]
  · unfold termCount
    rw [show (rowLinks Barrier.clause).length+Barrier.clause.length=17 from by decide,Nat.mul_comm]

end PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Chain
