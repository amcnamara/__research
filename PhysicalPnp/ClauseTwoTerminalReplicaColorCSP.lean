import PhysicalPnp.ClauseTwoTerminalReplicaColor

/-! Input adapter for ordinary lists of NAE3 constraints. Repeated variable
names are allowed in every position. The returned proper panel always ships
with one known successful setting, including on an impossible diagonal. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaColor.CSP

open ClauseSyndrome Replica.Color

def diagonal (e : ReplicaColor.Triple r) := e.1==e.2.1 && e.2.1==e.2.2

def reorder (e : ReplicaColor.Triple r) : ReplicaColor.Triple r :=
  if e.1=e.2.1 then (e.1,e.2.2,e.2.1)
  else if e.2.1=e.2.2 then (e.2.1,e.1,e.2.2) else e

theorem preserves (e : ReplicaColor.Triple r) (x : Fin r→Bool) : mixed (reorder e) x=mixed e x := by
  obtain ⟨u,v,w⟩:=e
  by_cases a:u=v
  · subst u; cases h : x v <;> cases k : x w <;> simp [reorder,mixed,h,k]
  · by_cases b:v=w
    · subst w; cases h : x u <;> cases k : x v <;> simp [reorder,mixed,h,k,a]
    · simp [reorder,a,b]

private theorem properRows (es : List (ReplicaColor.Triple r)) (ok : es.any diagonal=false) :
    ProperPaths (es.map reorder) := by
  intro e he
  obtain ⟨⟨u,v,w⟩,mem,rfl⟩:=List.mem_map.mp he
  have h:=List.any_eq_false.mp ok _ mem
  by_cases a:u=v
  · subst u
    have neq : v≠w := by intro eq; simp [diagonal,eq] at h
    simp [reorder,neq,Ne.symm neq]
  · by_cases b:v=w
    · subst w; simp [reorder,a,Ne.symm a]
    · simp [reorder,a,b]

private theorem dead (es : List (ReplicaColor.Triple r)) (bad : es.any diagonal=true) :
    properColors es=∅ := by
  obtain ⟨⟨i,j,k⟩,inside,h⟩:=List.any_eq_true.mp bad
  obtain ⟨rfl,rfl⟩ : i=j ∧ j=k := by simpa [diagonal] using h
  apply Finset.eq_empty_of_forall_not_mem
  intro x hx
  have impossible:=List.all_eq_true.mp (Finset.mem_filter.mp hx).2 _ inside
  simp [mixed] at impossible

def control : List (ReplicaColor.Triple 3) := [(0,1,2)]

private theorem control_proper : ProperPaths control := by
  intro e h
  obtain rfl:=List.mem_singleton.mp h
  decide

def emit (es : List (ReplicaColor.Triple r)) := if es.any diagonal then file control else file (es.map reorder)

theorem setting_known (es : List (ReplicaColor.Triple r)) :
    ∃P zs,Codec.parse (emit es)=some P ∧ P.proper=true ∧ Pins.Common P zs := by
  cases h : es.any diagonal with
  | false=>exact ⟨_,_,by simp [emit,h,file,Codec.roundtrip],proper _ (properRows es h),known_pins _⟩
  | true=>exact ⟨_,_,by simp [emit,h,file,Codec.roundtrip],proper _ control_proper,known_pins _⟩

theorem count_all (es : List (ReplicaColor.Triple r)) :
    (2:ZMod 3)^r*(ReplicaFiles.volume (emit es):ZMod 3)=((properColors es).card:ZMod 3) := by
  cases h : es.any diagonal with
  | true=>
    have zero : (ReplicaFiles.volume (file control):ZMod 3)=0 := by
      rw [volume_eq]; decide +kernel
    simp [emit,h,dead es h,zero]
  | false=>
    have eq : properColors (es.map reorder)=properColors es := by
      simp [properColors,List.all_map,Function.comp_def,preserves]
    simp [emit,h,color_count,eq]

theorem size (es : List (ReplicaColor.Triple r)) :
    (emit es).length≤3*(r+6)+2+(4*(r+6)+1)*(2*es.length+3) := by
  cases h : es.any diagonal with
  | false=>
    simp only [emit,h,Bool.false_eq_true,↓reduceIte]
    exact (file_size (es.map reorder)).trans (by simp only [List.length_map]; gcongr <;> omega)
  | true=>
    simp only [emit,h,↓reduceIte]
    have base : (file control).length≤95 := by simpa [control] using file_size control
    exact base.trans (by nlinarith [Nat.zero_le (r*es.length)])

/-- The NAE relation fails the ternary XOR closure satisfied by every
nonempty affine solution set over the two-element field. -/
theorem nonaffine_witness :
    ∃a b c : Fin 3→Bool, a∈properColors control ∧ b∈properColors control ∧ c∈properColors control ∧
      (fun i=>(a i ^^ b i) ^^ c i)∉properColors control := by
  exact ⟨fun i=>i==2,fun i=>i==1,fun i=>i != 0,by decide,by decide,by decide,by decide⟩

end PhysicalPnp.ClauseTwoTerminal.ReplicaColor.CSP
