import PhysicalPnp.RingTapeTriplesMachine

/-! Sequential row order of the tagged output. Offsets in the integer
model increase at each literal and at the end of each clause. -/
namespace PhysicalPnp.RingTapeTriples
open Std.Sat (CNF)
open SharingCircle (Triple)
open LocalReferenceSpin (Formula)
open Native (Pass)

def dataRow (i : ℕ) : Triple ℕ := ⟨12*i+5,12*i+4,1⟩
def stageRow (i : ℕ) : Triple ℕ := ⟨12*i+7,12*i+6,1⟩
def pinned (b : Bool) (i : ℕ) : Triple ℕ := ⟨12*i+(if b then 7 else 6),1,2⟩
def gatesAt (a o i : ℕ) (s : Bool) : List (Triple ℕ) := [
  ⟨12*o+8,12*o+9,12*i+(if s then 4 else 5)⟩,
  ⟨12*o+8,12*a+7,12*a+18⟩,⟨12*o+9,12*a+6,12*o+10⟩]

def beginRows : Pass→ℕ→List (Triple ℕ)
  | .stages,a => [stageRow a] | .pins,a => [pinned false a] | _,_ => []
def endRows : Pass→ℕ→List (Triple ℕ)
  | .pins,a => [pinned true a] | _,_ => []
def foundRows : Pass→ℕ→ℕ→Fin n × Bool→List (Triple ℕ)
  | .stages,a,_,_ => [stageRow (a+1)]
  | .gates,a,o,l => gatesAt a o l.1.val l.2
  | _,_,_,_ => []

def bodyRows (p : Pass) (a o : ℕ) : CNF.Clause (Fin n) → List (Triple ℕ)
  | [] => []
  | l::ls => foundRows p a o l++bodyRows p (a+1) (o+1) ls

def chunk (p : Pass) (a o : ℕ) (c : CNF.Clause (Fin n)) :=
  beginRows p a++bodyRows p a o c++endRows p (a+c.length)

def sections (p : Pass) (a o : ℕ) : Formula n → List (Triple ℕ)
  | [] => []
  | c::cs => chunk p a o c++sections p (a+c.length+1) (o+c.length) cs

theorem body_index (p : Pass) (a o : ℕ) (c : CNF.Clause (Fin n)) :
    bodyRows p a o c=(List.finRange c.length).flatMap (fun j =>
      foundRows p (a+j.val) (o+j.val) c[j]) := by
  induction c generalizing a o with
  | nil => rfl
  | cons l ls ih =>
    have ids : List.finRange (l::ls).length=0::(List.finRange ls.length).map Fin.succ := List.finRange_succ
    rw [bodyRows,ih,ids,List.flatMap_cons,List.flatMap_map]
    simp [Function.comp_def,Nat.add_assoc]
    apply List.flatMap_congr; intro j _; congr 1 <;> omega

private theorem start_cons (c : List α) (cs : List (List α)) (d j : ℕ) :
    start (c::cs) d (j+1)=c.length+d+start cs d j := by simp [start]

theorem section_index (p : Pass) (a o : ℕ) (F : Formula n) :
    sections p a o F=(List.finRange F.length).flatMap (fun i =>
      chunk p (a+start F 1 i.val) (o+start F 0 i.val) F[i]) := by
  induction F generalizing a o with
  | nil => rfl
  | cons c cs ih =>
    have ids : List.finRange (c::cs).length=0::(List.finRange cs.length).map Fin.succ := List.finRange_succ
    rw [sections,ih,ids,List.flatMap_cons,List.flatMap_map]
    simp [Function.comp_def,start_cons,show ∀ (d:ℕ),start (c::cs) d 0=0 from fun _=>rfl,
      Nat.add_assoc]

private theorem extent_body (a o : ℕ) (c : CNF.Clause (Fin n)) : bodyRows .extent a o c=[] := by
  rw [body_index];simp [foundRows]
private theorem pin_body (a o : ℕ) (c : CNF.Clause (Fin n)) : bodyRows .pins a o c=[] := by
  rw [body_index];simp [foundRows]

theorem empty_sections (a o : ℕ) (F : Formula n) : sections .extent a o F=[] := by
  rw [section_index];simp [chunk,beginRows,extent_body,endRows]

private theorem stage_chunk (a o : ℕ) (c : CNF.Clause (Fin n)) :
    chunk .stages a o c=(List.finRange (c.length+1)).map (fun j=>stageRow (a+j.val)) := by
  rw [chunk,body_index,List.finRange_succ]
  simp [beginRows,endRows,foundRows,Function.comp_def,Nat.add_assoc]
  exact (List.map_eq_flatMap ..).symm

private theorem pin_chunk (a o : ℕ) (c : CNF.Clause (Fin n)) :
    chunk .pins a o c=[pinned false a,pinned true (a+c.length)] := by
  simp [chunk,beginRows,endRows,pin_body]

private theorem gate_chunk (a o : ℕ) (c : CNF.Clause (Fin n)) :
    chunk .gates a o c=(List.finRange c.length).flatMap (fun j =>
      gatesAt (a+j.val) (o+j.val) c[j].1.val c[j].2) := by
  simp [chunk,beginRows,endRows,body_index,foundRows]

def anchors : List (Triple ℕ) := [⟨0,1,2⟩,⟨0,1,3⟩,⟨0,2,3⟩]

theorem layout (F : Formula n) :
    rows F=anchors++(List.range n).map dataRow++sections .stages 0 0 F++
      sections .pins 0 0 F++sections .gates 0 0 F := by
  simp only [rows,WiringSATTriples.compile,List.map_append,List.map_map]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        rw [←List.map_coe_finRange n,List.map_map];rfl
      · rw [section_index]
        simp only [WiringSATTriples.stages,List.map_flatMap,List.map_map,stage_chunk,Nat.zero_add]
        rfl
    · rw [section_index]
      simp only [List.map_flatMap,pin_chunk,Nat.zero_add]
      rfl
  · rw [section_index]
    simp only [List.map_flatMap,LocalReferenceSpin.allOccurrences,List.flatMap_assoc,List.flatMap_map,
      gate_chunk,Nat.zero_add,Function.comp_def]
    apply List.flatMap_congr
    intro c _
    apply List.flatMap_congr
    intro j _
    cases s:(LocalReferenceSpin.literal F ⟨c,j⟩).2 <;>
      simp [WiringSATTriples.gate,WiringResidue.move,WiringSATTriples.data,WiringSATTriples.stage,
        WiringSATTriples.aux,WiringSATTriples.before,WiringSATTriples.after_,key,code,index,
        gatesAt,LocalReferenceSpin.literal] at s ⊢ <;> simp [s,Nat.mul_add,Nat.add_assoc]

theorem anchors_bytes : anchors.flatMap rowBytes=Native.anchorBytes := rfl

end PhysicalPnp.RingTapeTriples
