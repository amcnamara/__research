import PhysicalPnp.WiringCrossed
import PhysicalPnp.WiringTernaryRead

/-! Reconstruct the station roles and twelve-site permutations from ordered
positive junctions with arbitrary numerical names. Every proposed address,
successor, copy link and lock is checked against the supplied raw formula.
Names are compared directly and are never used as allocation sizes. -/
namespace PhysicalPnp.WiringCrossedNames

open Std.Sat
open SharingCircle (Triple Site rot data copy left right Order)
open WiringCrossed (Program pos wires)
open WiringResidue (Wiring)

structure Station where
  dataName : ℕ
  copyName : ℕ
  leftName : ℕ
  rightName : ℕ
  reportedNext : ℕ
  reportedCopy : ℕ
  deriving DecidableEq, Inhabited, Repr

def Station.port (r : Station) (j : Fin 4) : ℕ :=
  match j.val with | 0=>r.dataName | 1=>r.copyName | 2=>r.leftName | _=>r.rightName

def record (u lock twin : Triple ℕ) : Station :=
  ⟨lock.a,twin.a,lock.b,lock.c,u.b,u.c⟩

def scan : Wiring ℕ→List Station
  | u::a::b::tail=>record u a b::scan tail
  | _=>[]

def station (ps : Program k) (name : Site (12*k)→ℕ) (i : Fin (12*k)) : Station :=
  ⟨name (data i),name (copy i),name (left i),name (right i),
   name (data (rot _ i)),name (copy (wires ps i))⟩

theorem station_port (ps : Program k) (name : Site (12*k)→ℕ) (i : Fin (12*k)) (j : Fin 4) :
    (station ps name i).port j=name (i,j) := by fin_cases j <;> rfl

def recordRows (ps : Program k) (name : Site (12*k)→ℕ) (i : Fin (12*k)) : Wiring ℕ := [
  ⟨name (data i),name (data (rot _ i)),name (copy (wires ps i))⟩,
  ⟨name (data i),name (left i),name (right i)⟩,
  ⟨name (copy i),name (left i),name (right i)⟩]

def layout (ps : Program k) (name : Site (12*k)→ℕ) : Wiring ℕ :=
  (List.finRange (12*k)).flatMap (recordRows ps name)

theorem layout_formula (ps : Program k) (name : Site (12*k)→ℕ) :
    WiringResidue.formula (layout ps name)=(SharingCircle.formula (rot _) (wires ps)).relabel name := by
  unfold WiringResidue.formula layout SharingCircle.formula
  simp only [CNF.relabel,List.flatMap_assoc,List.map_flatMap]
  rfl

theorem scan_layout (ps : Program k) (name : Site (12*k)→ℕ) :
    scan (layout ps name)=List.ofFn (station ps name) := by
  have each (ids : List (Fin (12*k))) : scan (ids.flatMap (recordRows ps name))=ids.map (station ps name) := by
    induction ids with
    | nil=>rfl
    | cons i is ih=>change station ps name i::scan (is.flatMap (recordRows ps name))=_;rw [ih];rfl
  rw [layout,each,List.ofFn_eq_map]

theorem layout_length (ps : Program k) (name : Site (12*k)→ℕ) :
    (layout ps name).length=36*k := by
  simp [layout,List.length_flatMap,recordRows];omega

def table (k : ℕ) (W : Wiring ℕ) : Vector Station (12*k) :=
  let a:=(scan W).toArray
  Vector.ofFn (fun i=>a[i.val]?.getD default)

theorem table_layout (ps : Program k) (name : Site (12*k)→ℕ) :
    table k (layout ps name)=Vector.ofFn (station ps name) := by
  apply Vector.ext
  intro j h
  simp [table,scan_layout,List.getElem?_eq_getElem,h]

def forward (v : Vector Station (12*k)) (j : Fin k) (i : Fin 12) : Fin 12 :=
  let requested:=(v.get (pos j i)).reportedCopy
  ((List.finRange 12).find? (fun l=>(v.get (pos j l)).copyName==requested)).getD 0

private theorem search_unique (n : ℕ) (p : Fin (n+1)→Bool) (i : Fin (n+1))
    (unique : ∀j,p j=true ↔ j=i) :
    ((List.finRange (n+1)).find? p).getD 0=i := by
  cases h:(List.finRange (n+1)).find? p with
  | none=>exact False.elim (List.find?_eq_none.mp h _ (List.mem_finRange i) ((unique i).mpr rfl))
  | some j=>exact (unique j).mp (List.find?_some h)

theorem forward_layout (ps : Program k) (name : Site (12*k)→ℕ) (inj : Function.Injective name)
    (j : Fin k) (i : Fin 12) :
    forward (Vector.ofFn (station ps name)) j i=ps j i := by
  apply search_unique
  intro l
  have tableAt (r : Fin (12*k)) : (Vector.ofFn (station ps name)).get r=station ps name r:=by simp [Vector.get]
  rw [tableAt,tableAt,beq_iff_eq]
  change name (copy (pos j l))=name (copy (wires ps (pos j i))) ↔ _
  rw [WiringCrossed.wire_at]
  constructor
  · intro h
    have eq:=congrArg Prod.fst (inj h)
    have val:=congrArg Fin.val eq
    change 12*j.val+l.val=12*j.val+(ps j i).val at val
    exact Fin.ext (Nat.add_left_cancel val)
  · rintro rfl;rfl

def permutation (f : Fin 12→Fin 12) : Order 12 :=
  let data:=Vector.ofFn f
  let back : Vector (Fin 12) 12:=Vector.ofFn (fun i=>((List.finRange 12).find? (fun j=>data.get j==i)).getD 0)
  if h:Function.LeftInverse back.get data.get ∧ Function.RightInverse back.get data.get then
    ⟨data.get,back.get,h.1,h.2⟩
  else 1

theorem permutation_exact (p : Order 12) : permutation p=p := by
  have data:(Vector.ofFn p).get=p:=funext (fun i=>by simp [Vector.get])
  have back (i : Fin 12) : ((List.finRange 12).find? (fun j=>(Vector.ofFn p).get j==i)).getD 0=p.symm i := by
    apply search_unique
    simp [data,p.apply_eq_iff_eq_symm_apply]
  have stored : (Vector.ofFn fun i=>((List.finRange 12).find? (fun j=>(Vector.ofFn p).get j==i)).getD 0).get=p.symm := by
    funext i;rw [←back i];simp [Vector.get]
  have li : Function.LeftInverse p.symm p:=p.left_inv
  have ri : Function.RightInverse p.symm p:=p.right_inv
  unfold permutation
  dsimp only
  split
  · apply Equiv.ext;exact congrFun data
  · rename_i fail
    exact False.elim (fail (by rw [stored,data];exact ⟨li,ri⟩))

structure Registration (k : ℕ) where
  stationTable : Vector Station (12*k)
  programs : Vector (Order 12) k

def Registration.name (reg : Registration k) (v : Site (12*k)) := (reg.stationTable.get v.1).port v.2

def recover (k : ℕ) (W : Wiring ℕ) : Registration k :=
  let slots:=table k W
  ⟨slots,Vector.ofFn (fun j=>permutation (forward slots j))⟩

def packed (ps : Program k) (name : Site (12*k)→ℕ) : Registration k :=
  ⟨Vector.ofFn (station ps name),Vector.ofFn ps⟩

theorem recover_exact (ps : Program k) (name : Site (12*k)→ℕ) (inj : Function.Injective name) :
    recover k (layout ps name)=packed ps name := by
  have f (j : Fin k) : forward (Vector.ofFn (station ps name)) j=ps j:=funext (forward_layout ps name inj j)
  simp [recover,packed,table_layout,f,permutation_exact]

@[simp] theorem packed_name (ps : Program k) (name : Site (12*k)→ℕ) : (packed ps name).name=name := by
  funext ⟨i,j⟩
  simp [Registration.name,packed,Vector.get,station_port]

@[simp] theorem packed_program (ps : Program k) (name : Site (12*k)→ℕ) : (packed ps name).programs.get=ps := by
  funext i;simp [packed,Vector.get]

end PhysicalPnp.WiringCrossedNames
