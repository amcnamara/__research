import PhysicalPnp.WiringTripleRoutingColumns
import PhysicalPnp.SharingCircleSize

/-! The three source ports in each row are copied into three distinct
physical columns. Equal names in different rows or in the same row
are synchronized through their occurrence cycle. -/
namespace PhysicalPnp.WiringTripleRouting
open SharingCircle (Triple Order)

def pick (t : Triple V) (c : Color) : V := if c=0 then t.a else if c=1 then t.b else t.c

def name (F : List (Triple V)) (o : Occ F.length) : V := pick (F.get o.1) o.2

/-- Materialize both directions once. The resulting closures use vector indexing. -/
def freeze (e : I ≃ Fin n) (p : Equiv.Perm I) : Equiv.Perm I :=
  let front := Vector.ofFn (fun j=>p (e.symm j))
  let back := Vector.ofFn (fun j=>p.symm (e.symm j))
  { toFun := fun i=>front.get (e i)
    invFun := fun i=>back.get (e i)
    left_inv := by intro i; simp [front,back,Vector.get]
    right_inv := by intro i; simp [front,back,Vector.get] }

@[simp] theorem freeze_eq (e : I ≃ Fin n) (p : Equiv.Perm I) : freeze e p=p := by
  ext i
  simp [freeze,Vector.get]

def nameTable (F : List (Triple V)) : Vector V (F.length*3) :=
  let rows : Vector (Triple V) F.length := ⟨F.toArray,by simp⟩
  Vector.ofFn (fun j=>let o : Occ F.length := finProdFinEquiv.symm j;pick (rows.get o.1) o.2)

@[simp] theorem nameTable_get (F : List (Triple V)) (o : Occ F.length) :
    (nameTable F).get (finProdFinEquiv o)=name F o := by
  have tab {α : Type} {n : ℕ} (g : Fin n→α) (i : Fin n) : (Vector.ofFn g).get i=g i := by
    simp [Vector.get]
  simp only [nameTable,tab,Equiv.symm_apply_apply]
  simp only [Vector.get,Vector.getElem_mk,List.getElem_toArray,name,List.get_eq_getElem]
  rfl

def compile [DecidableEq V] (F : List (Triple V)) : Order (30*F.length) × Order (30*F.length) :=
  let keys := nameTable F
  let q := freeze finProdFinEquiv (next (fun o=>keys.get (finProdFinEquiv o)))
  (freeze (Equiv.refl _) (endpoint q 1),freeze (Equiv.refl _) (endpoint q 2))

def rail [DecidableEq V] (F : List (Triple V)) := (compile F).1
def copy [DecidableEq V] (F : List (Triple V)) := (compile F).2

def word [DecidableEq V] (F : List (Triple V)) : Word :=
  let w := compile F
  SharingCircle.word w.1 w.2

theorem compile_eq [DecidableEq V] (F : List (Triple V)) :
    compile F=(endpoint (next (name F)) 1,endpoint (next (name F)) 2) := by simp [compile]

def extend (F : List (Triple V)) (v : V→Bool) : Place F.length→Bool
  | .inr o => v (name F o)
  | .inl (o,_,t) => if t=0 then v (name F o) else if t=1 then !(v (name F o)) else false

theorem extend_good [DecidableEq V] (F : List (Triple V)) (v : V→Bool)
    (hit : ∀t∈F,t.Holds v) : Good (next (name F)) (extend F v) := by
  rintro (⟨o,a,k⟩|⟨i,r⟩)
  · apply (link_iff _ _ o a k).2
    have main : extend F v (primary (next (name F)) o a k)=v (name F o) := by
      fin_cases k <;> simp [primary,anchor,strand,extend]
    rw [main]
    change (v (name F o)).toNat+(!(v (name F o))).toNat+0=1
    cases v (name F o) <;> rfl
  · apply (original_iff _ _ i r).2
    let term (c : Color) := (v (pick (F.get i) c)).toNat
    change term (0-r)+term (1-r)+term (2-r)=1
    rw [rotate_sum]
    exact hit _ (List.get_mem _ _)

private theorem tied (q : Equiv.Perm (Occ m)) (x : Place m→Bool) (ok : Good q x)
    (o : Occ m) (a : Color) :
    x (strand o a)=x (anchor o) ∧ x (strand (q o) a)=x (anchor o) := by
  have h (k) := (link_iff q x o a k).1 (ok _)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change (x (anchor o)).toNat+_+_=1 at h0
  change (x (strand o a)).toNat+_+_=1 at h1
  change (x (strand (q o) a)).toNat+_+_=1 at h2
  have inj (v w : Bool) (h : v.toNat=w.toNat) : v=w := by
    cases v <;> cases w <;> simp_all
  constructor <;> apply inj <;> omega

/-- Recover an assignment on the original names. An unused name reads as false. -/
def project [DecidableEq V] (F : List (Triple V)) (x : Place F.length→Bool) (v : V) : Bool :=
  ((occurrences F.length).find? (fun o=>decide (name F o=v))).elim false (fun o=>x (anchor o))

theorem project_on [DecidableEq V] (F : List (Triple V)) (x : Place F.length→Bool)
    (ok : Good (next (name F)) x) (o : Occ F.length) : project F x (name F o)=x (anchor o) := by
  have along (u) : x (anchor (next (name F) u))=x (anchor u) :=
    ((tied _ x ok _ 0).1).symm.trans (tied _ x ok u 0).2
  unfold project
  cases h:(occurrences F.length).find? (fun u=>decide (name F u=name F o)) with
  | none => exact False.elim (List.find?_eq_none.mp h o (occurs _) (by simp))
  | some u =>
    exact constant (name F) (fun z=>x (anchor z)) along u o
      (of_decide_eq_true (List.find?_some (p:=fun u=>decide (name F u=name F o)) h))

theorem project_good [DecidableEq V] (F : List (Triple V)) (x : Place F.length→Bool)
    (ok : Good (next (name F)) x) : ∀t∈F,t.Holds (project F x) := by
  intro t h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
  have h0 := (original_iff _ x i 0).1 (ok _)
  change (x (strand (i,0) 0)).toNat+(x (strand (i,1) 1)).toNat+(x (strand (i,2) 2)).toNat=1 at h0
  have eq (j : Color) : project F x (name F (i,j))=x (strand (i,j) j) :=
    (project_on F x ok _).trans (tied _ x ok _ j).1.symm
  change (project F x (name F (i,0))).toNat+(project F x (name F (i,1))).toNat+
    (project F x (name F (i,2))).toNat=1
  rwa [eq,eq,eq]

theorem proper [DecidableEq V] (F : List (Triple V)) (j : Fin (30*F.length)) :
    j≠rail F j ∧ rail F j≠copy F j ∧ j≠copy F j := by
  simpa only [rail,copy,compile_eq] using proper_endpoint (next (name F)) j

theorem exists_reduced_iff [DecidableEq V] (F : List (Triple V)) :
    (∃x,SharingCircle.Reduced (rail F) (copy F) x) ↔ ∃v : V→Bool,∀t∈F,t.Holds v := by
  simp only [rail,copy,compile_eq]
  constructor
  · rintro ⟨x,ok⟩
    exact ⟨_,project_good F _ ((reduced_iff _ x).mp ok)⟩
  · rintro ⟨v,hit⟩
    refine ⟨extend F v ∘ (number F.length).symm,(reduced_iff _ _).mpr ?_⟩
    simpa [Function.comp_def] using extend_good F v hit

theorem word_iff [DecidableEq V] (F : List (Triple V)) :
    HistoryCNF.BinarySAT (word F) ↔ ∃v : V→Bool,∀t∈F,t.Holds v :=
  (SharingCircle.word_iff (rail F) (copy F)).trans (exists_reduced_iff F)

theorem word_length [DecidableEq V] (F : List (Triple V)) :
    (word F).length≤1+(2*(30*F.length*4).size+3)*(39*(30*F.length)) :=
  SharingCircle.size (rail F) (copy F)

theorem physical_records [DecidableEq V] (F : List (Triple V)) :
    LocalCNF.records (SharingCircle.coded (rail F) (copy F))=39*(30*F.length) :=
  SharingCircle.records ..

end PhysicalPnp.WiringTripleRouting
