import PhysicalPnp.ClauseLocalAffineLinear
import PhysicalPnp.ClauseLocalAffineHull
import PhysicalPnp.Transmission

/-! Test all local masks against the accepted table rows, including the
empty mask. An empty table writes an explicit contradiction. All surviving
equations use the data variables named by the block. -/
namespace PhysicalPnp.ClauseLocalAffine

open GroundReadoutTernary (Table)
open ClauseWalsh (parity)

def masks (r : ℕ) := (Transmission.assignments r).map (fun x=>Finset.univ.filter (fun i=>x i))
def accepted (t : Table r) := (Transmission.assignments r).filter t.get

@[simp] theorem mem_masks (s : Finset (Fin r)) : s∈masks r := by
  exact List.mem_map.mpr ⟨fun i=>decide (i∈s),Transmission.mem_assignments _,by ext i; simp⟩

@[simp] theorem mem_accepted (t : Table r) (u : Bits r) : u∈accepted t ↔ t.get u=true := by
  simp [accepted,Transmission.mem_assignments]

def localEquations (t : Table r) : List (Equation r) :=
  match accepted t with
  | [] => [(∅,true)]
  | anchor::rest =>
    let pairs := (masks r).map (fun s=>(s,parity s anchor))
    pairs.filter (fun e=>rest.all (fun u=>parity e.1 u==e.2))

theorem recorded (t : Table r) (anchor : Bits r) (rest : List (Bits r)) (eq : accepted t=anchor::rest)
    (s : Finset (Fin r)) (b : Bool) : (s,b)∈localEquations t ↔ ∀u,t.get u=true → parity s u=b := by
  have rows (u : Bits r) : t.get u=true ↔ u=anchor ∨ u∈rest := by rw [←mem_accepted,eq,List.mem_cons]
  have pairs : (s,b)∈(masks r).map (fun v=>(v,parity v anchor)) ↔ parity s anchor=b := by simp
  simp only [localEquations,eq,List.mem_filter,pairs,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨a,all⟩ u hu
    rcases (rows u).mp hu with rfl|h
    · exact a
    · exact all u h
  · intro all
    exact ⟨all anchor ((rows anchor).mpr (Or.inl rfl)),fun u h=>all u ((rows u).mpr (Or.inr h))⟩

theorem local_iff (t : Table r) (x : Bits r) : Satisfies (localEquations t) x ↔ Hull t.get x := by
  cases eq : accepted t with
  | nil =>
    have none (u : Bits r) (present : t.get u=true) : False := by
      have mem := (mem_accepted t u).mpr present
      rw [eq] at mem; contradiction
    have outside : ¬Hull t.get x := by
      intro all; have wrong := all ∅ true (fun u h=>(none u h).elim)
      simp at wrong
    simp [Satisfies,localEquations,eq,holds,outside]
  | cons anchor rest =>
    constructor
    · intro all s b valid
      exact all (s,b) ((recorded t anchor rest eq s b).mpr valid)
    · rintro all ⟨s,b⟩ mem
      exact all s b ((recorded t anchor rest eq s b).mp mem)

theorem local_exact_iff (t : Table r) : (∀x,Satisfies (localEquations t) x ↔ t.get x=true) ↔ Closed t.get := by
  simp only [local_iff,exact_iff_closed]

/-- Optional recognition of an affine table requires testing the extracted
system only on its own bounded local word list. -/
def affineTest (t : Table r) :=
  let compiled := localEquations t
  (Transmission.assignments r).all (fun x=>(compiled.all (fun e=>ClauseWalsh.parity e.1 x==e.2)) == t.get x)

theorem affineTest_iff (t : Table r) : affineTest t=true ↔ Closed t.get := by
  rw [←local_exact_iff,affineTest,List.all_eq_true]
  simp only [Transmission.mem_assignments,true_implies,beq_iff_eq]
  apply forall_congr'
  intro x
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true,beq_iff_eq,Satisfies,holds]

def Block.names (B : Block n) : Fin B.address.length ↪ Fin n :=
  ⟨B.address.get,fun _ _=>B.distinct.get_inj_iff.mp⟩

def Block.lift (B : Block n) (e : Equation B.address.length) : Equation n := (e.1.map B.names,e.2)

theorem lifted (B : Block n) (e : Equation B.address.length) (x : Bits n) : holds (B.lift e) x ↔ holds e (B.localWord x) := by
  simp only [holds,Block.lift,parity,Finset.filter_map,Finset.card_map]
  rfl

def blockEquations (B : Block n) := (localEquations B.table).map B.lift
def equations (bs : List (Block n)) := bs.flatMap blockEquations

theorem block_iff (B : Block n) (x : Bits n) :
    Satisfies (blockEquations B) x ↔ Hull B.table.get (B.localWord x) := by
  rw [←local_iff]
  constructor
  · intro global e he
    exact (lifted B e x).mp (global (B.lift e) (List.mem_map.mpr ⟨e,he,rfl⟩))
  · intro localEq e he
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp he
    exact (lifted B v x).mpr (localEq v mem)

theorem system_iff (bs : List (Block n)) (x : Bits n) :
    Satisfies (equations bs) x ↔ ∀B∈bs,Hull B.table.get (B.localWord x) := by
  simp only [←block_iff]
  constructor
  · intro all B Bmem e emem
    exact all e (List.mem_flatMap.mpr ⟨B,Bmem,emem⟩)
  · intro all e emem
    obtain ⟨B,Bmem,h⟩ := List.mem_flatMap.mp emem
    exact all B Bmem e h

theorem necessary (bs : List (Block n)) (x : Bits n) (good : Pass bs x) : Satisfies (equations bs) x :=
  (system_iff bs x).mpr (fun B h=>hull_of_mem _ _ (good B h))

theorem affine_exact (bs : List (Block n)) (closed : ∀B∈bs,B.Affine) (x : Bits n) :
    Satisfies (equations bs) x ↔ Pass bs x := by
  rw [system_iff]
  exact ⟨fun h B m=>((exact_iff_closed _).mpr (closed B m) _).mp (h B m),
    fun h B m=>hull_of_mem _ _ (h B m)⟩

/-- `tests` counts the full comparison pass per mask, including its anchor.
The table is itself read once on each possible local word. -/
def tests (t : Table r) := (masks r).length*(accepted t).length

theorem local_budget (B : Block n) : (Transmission.assignments B.address.length).length≤8 ∧
    (masks B.address.length).length≤8 ∧ (accepted B.table).length≤8 ∧ tests B.table≤64 ∧
    (blockEquations B).length≤8 := by
  have rows : (Transmission.assignments B.address.length).length≤8 := by
    rw [Transmission.length_assignments]; exact Nat.pow_le_pow_right (by decide : 0<2) B.small
  have ms : (masks B.address.length).length≤8 := by simpa [masks] using rows
  have used := (List.length_filter_le B.table.get (Transmission.assignments B.address.length)).trans rows
  refine ⟨rows,ms,used,Nat.mul_le_mul ms used,?_⟩
  rw [blockEquations,List.length_map]
  cases h : accepted B.table with
  | nil => simp [localEquations,h]
  | cons a rest =>
    simp only [localEquations,h]
    exact (List.length_filter_le ..).trans (by simpa only [List.length_map] using ms)

theorem row_budget (bs : List (Block n)) : (equations bs).length≤8*bs.length := by
  induction bs with
  | nil => simp [equations]
  | cons B bs ih =>
    change ((blockEquations B)++equations bs).length≤_
    have size := (local_budget B).2.2.2.2
    simp only [List.length_append,List.length_cons,Nat.mul_add]; omega

end PhysicalPnp.ClauseLocalAffine
