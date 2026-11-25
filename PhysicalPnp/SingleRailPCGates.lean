import PhysicalPnp.SingleRailPC
import PhysicalPnp.WiringSATTriplesRaw

/-! The prefix-OR circuit as formal Boolean polynomials. Its only nonzero
affine row defects are the negatives of the source clause false-products. -/
namespace PhysicalPnp.SingleRailPC

open Std.Sat (CNF)
open LocalReferenceSpin (Formula ClauseId Acc Occ literal allOccurrences)
open WiringSATTriples (Site fixed data stage aux before after_ anchors dataPair stagePair pins gate compile)
open TernaryGridPC (Poly)
open TernaryGridPC.Files (falseProduct falseTerm)
open SharingCircle (Triple)

def signed (x : Wire I) (sign : Bool) : Wire I := if sign then x else .inv x

def literalWire (g : Fin n → I) (l : Fin n × Bool) : Wire I := signed (.site (g l.1)) l.2

def loss (g : Fin n → I) : CNF.Clause (Fin n) → Wire I
  | [] => .bit true
  | l::ls => .prod (.inv (literalWire g l)) (loss g ls)

theorem loss_width (g : Fin n → I) (c : CNF.Clause (Fin n)) : (loss g c).width = c.length := by
  induction c with
  | nil => rfl
  | cons l ls ih => cases l with | mk i b => cases b <;> simp [loss,Wire.width,literalWire,signed,ih,Nat.add_comm]

theorem loss_value (g : Fin n → I) (c : CNF.Clause (Fin n)) :
    (loss g c).val = falseProduct (c.relabel g) := by
  induction c with
  | nil => simp [loss, Wire.val, falseProduct, CNF.Clause.relabel]
  | cons l ls ih =>
    change (1 - (literalWire g l).val) * (loss g ls).val =
      falseTerm (g l.1,l.2) * falseProduct (CNF.Clause.relabel g ls)
    rw [ih]
    obtain ⟨i,b⟩ := l
    cases b <;> simp [literalWire,signed,Wire.val,falseTerm]

def prefixLoss (g : Fin n → I) (F : Formula n) (p : Acc F) :=
  loss g (F[p.1].take p.2.val)

private theorem after_value (g : Fin n → I) (F : Formula n) (o : Occ F) :
    (prefixLoss g F (after_ o)).val =
      (prefixLoss g F (before o)).val * (1-(literalWire g (literal F o)).val) := by
  have extendLoss (c : CNF.Clause (Fin n)) (l : Fin n × Bool) :
      (loss g (c++[l])).val = (loss g c).val * (1-(literalWire g l).val) := by
    induction c with
    | nil => simp [loss, Wire.val]
    | cons a c ih =>
      change (1-(literalWire g a).val)*(loss g (c++[l])).val =
        ((1-(literalWire g a).val)*(loss g c).val)*(1-(literalWire g l).val)
      rw [ih,mul_assoc]
  obtain ⟨c,j⟩ := o
  change (loss g (F[c].take (j.val+1))).val = _
  rw [List.take_succ_eq_append_getElem j.isLt]
  exact extendLoss _ _

def gadget (g : Fin n → I) (F : Formula n) : Site F → Wire I
  | .inl i => .bit (decide (i=0))
  | .inr (.inl (i,s)) => signed (.site (g i)) s
  | .inr (.inr (.inl (p,s))) => if s then .inv (prefixLoss g F p) else prefixLoss g F p
  | .inr (.inr (.inr (o,j))) =>
    let a := prefixLoss g F (before o)
    let b := literalWire g (literal F o)
    ![.prod a b, .prod (.inv a) b, .prod (.inv a) (.inv b)] j

theorem gadget_width (g : Fin n → I) (F : Formula n) {w : ℕ} (one : 1 ≤ w)
    (width : ∀c∈F,c.length ≤ w) (v : Site F) : (gadget g F v).width ≤ w := by
  rcases v with i | (⟨i,s⟩ | (⟨p,s⟩ | ⟨o,j⟩))
  · simp [gadget,Wire.width]
  · cases s <;> simpa [gadget,signed,Wire.width] using one
  · cases s <;> change (loss g (F[p.1].take p.2.val)).width ≤ w <;>
      rw [loss_width, List.length_take] <;>
      exact (Nat.min_le_right ..).trans (width F[p.1] (List.getElem_mem _))
  · have bound := width F[o.1] (List.getElem_mem _)
    have step := o.2.isLt
    have oneLit : (literalWire g (literal F o)).width=1 := by
      cases h : (literal F o).2 <;> simp [literalWire,signed,h,Wire.width]
    fin_cases j <;>
      simp [gadget,Wire.width,prefixLoss,before,loss_width,oneLit] <;> omega

noncomputable def defect (x : V → Poly I) (r : Triple V) := x r.a+x r.b+x r.c-1

def Allowed (G : CNF I) (p : Poly I) := p=0 ∨ ∃ c∈G, p = -falseProduct c

private theorem gate_zero (g : Fin n → I) (F : Formula n) (o : Occ F) (r : Triple (Site F))
    (here : r∈gate F o) : defect (fun v=>(gadget g F v).val) r = 0 := by
  have step := after_value g F o
  simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl|rfl|rfl
  · cases sign : (literal F o).2 <;>
      simp [defect,gadget,aux,data,Wire.val, literalWire,signed,sign] <;> ring
  · change (prefixLoss g F (before o)).val*(literalWire g (literal F o)).val +
      (1-(prefixLoss g F (before o)).val) + (prefixLoss g F (after_ o)).val - 1 = 0
    rw [step]; ring
  · change (1-(prefixLoss g F (before o)).val)*(literalWire g (literal F o)).val +
      (prefixLoss g F (before o)).val +
      (1-(prefixLoss g F (before o)).val)*(1-(literalWire g (literal F o)).val) - 1 = 0
    ring

theorem gadget_rows (g : Fin n → I) (F : Formula n) (r : Triple (Site F))
    (here : r∈compile F) : Allowed (F.relabel g) (defect (fun v=>(gadget g F v).val) r) := by
  simp only [compile,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_finRange,
    WiringSATTriples.stage_mem,WiringSATTriples.occurrence_mem,true_and] at here
  rcases here with (((a | ⟨i,rfl⟩) | ⟨p,rfl⟩) | ⟨c,q⟩) | ⟨o,q⟩
  · left
    simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl <;> simp [defect,fixed,gadget,Wire.val]
  · left; simp [defect,dataPair,gadget,data,fixed,signed,Wire.val]
  · left; simp [defect,stagePair,gadget,stage,fixed,Wire.val]
  · simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl
    · left; simp [defect,stage,fixed,gadget,Wire.val,prefixLoss,loss]
    · right
      refine ⟨F[c].relabel g,List.mem_map.mpr ⟨F[c],List.getElem_mem _,rfl⟩, ?_⟩
      simp [defect,stage,fixed,gadget,Wire.val,prefixLoss,loss_value]
  · exact Or.inl (gate_zero g F o r q)

end PhysicalPnp.SingleRailPC
