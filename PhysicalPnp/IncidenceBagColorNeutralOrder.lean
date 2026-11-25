import PhysicalPnp.IncidenceBagColorNeutralCount
import PhysicalPnp.SerializedCNFSize

/-! Actual SAT files with a single forced variable and two orders of the
same literal multiset. An unweighted count of permitted helper masks
changes from one to a power of two even with fixed file length and model. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Order

open Std.Sat

def front (w : ℕ) : CNF.Clause (Fin 1) := (0,true)::List.replicate w (0,false)
def back (w : ℕ) : CNF.Clause (Fin 1) := List.replicate w (0,false) ++ [(0,true)]

def force (c : CNF.Clause (Fin 1)) : CNF (Fin 1) := [[(0,true)],c]

theorem permuted (w : ℕ) : (front w).Perm (back w) :=
  List.perm_append_comm (l₁:=[(0,true)]) (l₂:=List.replicate w (0,false))

theorem unique_model (w : ℕ) (a : Bits 1) :
    (force (front w)).eval a=a 0 ∧ (force (back w)).eval a=a 0 := by
  cases h:a 0 <;> simp [force,front,back,CNF.eval,CNF.Clause.eval,h]

theorem same_length (w : ℕ) :
    (HistoryCNF.serialize (force (front w))).length=(HistoryCNF.serialize (force (back w))).length := by
  simp [SerializedCNFSize.exact_size,SerializedCNFSize.length,SerializedCNFSize.body,
    force,front,back,List.map_append,Nat.add_comm]

theorem counts (w : ℕ) :
    count (truthRow (front w) (fun _=>true))=1 ∧
    count (truthRow (back w) (fun _=>true))=2^w := by
  let f : Fin (front w).length:=⟨0,by simp [front]⟩
  let b : Fin (back w).length:=⟨w,by simp [back]⟩
  have first : truthRow (front w) (fun _=>true)=(fun i => i==f) := by
    funext i
    obtain ⟨i,hi⟩:=i
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < w := by simpa [front] using hi
      simp [truthRow,front,f,List.get_eq_getElem,hj,Fin.mk_eq_mk]
  have last : truthRow (back w) (fun _=>true)=(fun i => i==b) := by
    funext i
    have len : (back w).length=w+1 := by simp [back]
    by_cases before:i.val<w
    · have small : i≠b := fun eq => by rw [eq] at before; exact Nat.lt_irrefl w before
      simp [truthRow,back,List.get_eq_getElem,List.getElem_append,before,small]
    · have eq : i=b := Fin.ext (by have h:=i.isLt; dsimp [b]; omega)
      subst i
      simp [truthRow,back,b,List.get_eq_getElem,List.getElem_append]
  rw [first,last,single_count,single_count]
  exact ⟨rfl,rfl⟩

end PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Order
