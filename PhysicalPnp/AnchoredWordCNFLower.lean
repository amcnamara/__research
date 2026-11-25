import PhysicalPnp.AnchoredWordCNFSize
import PhysicalPnp.AnchoredWordRecords
import Mathlib.Order.Interval.Finset.Fin

/-! A public tautology on each site keeps the intervening variables in the
input. The two endpoint literals control its entire truth table. This gives a
lower bound on every equivalent dictionary in this particular order. -/
namespace PhysicalPnp.AnchoredWordCNF.Endpoint

open Std.Sat AnchoredWord

def endpoint (k : ℕ) : Clause (k+2) := [(0,true),(Fin.last (k+1),true)]
def mark (i : Fin n) : Clause n := [(i,true),(i,false)]
def formula (k : ℕ) : CNF (Fin (k+2)) := endpoint k :: (List.finRange _).map mark

@[simp] theorem mark_eval (i : Fin n) (a : Fin n → Bool) : (mark i).eval a=true := by
  cases h : a i <;> simp [mark,CNF.Clause.eval,h]

theorem eval (k : ℕ) (a : Fin (k+2) → Bool) : (formula k).eval a = (a 0 || a (Fin.last (k+1))) := by
  have neutral : (List.map mark (List.finRange (k+2))).all (CNF.Clause.eval a) = true := by
    simp [List.all_map,Function.comp_def]
  change ((endpoint k).eval a && _) = _
  rw [neutral,Bool.and_true]
  simp [endpoint,CNF.Clause.eval]

theorem occurs (k : ℕ) (i : Fin (k+2)) : ∃ c ∈ formula k, (i,true) ∈ c ∧ (i,false) ∈ c :=
  ⟨mark i,by simp [formula],by simp [mark],by simp [mark]⟩

/-- The two individual endpoint repairs satisfy the actual formula.
Consequently, every exact forbidden-run dictionary has exponential size. -/
theorem necessary (k : ℕ) (rules : List Ban)
    (exactness : ∀ a, Valid rules (List.ofFn a) ↔ (formula k).eval a=true) : 2^k ≤ rules.length := by
  let last := Fin.last (k+1)
  let interior := Finset.Ioo (0 : Fin (k+2)) last
  let words (m : interior → Bool) (i : Fin (k+2)) := if hi : i ∈ interior then m ⟨i,hi⟩ else false
  have good : (interior.card : ℕ)=k := by simp [interior,Fin.card_Ioo,last]
  rw [← good]
  apply Records.necessary rules 0 last true interior (fun _ => Finset.mem_Ioo.mp) words
  · intro m i; simp [words,i.property]
  · intro m; rw [exactness,eval]; simp [words,interior,last]
  · intro m; rw [exactness,eval]; simp
  · intro m; rw [exactness,eval]; simp [last]

/-- Putting the two active variables first uses exactly one rule even though
all original variable names occur. Its two adjacent signs completely decide
which settings are excluded. -/
theorem adjacent (k : ℕ) :
    ∃ rs : List Ban, rs.length=1 ∧ ∀ a,
      Valid rs (word (Size.pairFirst k) a) ↔ (formula k).eval a=true := by
  let q : Ban := ⟨2,[false,false]⟩
  refine ⟨[q],rfl,?_⟩
  intro a
  have zero : (0 : Fin (k+2))≠1 := by intro e;have h:=congrArg Fin.val e;change 0=1%(k+2) at h;simp at h
  have finish : (0 : Fin (k+2))≠Fin.last (k+1):=by intro e;have h:=congrArg Fin.val e;simp at h
  have front : (word (Size.pairFirst k) a).take 2 = [a 0,a (Fin.last (k+1))] := by
    rw [word,List.ofFn_succ,List.ofFn_succ]
    simp [Size.pairFirst,Equiv.swap_apply_of_ne_of_ne zero finish]
  have size : 2 ≤ (word (Size.pairFirst k) a).length := by simp [word]
  change (∀ p ∈ [q], ¬ Fits p (word (Size.pairFirst k) a)) ↔ _
  simp only [List.mem_singleton,forall_eq,Fits,q,size,true_and,front,eval]
  cases a 0 <;> cases a (Fin.last (k+1)) <;> decide

end PhysicalPnp.AnchoredWordCNF.Endpoint
