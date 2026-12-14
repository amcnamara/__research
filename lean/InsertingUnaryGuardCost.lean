/-!
Dimension accounting for the affine outputs of an ordered polar list.
The ambient and quotient dimension increments are d and d-a.
The normal-space argument supplies the bounds on a and u.
-/
namespace InsertingUnaryGuardCost

structure Layer where
  d : Nat
  a : Nat
  u : Nat
  plane : d ≤ 2
  meets : a ≤ d
  unary : u ≤ a
  strict : u < d

open Layer
def cost (t : Layer) := t.a - t.u
def quotient (t : Layer) := t.d - t.a
def jump (t : Layer) := if quotient t = 2 then 1 else 0
def charge (t : Layer) := if quotient t = 0 then 1 else 0

private theorem bounds (a b : Nat) : min a b ≤ a ∧ min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ a ∧ (if a ≤ b then a else b) ≤ b
  split
  · exact ⟨Nat.le_refl _,by assumption⟩
  · exact ⟨Nat.le_of_not_le (by assumption),Nat.le_refl _⟩

def fill (t : Layer) : Layer :=
  ⟨t.d, t.a, min t.a (t.d-1), t.plane, t.meets, (bounds _ _).1,
    Nat.lt_of_le_of_lt ((bounds _ _).2)
      (Nat.sub_lt (Nat.zero_lt_of_lt t.strict) (Nat.zero_lt_succ 0))⟩

private theorem small : ∀ {n : Nat}, n ≤ 2 → n = 0 ∨ n = 1 ∨ n = 2
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr rfl)
  | n+3, h => False.elim (Nat.not_succ_le_self n
      (Nat.le_trans (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.zero_le n)))

theorem step (t : Layer) :
    cost (fill t) = charge t ∧ charge t ≤ cost t ∧
    charge t + quotient t = 1 + jump t := by
  rcases t with ⟨d,a,u,plane,meets,unary,strict⟩
  have ah := Nat.le_trans meets plane
  have uh := Nat.le_trans unary ah
  rcases small plane with rfl|rfl|rfl <;>
    rcases small ah with rfl|rfl|rfl <;>
    rcases small uh with rfl|rfl|rfl <;>
    first
    | exact False.elim ((by decide : ¬ (_ ≤ _)) meets)
    | exact False.elim ((by decide : ¬ (_ ≤ _)) unary)
    | exact False.elim ((by decide : ¬ (_ < _)) strict)
    | exact ⟨rfl, (by first | exact Nat.le_refl _ | exact Nat.zero_le _ | exact Nat.le_succ _), rfl⟩

def total (f : Layer → Nat) : List Layer → Nat
  | [] => 0
  | a :: L => f a + total f L

theorem optimal (L : List Layer) :
    total cost (L.map fill) = total charge L ∧
    total charge L ≤ total cost L ∧
    total charge L + total quotient L = L.length + total jump L := by
  induction L with
  | nil => exact ⟨rfl,Nat.le_refl _,rfl⟩
  | cons t L ih =>
    obtain ⟨h1,h2,h3⟩ := step t
    obtain ⟨g1,g2,g3⟩ := ih
    simp only [List.map_cons,List.length_cons,total]
    refine ⟨(by rw [h1,g1]),Nat.add_le_add h2 g2,?_⟩
    rw [Nat.add_add_add_comm, h3, g3, Nat.add_add_add_comm _ _ _ (total jump L),
        Nat.add_comm 1]

#print axioms step
#print axioms optimal
end InsertingUnaryGuardCost
