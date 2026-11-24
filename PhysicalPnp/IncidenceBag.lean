import PhysicalPnp.Machine
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! A nice incidence decomposition in slot form. A bag holds v variable
values and c bits saying which open clauses the processed literals satisfy.
At a join the boundary slots agree in the two children. Their forgotten
variables are independent. A permutation can move any named slot to the
front before it is forgotten. The witness interpretation below evaluates the
actual signed literal incidences with all private bits supplied. -/

namespace PhysicalPnp.IncidenceBag

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Row (v c : ℕ) := Bits v × Bits c

def nilBits : Bits 0 := Fin.elim0
def consBit (b : Bool) (a : Bits n) : Bits (n+1) := Fin.cons b a
def tailBits (a : Bits (n+1)) : Bits n := fun i => a i.succ
def mergeBits (a b : Bits n) : Bits n := fun i => a i || b i
def mark (a : Bits n) (i : Fin n) (hit : Bool) : Bits n := Function.update a i (a i || hit)

@[simp] theorem tail_cons (b : Bool) (a : Bits n) : tailBits (consBit b a) = a := rfl
@[simp] theorem head_cons (b : Bool) (a : Bits n) : consBit b a 0 = b := rfl
@[simp] theorem cons_tail (a : Bits (n+1)) : consBit (a 0) (tailBits a) = a := by
  funext i
  cases i using Fin.cases <;> rfl

inductive Tree : ℕ → ℕ → Type
  | leaf : Tree 0 0
  | newVar : Tree v c → Tree (v+1) c
  | newClause : Tree v c → Tree v (c+1)
  | literal (i : Fin v) (j : Fin c) (sign : Bool) : Tree v c → Tree v c
  | forgetVar : Tree (v+1) c → Tree v c
  | forgetClause : Tree v (c+1) → Tree v c
  | join : Tree v c → Tree v c → Tree v c
  | permute (vars : Fin v ≃ Fin v) (clauses : Fin c ≃ Fin c) : Tree v c → Tree v c

def Tree.Witness : Tree v c → Type
  | .leaf => Unit
  | .newVar t | .newClause t | .literal _ _ _ t | .forgetClause t | .permute _ _ t => t.Witness
  | .forgetVar t => Bool × t.Witness
  | .join l r => l.Witness × r.Witness

/-- The first component checks all closed clauses. The second gives exactly
the set of open clauses hit inside the subtree by this assignment. -/
def Tree.evaluate : (t : Tree v c) → Bits v → t.Witness → Bool × Bits c
  | .leaf, _, _ => (true,nilBits)
  | .newVar t, a, w => t.evaluate (tailBits a) w
  | .newClause t, a, w => let r := t.evaluate a w; (r.1,consBit false r.2)
  | .literal i j b t, a, w => let r := t.evaluate a w; (r.1,mark r.2 j (a i == b))
  | .forgetVar t, a, w => t.evaluate (consBit w.1 a) w.2
  | .forgetClause t, a, w => let r := t.evaluate a w; (r.1 && r.2 0,tailBits r.2)
  | .join l r, a, w =>
    let u := l.evaluate a w.1
    let z := r.evaluate a w.2
    (u.1 && z.1, mergeBits u.2 z.2)
  | .permute σ τ t, a, w => let r := t.evaluate (a ∘ σ.symm) w; (r.1, r.2 ∘ τ)

def Tree.table : Tree v c → Finset (Row v c)
  | .leaf => {(nilBits,nilBits)}
  | .newVar t => ((Finset.univ : Finset Bool) ×ˢ t.table).image
      (fun (b,r) => (consBit b r.1,r.2))
  | .newClause t => t.table.image (fun r => (r.1,consBit false r.2))
  | .literal i j b t => t.table.image (fun r => (r.1,mark r.2 j (r.1 i == b)))
  | .forgetVar t => t.table.image (fun r => (tailBits r.1,r.2))
  | .forgetClause t => (t.table.filter (fun r => r.2 0)).image (fun r => (r.1,tailBits r.2))
  | .join l r => ((l.table ×ˢ r.table).filter (fun (p,q) => p.1=q.1)).image
      (fun (p,q) => (p.1,mergeBits p.2 q.2))
  | .permute σ τ t => t.table.image (fun r => (r.1 ∘ σ,r.2 ∘ τ))

private theorem empty_eq (a : Bits 0) : a = nilBits := Subsingleton.elim _ _

/-- Exact meaning of every stored row, including rows with no hit on an
open clause. The computation of the table never enumerates private bits. -/
theorem row_iff (t : Tree v c) (a : Bits v) (flags : Bits c) :
    (a,flags) ∈ t.table ↔ ∃ w : t.Witness, t.evaluate a w = (true,flags) := by
  induction t with
  | leaf => simp [Tree.table, Tree.evaluate, empty_eq a, empty_eq flags]; exact ⟨()⟩
  | newVar t ih =>
    constructor
    · rintro h
      obtain ⟨⟨b,u,f⟩,hmem,eq⟩ := Finset.mem_image.mp h
      cases eq
      exact (ih u f).mp (Finset.mem_product.mp hmem).2
    · rintro h
      exact Finset.mem_image.mpr ⟨(a 0,tailBits a,flags),
        Finset.mem_product.mpr ⟨Finset.mem_univ _,(ih _ _).mpr h⟩,by simp⟩
  | newClause t ih =>
    constructor
    · rintro h
      obtain ⟨⟨u,f⟩,old,eq⟩ := Finset.mem_image.mp h
      cases eq
      obtain ⟨w,hw⟩ := (ih _ _).mp old
      exact ⟨w, by simp [Tree.evaluate,hw]⟩
    · rintro ⟨w,hw⟩
      cases read : t.evaluate a w with | mk ok f =>
        simp [Tree.evaluate,read] at hw
        exact Finset.mem_image.mpr ⟨(a,f),(ih _ _).mpr ⟨w,by simpa [hw.1] using read⟩,
          by simp [hw.2]⟩
  | literal i j b t ih =>
    constructor
    · intro h
      obtain ⟨⟨u,f⟩,old,eq⟩ := Finset.mem_image.mp h
      cases eq
      obtain ⟨w,hw⟩ := (ih _ _).mp old
      exact ⟨w,by simp [Tree.evaluate,hw]⟩
    · rintro ⟨w,hw⟩
      cases read : t.evaluate a w with | mk ok f =>
        simp [Tree.evaluate,read] at hw
        exact Finset.mem_image.mpr ⟨(a,f),(ih _ _).mpr ⟨w,by simpa [hw.1] using read⟩,
          by simp [hw.2]⟩
  | forgetVar t ih =>
    constructor
    · intro h
      obtain ⟨⟨u,f⟩,old,eq⟩ := Finset.mem_image.mp h
      cases eq
      obtain ⟨w,hw⟩ := (ih _ _).mp old
      exact ⟨(u 0,w), by simpa [Tree.evaluate] using hw⟩
    · rintro ⟨⟨bit,w⟩,hw⟩
      exact Finset.mem_image.mpr ⟨(consBit bit a,flags),(ih _ _).mpr ⟨w,hw⟩,rfl⟩
  | forgetClause t ih =>
    constructor
    · intro h
      obtain ⟨⟨u,f⟩,old,eq⟩ := Finset.mem_image.mp h
      cases eq
      obtain ⟨mem,yes⟩ := Finset.mem_filter.mp old
      obtain ⟨w,hw⟩ := (ih _ _).mp mem
      exact ⟨w,by simp [Tree.evaluate,hw,yes]⟩
    · rintro ⟨w,hw⟩
      cases read : t.evaluate a w with | mk ok f =>
        simp [Tree.evaluate,read] at hw
        exact Finset.mem_image.mpr ⟨(a,f),Finset.mem_filter.mpr
          ⟨(ih _ _).mpr ⟨w,by simpa [hw.1.1] using read⟩,hw.1.2⟩,by simp [hw.2]⟩
  | join l r il ir =>
    constructor
    · intro h
      obtain ⟨⟨⟨u,f⟩,v,g⟩,old,eq⟩ := Finset.mem_image.mp h
      cases eq
      obtain ⟨both,same⟩ := Finset.mem_filter.mp old
      change u=v at same
      subst v
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp both
      obtain ⟨w,hw⟩ := (il _ _).mp h₁
      obtain ⟨z,hz⟩ := (ir _ _).mp h₂
      exact ⟨(w,z),by simp [Tree.evaluate,hw,hz]⟩
    · rintro ⟨⟨w,z⟩,hw⟩
      cases left : l.evaluate a w with | mk ok f =>
        cases right : r.evaluate a z with | mk good g =>
          simp [Tree.evaluate,left,right] at hw
          exact Finset.mem_image.mpr ⟨((a,f),(a,g)),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨(il _ _).mpr ⟨w,by simpa [hw.1.1] using left⟩,
             (ir _ _).mpr ⟨z,by simpa [hw.1.2] using right⟩⟩,rfl⟩,by simp [hw.2]⟩
  | permute σ τ t ih =>
    constructor
    · intro h
      obtain ⟨⟨u,f⟩,mem,eq⟩ := Finset.mem_image.mp h
      cases eq
      obtain ⟨w,hw⟩ := (ih _ _).mp mem
      exact ⟨w,by simp [Tree.evaluate,Function.comp_assoc,hw]⟩
    · rintro ⟨w,hw⟩
      cases read : t.evaluate (a ∘ σ.symm) w with | mk ok f =>
        simp [Tree.evaluate,read] at hw
        exact Finset.mem_image.mpr ⟨(a ∘ σ.symm,f),(ih _ _).mpr ⟨w,by simpa [hw.1] using read⟩,
          by simp [Function.comp_assoc,hw.2]⟩

theorem row_bound (t : Tree v c) : t.table.card ≤ 2^(v+c) := by
  simpa [Row,Bits,pow_add] using t.table.card_le_univ

def verdict (t : Tree 0 0) := decide ((nilBits,nilBits) ∈ t.table)

theorem verdict_iff (t : Tree 0 0) :
    verdict t=true ↔ ∃ w : t.Witness, (t.evaluate nilBits w).1=true := by
  simp only [verdict,decide_eq_true_eq,row_iff]
  apply exists_congr
  intro w
  exact ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h (empty_eq _)⟩

end PhysicalPnp.IncidenceBag
