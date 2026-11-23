import PhysicalPnp.ClauseLocalAffineBlock

/-! Intersect a local truth table with a test on its at most eight rows.
Represent a fixed local row by unary equations on the original variables. -/

namespace PhysicalPnp.ClauseAffineFilter

open ClauseLocalAffine (Bits Block Equation holds Pass)
open GroundReadoutTernary (Table)

def pins (B : Block n) (y : Bits B.address.length) : List (Equation n) :=
  List.ofFn fun i=>({B.address.get i},y i)

@[simp] theorem pins_size (B : Block n) (y : Bits B.address.length) :
    (pins B y).length=B.address.length := by simp [pins]

theorem pins_iff (B : Block n) (y : Bits B.address.length) (x : Bits n) :
    (∀e∈pins B y,holds e x) ↔ B.localWord x=y := by
  constructor
  · intro all
    funext i
    have mem : ({B.address.get i},y i)∈pins B y := List.mem_ofFn.mpr ⟨i,rfl⟩
    simpa [holds,Block.localWord] using all _ mem
  · intro eq e mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    simpa [holds,Block.localWord] using congrFun eq i

def keep (B : Block n) (test : Bits B.address.length→Bool) : Block n :=
  { B with table := Table.make B.address.length fun y=>B.table.get y && test y }

theorem keep_read (B : Block n) (test : Bits B.address.length→Bool) (x : Bits n) :
    (keep B test).read x=(B.read x && test (B.localWord x)) :=
  Table.get_make _ _ _

def mask (bs : List (Block n)) (test : (B : Block n)→Bits B.address.length→Bool) :=
  bs.map fun B=>keep B (test B)

theorem pass_mask (bs : List (Block n)) (test : (B : Block n)→Bits B.address.length→Bool) (x : Bits n) :
    Pass (mask bs test) x ↔ Pass bs x ∧ ∀B∈bs,test B (B.localWord x)=true := by
  simp only [Pass,mask,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,
    keep_read,Bool.and_eq_true]
  exact ⟨fun h=>⟨fun B mem=>(h B mem).1,fun B mem=>(h B mem).2⟩,
    fun h B mem=>⟨h.1 B mem,h.2 B mem⟩⟩

def rowBudget (bs : List (Block n)) := (bs.map fun B=>2^B.address.length).sum

theorem row_budget (bs : List (Block n)) : rowBudget bs≤8*bs.length := by
  induction bs with
  | nil => simp [rowBudget]
  | cons B bs ih =>
    change 2^B.address.length+rowBudget bs≤8*(bs.length+1)
    have size : 2^B.address.length≤8 := Nat.pow_le_pow_right (by decide) B.small
    omega

end PhysicalPnp.ClauseAffineFilter
