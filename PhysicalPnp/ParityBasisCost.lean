import PhysicalPnp.ParityBasis
import Mathlib.Tactic.Linarith

/-! A dense Boolean implementation of the same pivot compiler. Counters
track site reads, Boolean XORs, and the sizes of the finite supports supplied
to least-pivot selection. Each tail row and mask is stored once. -/
namespace PhysicalPnp.ParityBasis

open scoped symmDiff

namespace Dense

abbrev Bits (n : ℕ) := Vector Bool n
def support (b : Bits n) : Row n := Finset.univ.filter (fun i : Fin n=>b[i.val])
def encode (s : Row n) : Bits n := Vector.ofFn (fun i : Fin n=>decide (i∈s))
def sum (a b : Bits n) : Bits n := Vector.ofFn (fun i : Fin n=>a[i.val] ^^ b[i.val])

@[simp] theorem mem_support (b : Bits n) (i : Fin n) : i∈support b ↔ b[i.val]=true := by simp [support]
@[simp] theorem support_encode (s : Row n) : support (encode s)=s := by ext i; simp [encode]

theorem support_sum (a b : Bits n) : support (sum a b)=support a ∆ support b := by
  ext i
  cases h : a[i.val] <;> cases j : b[i.val] <;> simp [sum,h,j,Finset.mem_symmDiff]

def marks (A : Fin (t+1)→Bits n) (p : Fin n) : Vector Bool t :=
  Vector.ofFn (fun j : Fin t=>(A j.succ)[p.val])

theorem marks_eq (A : Fin (t+1)→Bits n) (p : Fin n) : marks A p=mask (fun j=>support (A j)) p := by
  apply Vector.ext
  intro i hi
  simp [marks,mask]

def tailTable (A : Fin (t+1)→Bits n) (m : Vector Bool t) : Vector (Bits n) t :=
  let top := A 0
  Vector.ofFn (fun j : Fin t=>if m[j.val] then sum (A j.succ) top else A j.succ)

def tail (A : Fin (t+1)→Bits n) (m : Vector Bool t) : Fin t→Bits n :=
  let v := tailTable A m
  fun j=>v[j.val]

theorem tail_eq (A : Fin (t+1)→Bits n) (m : Vector Bool t) :
    (fun j=>support (tail A m j)) = reduced (fun j=>support (A j)) m := by
  funext j
  cases h : m[j.val] <;> simp [tail,tailTable,reduced,reducedTable,h,support_sum]

structure Report (n t : ℕ) where
  plan : Plan n t
  siteReads : ℕ
  xors : ℕ
  pivotEntries : ℕ

def eliminate : (t : ℕ) → (Fin t→Bits n) → Report n t
  | 0,_ => ⟨.done,0,0,0⟩
  | t+1,A =>
    let top := support (A 0)
    if h : top.Nonempty then
      let p := top.min' h
      let m := marks A p
      let acted := m.toList.count true
      let remaining := tailTable A m
      let next := eliminate t (fun j=>remaining[j.val])
      ⟨.pivot p (top.erase p) m next.plan,
        next.siteReads+n+t+2*(n*acted),next.xors+n*acted,next.pivotEntries+top.card⟩
    else
      let next := eliminate t (Fin.tail A)
      ⟨.check next.plan,next.siteReads+n,next.xors,next.pivotEntries⟩

theorem eliminate_eq (t : ℕ) (A : Fin t→Bits n) :
    (eliminate t A).plan = build t (fun j=>support (A j)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : (support (A 0)).Nonempty
    · rw [build_pivot _ h,eliminate,dif_pos h]
      simp only [ih,marks_eq]
      rw [←tail_eq A (mask (fun j=>support (A j)) ((support (A 0)).min' h))]
      rfl
    · rw [build_check _ h,eliminate,dif_neg h]
      exact congrArg Plan.check (ih (Fin.tail A))

theorem cost (t : ℕ) (A : Fin t→Bits n) :
    (eliminate t A).siteReads ≤ (2*n+1)*t^2 ∧ (eliminate t A).xors ≤ n*t^2 ∧
      (eliminate t A).pivotEntries ≤ n*t := by
  induction t with
  | zero => simp [eliminate]
  | succ t ih =>
    by_cases h : (support (A 0)).Nonempty
    · let top := support (A 0)
      let m := marks A (top.min' h)
      obtain ⟨r,x,p⟩ := ih (tail A m)
      have cnt : m.toList.count true ≤ t := by simpa using List.count_le_length (a:=true) (l:=m.toList)
      have mul := Nat.mul_le_mul_left n cnt
      have card : top.card≤n := by simpa using Finset.card_le_univ top
      rw [eliminate,dif_pos h]
      change (eliminate t (tail A m)).siteReads+n+t+2*(n*m.toList.count true) ≤ _ ∧
        (eliminate t (tail A m)).xors+n*m.toList.count true ≤ _ ∧
        (eliminate t (tail A m)).pivotEntries+top.card ≤ _
      constructor
      · nlinarith [Nat.zero_le (n*t)]
      constructor
      · nlinarith [Nat.zero_le (n*t)]
      · nlinarith
    · obtain ⟨r,x,p⟩ := ih (Fin.tail A)
      rw [eliminate,dif_neg h]
      dsimp
      constructor
      · nlinarith [Nat.zero_le (n*t)]
      constructor <;> nlinarith [Nat.zero_le (n*t)]

/-- Input conversion makes a single support-membership query per table entry. -/
def table (rows : List (Row n)) : Vector (Bits n) rows.length :=
  let source := inputTable rows
  Vector.ofFn (fun j : Fin rows.length=>encode source[j.val])

def report (rows : List (Row n)) : Report n rows.length :=
  let data := table rows
  eliminate rows.length (fun j=>data[j.val])

theorem report_eq (rows : List (Row n)) : (report rows).plan=compile rows := by
  simp [report,eliminate_eq,compile,table]

theorem report_cost (rows : List (Row n)) :
    (report rows).siteReads ≤ (2*n+1)*rows.length^2 ∧ (report rows).xors ≤ n*rows.length^2 ∧
      (report rows).pivotEntries ≤ n*rows.length := cost _ _

end Dense
end PhysicalPnp.ParityBasis
