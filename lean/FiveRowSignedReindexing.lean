import FiveRowOrdinaryMean

/-! Preserve the ordinary loss and its marked Gibbs weight on a renamed clause list. -/
namespace FiveRow
open IndependentBlockSum

structure SignedRename where
  name : Nat → Nat
  inverse : Nat → Nat
  inverse_name : ∀ i, inverse (name i)=i
  flip : Nat → Bool

namespace SignedRename

def literal (r : SignedRename) (l : Literal Nat) : Literal Nat :=
  ⟨r.name l.site,l.negative ^^ r.flip l.site⟩

def push (r : SignedRename) (w : Nat → Bool) (v : Nat) := w (r.inverse v) ^^ r.flip (r.inverse v)

def pull (r : SignedRename) (w : Nat → Bool) (v : Nat) := w (r.name v) ^^ r.flip v

private def literals (c : Row Nat) := [c.first,c.second,c.third]

private def pairedRows (r : SignedRename) : List (Row Nat) → List (Row Nat) → Prop
  | [], [] => True
  | a :: as, b :: bs => (literals b).Perm ((literals a).map r.literal) ∧ pairedRows r as bs
  | _, _ => False

/-- Each occurrence can reorder its own literals. The occurrence list can also
be permuted, including repeated clauses. -/
def reprints (r : SignedRename) (source received : List (Row Nat)) : Prop :=
  ∃ paired, received.Perm paired ∧ pairedRows r source paired

private theorem literal_agrees (r : SignedRename) (x y : Nat → Bool)
    (values : ∀ i, y (r.name i)=(x i ^^ r.flip i)) (l : Literal Nat) :
    (r.literal l).truth y=l.truth x := by
  simp only [literal, Literal.truth,values]
  cases l.negative <;> cases x l.site <;> cases r.flip l.site <;> rfl

private theorem failure (c : Row Nat) (w : Nat → Bool) :
    c.loss w = if ∃ l ∈ literals c, l.truth w=true then 0 else 1 := by
  classical
  simp only [literals,List.mem_cons,List.not_mem_nil,or_false,exists_prop]
  cases a : c.first.truth w <;> cases b : c.second.truth w <;> cases d : c.third.truth w <;>
    simp [Row.loss,miss,a,b,d]

private theorem matching_loss (r : SignedRename) (x y : Nat → Bool)
    (values : ∀ i, y (r.name i)=(x i ^^ r.flip i)) (c d : Row Nat)
    (p : (literals d).Perm ((literals c).map r.literal)) : d.loss y=c.loss x := by
  classical
  have iff : (∃ l ∈ literals d, l.truth y=true) ↔ (∃ l ∈ literals c, l.truth x=true) := by
    constructor
    · rintro ⟨m,hm,truth⟩
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (p.mem_iff.mp hm)
      exact ⟨l,hl,(literal_agrees r x y values l) ▸ truth⟩
    · rintro ⟨l,hl,truth⟩
      exact ⟨r.literal l,p.mem_iff.mpr (List.mem_map.mpr ⟨l,hl,rfl⟩),
        (literal_agrees r x y values l).trans truth⟩
  simp only [failure,iff]

private theorem permuted_loss (w : Nat → Bool) {xs ys : List (Row Nat)} (p : xs.Perm ys) :
    loss w xs=loss w ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ + ·) ih
  | swap a b rest => simp only [loss]; omega
  | trans _ _ l r => exact l.trans r

theorem loss_eq (r : SignedRename) (x y : Nat → Bool) {cs ds : List (Row Nat)}
    (layout : r.reprints cs ds) (values : ∀ i, y (r.name i)=(x i ^^ r.flip i)) :
    loss y ds=loss x cs ∧ ds.length=cs.length := by
  obtain ⟨paired,perm,pairs⟩ := layout
  rw [permuted_loss y perm,perm.length_eq]
  clear perm
  induction cs generalizing paired with
  | nil =>
    cases paired with
    | nil => exact ⟨rfl,rfl⟩
    | cons _ _ => contradiction
  | cons c cs ih =>
    cases paired with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨matchHead,matchTail⟩ := pairs
      obtain ⟨same,len⟩ := ih ds matchTail
      exact ⟨by simp only [loss,matching_loss r x y values c d matchHead,same],
        congrArg (·+1) len⟩

private theorem push_reads (r : SignedRename) (w : Nat → Bool) (i : Nat) :
    r.push w (r.name i)=(w i ^^ r.flip i) := by simp [push,r.inverse_name]

private theorem pull_reads (r : SignedRename) (w : Nat → Bool) (i : Nat) :
    w (r.name i)=(r.pull w i ^^ r.flip i) := by simp [pull]

theorem minimum_iff (r : SignedRename) {cs ds : List (Row Nat)} (layout : r.reprints cs ds) (v : Nat) :
    ((∀ w, v≤loss w ds) ∧ ∃ w, loss w ds=v) ↔ ((∀ w, v≤loss w cs) ∧ ∃ w, loss w cs=v) := by
  constructor
  · rintro ⟨low,w,wh⟩
    refine ⟨fun x => ?_, r.pull w, ?_⟩
    · rw [←(loss_eq r x _ layout (push_reads r x)).1]; exact low _
    · rw [←(loss_eq r _ w layout (pull_reads r w)).1]; exact wh
  · rintro ⟨low,x,xh⟩
    refine ⟨fun w => ?_, r.push x, ?_⟩
    · rw [(loss_eq r _ w layout (pull_reads r w)).1]; exact low _
    · rw [(loss_eq r x _ layout (push_reads r x)).1]; exact xh

/-- Both sums agree for any enumeration of source words and its transported law,
including one fixed raw/anchor fiber of either full numbered printer. -/
theorem marked_sums (r : SignedRename) {cs ds : List (Row Nat)} (layout : r.reprints cs ds)
    (a b : Nat) (labels : List α) (word : α → Nat → Bool) :
    let source := fun j => Thermal.rowsWeight a b (word j) cs
    let received := fun j => Thermal.rowsWeight a b (r.push (word j)) ds
    sumOn labels received=sumOn labels source ∧
      sumOn labels (fun j => received j*loss (r.push (word j)) ds)=
        sumOn labels (fun j => source j*loss (word j) cs) := by
  have eq j := loss_eq r (word j) _ layout (push_reads r (word j))
  have weight j : Thermal.rowsWeight a b (r.push (word j)) ds=Thermal.rowsWeight a b (word j) cs := by
    rw [Thermal.rowsWeight_eq,Thermal.rowsWeight_eq,(eq j).1,(eq j).2]
  constructor <;> apply congrArg List.sum <;> apply List.map_congr_left <;> intro j hj
  · exact weight j
  · dsimp only
    rw [weight,(eq j).1]

end SignedRename
end FiveRow
