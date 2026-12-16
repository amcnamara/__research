import ReadingTwoSwitches

/- Width of one read in a supplied assignment. A choice of the whole
   address is public. The bound is per bit, not per block or per word. -/
namespace EarlierWord
open SafeFind SafeFind.Print SafeFind.Strip Finset

variable {I : Type} {α : Type}
abbrev Key (I : Type) := I → Bool

def On (A : Finset I) (f : Key I → α) :=
  ∀ x y, (∀ i ∈ A, x i = y i) → f x = f y

def Narrow (k : ℕ) (f : Key I → α) :=
  ∃ A : Finset I, #A ≤ k ∧ On A f

structure Two (f : Key I → Word) : Prop where
  same : ∀ x y, (f x).length = (f y).length
  localAt : ∀ i, Narrow 2 (fun x => bit (f x) i)

variable {f g : Key I → Word}

lemma one {A : Finset I} (small : #A ≤ 2) (h : On A f)
    (len : ∀ x y, (f x).length = (f y).length) : Two f := by
  refine ⟨len, fun _ => ⟨A,small,?_⟩⟩
  intro x y eq
  dsimp
  rw [h x y eq]

lemma constant (w : Word) : Two (fun _ : Key I => w) :=
  one (A:=∅) (by simp) (fun _ _ _ => rfl) (fun _ _ => rfl)

lemma join (p : Two f) (q : Two g) : Two (fun x => f x ++ g x) := by
  constructor
  · intro x y
    simp only [List.length_append,p.same x y,q.same x y]
  intro i
  let z : Key I := fun _ => false
  by_cases lo : i < (f z).length
  · have e (x : Key I) : bit (f x ++ g x) i = bit (f x) i :=
      SafeFind.Strip.before (by rwa [p.same x z])
    simp only [e]
    exact p.localAt _
  · have e (x : Key I) : bit (f x ++ g x) i = bit (g x) (i-(f z).length) := by
      have V := Print.past (f x) (g x) (i-(f z).length)
      rw [p.same x z,Nat.add_sub_of_le (Nat.le_of_not_gt lo)] at V
      exact V
    simp only [e]
    exact q.localAt _

lemma flat (l : List α) (a : α → Key I → Word) (h : ∀ i, Two (a i)) :
    Two (fun x => l.flatMap fun i => a i x) := by
  induction l with
  | nil => exact constant _
  | cons j _ ih => simp only [List.flatMap_cons]; exact join (h j) ih

structure Small (v : Key I → Word) (rs : Matrix) : Prop where
  width : ∃ n, ∀ x, (v x).length=n
  rail : ∀ j, Narrow 1 (fun x => bit (v x) j)
  row : ∀ r ∈ rs, ∃ A : Finset I, #A ≤ 1 ∧ ∀ i ∈ r.2, On A (fun x => bit (v x) i)

lemma flag {r : Row} {A : Finset I} (ok : ∀ i ∈ r.2, On A (fun x => bit (f x) i))
    (j : ℕ) : On A (fun x => prefixFlag (f x) r j) := by
  intro x y eq
  simp only [prefixFlag]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨i,hi,H⟩
    exact ⟨i,hi, by rwa [←show bit (f x) i = bit (f y) i from ok i hi x y eq]⟩
  · rintro ⟨i,hi,H⟩
    exact ⟨i,hi, by rwa [show bit (f x) i = bit (f y) i from ok i hi x y eq]⟩

lemma toAppend (l r : Trail) : toWord (l ++ r) = toWord l ++ toWord r := by
  simp [toWord]

variable [DecidableEq I] {rs : Matrix} {r : Row} {v : Key I → Word}

lemma piece (data : Small v rs) (mem : r ∈ rs) (j : ℕ) :
    Two (fun x => toWord (Print.gate (v x) r j)) := by
  obtain ⟨A,b,read⟩ := data.row r mem
  obtain ⟨B,c,loc⟩ := data.rail j
  refine one ((card_union_le A B).trans (by omega)) ?_ ?_
  · intro x y eq
    have lo : ∀ i ∈ A, x i = y i := fun i h => eq i (mem_union_left _ h)
    have hi : ∀ i ∈ B, x i = y i := fun i h => eq i (mem_union_right _ h)
    have u := loc x y hi
    have p := flag read j x y lo
    have q := flag read (j+1) x y lo
    dsimp at u p q ⊢
    rw [Print.gate,Print.gate,u,p,q]
  · intro x y
    simp only [word_length,Print.gate,visit_len]

omit [DecidableEq I] in
lemma single (data : Small v rs) (r : Row) (j : ℕ) :
    Two (fun x => toWord (dist (v x) r j)) ∧ Two (fun x => toWord (ret (v x) j)) := by
  obtain ⟨A,b,read⟩ := data.rail j
  constructor
  · refine one (A:=A) (by omega) ?_ ?_
    · intro x y eq
      simp only [dist,show bit (v x) j = bit (v y) j from read x y eq]
    · intro x y
      simp only [word_length,dist,dist_len]
  · refine one (A:=A) (by omega) ?_ ?_
    · intro x y eq
      simp only [ret,show bit (v x) j = bit (v y) j from read x y eq]
    · intro x y
      simp only [word_length,ret,return_len]

lemma band (data : Small v rs) (mem : r ∈ rs) (k : ℕ) (b : Bool) :
    Two (fun x => toWord (bands k (v x) r b)) := by
  obtain ⟨n,w⟩ := data.width
  have flatMap (l : List ℕ) (a : ℕ → Trail) :
      toWord (l.flatMap a) = l.flatMap (fun j => toWord (a j)) := by
    simp [toWord,List.flatMap_assoc]
  simp only [bands,bandA,bandB,bandC,w,toAppend,flatMap]
  refine join (join ?_ ?_) ?_
  · exact join (join (constant _) (flat _ (fun j x => toWord (dist (v x) r j))
      (fun j => (single data r j).1))) (constant _)
  · exact join (join (join (join (join (constant _) (constant _))
      (flat _ (fun j x => toWord (Print.gate (v x) r j)) (piece data mem)))
      (constant _)) (constant _)) (constant _)
  · exact join (join (constant _) (flat _ (fun j x => toWord (ret (v x) j))
      (fun j => (single data r j).2))) (constant _)

lemma walk (data : Small v rs) (k : ℕ) (b : Bool) :
    Two (fun x => concatenate k (v x) b rs) := by
  induction rs generalizing b with
  | nil => exact constant _
  | cons q l ih =>
    have tail : Small v l :=
      ⟨data.width,data.rail,fun r hr => data.row r (List.mem_cons_of_mem _ hr)⟩
    simp only [concatenate]
    exact join (band data List.mem_cons_self k b) (ih tail false)

/-- Per-bit statement on the complete earlier assignment, including all
original private choices and fixed pad bits for the continuation. -/
theorem supplied {a l j : ℕ} {p : Source} {x : Key I → Word}
    (data : Small (fun i => emit a l j (x i)) (chart a l p)) (tail : Word) :
    Two (fun i => earlier a l p j (x i) ++ tail) := by
  exact join (join (walk data _ true) (constant _)) (constant _)

#print axioms piece
#print axioms supplied
end EarlierWord
