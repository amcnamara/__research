import SafeFindFinite

/-! Linear size at each fixed data type. -/
namespace SafeFind.Stacks
open Bound

theorem volume {X : Type} [m : Wire X] :
    ∃ c : ℕ, ∀ a : X, wt a ≤ (serialize a).length ∧
      (serialize a).length ≤ c*(wt a+1) := by
  induction m with
  | num => exact ⟨1,by intro n; simp [put_num,digits]⟩
  | flag => exact ⟨1,by intro b; simp [put_bit]⟩
  | @pack A B _ _ h g =>
    obtain ⟨a,pa⟩ := h
    obtain ⟨b,pb⟩ := g
    refine ⟨a+b,?_⟩
    rintro ⟨x,y⟩
    rw [put_pair,List.length_append,wt_pair,Nat.add_mul]
    exact ⟨Nat.add_le_add (pa x).1 (pb y).1,
      Nat.add_le_add ((pa x).2.trans (Nat.mul_le_mul_left _ (by omega)))
        ((pb y).2.trans (Nat.mul_le_mul_left _ (by omega)))⟩
  | @arr A _ h =>
    obtain ⟨a,pa⟩ := h
    refine ⟨a+1,?_⟩
    intro l
    induction l with
    | nil => simp [put_nil]
    | cons x l ih =>
      rw [put_cons,List.length_cons,List.length_append,wt_cons,Nat.add_assoc (wt x+1),
        Nat.mul_add (a+1) (wt x+1),Nat.succ_mul a (wt x+1)]
      have := pa x
      omega

theorem lengthBound (A : Type) [Wire A] :
    ∃ p : Bound, ∀ a : A, (serialize a).length ≤ p.eval (wt a) := by
  obtain ⟨c,h⟩ := volume (X:=A)
  exact ⟨fix c * (arg+1),fun a => (h a).2⟩

theorem inputBound {A : Type} [Wire A] (a : A) : wt a ≤ (serialize a).length := by
  obtain ⟨_,g⟩ := volume (X:=A)
  exact (g a).1

abbrev Bits := List Bool
def pile : Bits → Bits → Bits
  | [],l => l
  | b::u,l => pile u (true::b::l)

def keep (copy : Bool) (u l : Bits) := if copy then pile u l else l

theorem keep_app (c : Bool) (x y l : Bits) : keep c (x++y) l=keep c y (keep c x l) := by
  cases c
  · rfl
  · induction x generalizing l with
    | nil => rfl
    | cons b x ih => exact ih (true::b::l)

def out (p q : Bool) (w z l r : Bits) : Memory := (z,keep p w l,keep q w r)

def sendBit (p q b : Bool) : Cmd :=
  let a := if p then Cmd.seq (.put .left b) (.put .left true) else Cmd.skip
  let d := if q then Cmd.seq (.put .right b) (.put .right true) else Cmd.skip
  .seq a d

theorem signal (p q b : Bool) (z l r : Bits) :
    Runs (sendBit p q b) (z,l,r) (out p q [b] z l r) 7 := by
  cases p <;> cases q
  · exact ((idle _).thenDo (idle _)).slow (by decide)
  · exact ((idle _).thenDo ((record .right b _).thenDo (record .right true _))).slow (by decide)
  · exact (((record .left b _).thenDo (record .left true _)).thenDo (idle _)).slow (by decide)
  · exact ((record .left b _).thenDo (record .left true _)).thenDo
      ((record .right b _).thenDo (record .right true _))

theorem out_append (p q : Bool) (u v z l r : Bits) :
    out p q (u++v) z l r=out p q v z (keep p u l) (keep q u r) := by
  simp only [out,keep_app]

end SafeFind.Stacks
