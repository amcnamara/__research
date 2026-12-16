import SafeFindLists

/-! The finite data wires have a fixed unambiguous binary serialization.
List members carry a continue bit, and numbers are unary with terminator.
No operation reads encoded functions or proofs. -/
namespace SafeFind

def digits (n : ℕ) : List Bool := (List.range n).map (fun _ => true)

def serialize {A : Type} [c : Wire A] : A → List Bool := match c with
  | .num => fun n => digits n ++ [false]
  | .flag => fun b => [b]
  | @Wire.arr X f => fun l => (l.flatMap (fun a => true :: @serialize X f a)) ++ [false]
  | @Wire.pack X Y f g => fun p => @serialize X f p.1 ++ @serialize Y g p.2

variable {A B : Type} [Wire A] [Wire B]

theorem digits_zero : digits 0 = [] := rfl

theorem digits_succ (n : ℕ) : digits (n+1) = true :: digits n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have p (k : ℕ) : digits (k+1) = digits k ++ [true] := by
      simp [digits,List.range_succ]
    rw [p (n+1),ih,List.cons_append,← p n,ih]

theorem put_num (n : ℕ) : serialize n = digits n ++ [false] := rfl
theorem put_bit (b : Bool) : serialize b = [b] := rfl
theorem put_nil : serialize ([] : List A) = [false] := rfl
theorem put_cons (a : A) (l : List A) :
    serialize (a::l) = true :: (serialize a ++ serialize l) := by
  change ((a::l).flatMap (fun x => true :: serialize x)) ++ [false] =
    true :: (serialize a ++ ((l.flatMap (fun x => true :: serialize x)) ++ [false]))
  simp

theorem put_pair (x : A) (y : B) :
    serialize (x,y) = serialize x ++ serialize y := rfl

def UniqueCode (A : Type) [Wire A] : Prop :=
  ∀ x y : A, ∀ r s : List Bool, serialize x ++ r = serialize y ++ s → x = y ∧ r = s

theorem parse_unique {X : Type} [c : Wire X] : UniqueCode X := by
  induction c with
  | num =>
    intro x
    induction x with
    | zero =>
      intro y r s h
      cases y <;> simp [put_num,digits_zero,digits_succ] at h ⊢
      exact h
    | succ x ih =>
      intro y r s h
      cases y with
      | zero => simp [put_num,digits_zero,digits_succ] at h
      | succ y =>
        simp only [put_num,digits_succ,List.cons_append,List.cons.injEq,true_and] at h
        obtain ⟨e,k⟩ := ih y r s h
        exact ⟨congrArg Nat.succ e,k⟩
  | flag =>
    intro x y r s h
    simpa only [put_bit,List.singleton_append,List.cons.injEq] using h
  | @pack A B c d h k =>
    rintro ⟨x,y⟩ ⟨u,v⟩ r s e
    rw [put_pair,put_pair,List.append_assoc,List.append_assoc] at e
    obtain ⟨rfl,w⟩ := h _ _ _ _ e
    obtain ⟨rfl,rfl⟩ := k _ _ _ _ w
    exact ⟨rfl,rfl⟩
  | @arr A c h =>
    intro x
    induction x with
    | nil =>
      intro y r s e
      cases y <;> simp [put_nil,put_cons] at e ⊢
      exact e
    | cons x xs ih =>
      intro y r s e
      cases y with
      | nil => simp [put_nil,put_cons] at e
      | cons y ys =>
        simp only [put_cons,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at e
        obtain ⟨rfl,w⟩ := h _ _ _ _ e
        obtain ⟨rfl,rfl⟩ := ih _ _ _ w
        exact ⟨rfl,rfl⟩

theorem serial_inj : Function.Injective (serialize : A → List Bool) :=
  fun x y h => (parse_unique x y [] [] (by rw [h])).1

theorem serial_code {X : Type} [c : Wire X] : Prog (serialize : X → List Bool) := by
  induction c with
  | num =>
    have d : Prog digits := Prog.map (f:=fun _ _ => true) (Prog.range Prog.same) Prog.lit
    exact Prog.append d Prog.lit
  | flag => exact Prog.cons Prog.same Prog.lit
  | @pack A B c d h k =>
    exact Prog.append (h.seq (Prog.left Prog.same)) (k.seq (Prog.right Prog.same))
  | @arr A c h =>
    have each := Prog.flatMap (l:=fun l : List A => l)
      (f:=fun _ x => true :: serialize x) Prog.same
      (Prog.cons Prog.lit (h.seq (Prog.right Prog.same)))
    exact Prog.append each Prog.lit

theorem serialize.program {f : A → B} (h : Prog f) :
    Prog (fun a => serialize (f a)) := Prog.seq serial_code h

#print axioms serial_inj
#print axioms serial_code

end SafeFind
