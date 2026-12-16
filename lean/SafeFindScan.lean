import SafeFindVolume

/-! Read the prefix of exactly one typed value. On either auxiliary
stack record its bits in reverse, with a continuation marker per bit.
The two recording choices are independent. -/
namespace SafeFind.Stacks

def Scan (p q : Bool) (code : Cmd) (w : Bits) (n : ℕ) :=
  ∀ z l r, Runs code (w++z,l,r) (out p q w z l r) n

variable {p q : Bool} {a b : Cmd} {w v : Bits} {d k n : ℕ}

theorem Scan.weaken (h : Scan p q a w k) (le : k≤n) : Scan p q a w n :=
  fun _ _ _ => (h _ _ _).slow le

theorem Scan.next (s : Scan p q a w k) (t : Scan p q b v d) :
    Scan p q (.seq a b) (w++v) (k+d+1) := by
  intro z l r
  rw [List.append_assoc,out_append]
  exact (s (v++z) l r).thenDo (t ..)

def copy (p q : Bool) : Cmd := .read .data (sendBit p q true) (sendBit p q false)

theorem scan_bit (p q v : Bool) : Scan p q (copy p q) [v] 8 := by
  intro z l r
  cases v
  · exact zero .data _ (signal _ _ _ _ _ _)
  · exact one .data _ (signal _ _ _ _ _ _)

theorem count_scan (p q : Bool) (n : ℕ) : ∀ z l r : Bits,
    Runs (.spin .data (sendBit p q true)) (digits n++false::z,l,r)
      (out p q (digits n) z l r) (8*n+1) := by
  induction n with
  | zero => cases p <;> cases q <;> exact fun z l r => stop .data _ (z,l,r)
  | succ n ih =>
    intro z l r
    have e := more (signal p q true (digits n++false::z) l r)
      (ih z (keep p [true] l) (keep q [true] r))
    rw [digits_succ,show true::digits n=[true]++digits n from rfl,out_append]
    exact e.slow (by omega)

theorem num_scan (p q : Bool) (n : ℕ) :
    Scan p q (.seq (.spin .data (sendBit p q true)) (sendBit p q false))
        (serialize n) (8*n+9) := by
  intro z l r
  rw [put_num,List.append_assoc,out_append]
  exact ((count_scan p q n z l r).thenDo
    (signal p q false z _ _)).slow (by omega)

def items {X : Type} [Wire X] (l : List X) :=
  l.flatMap fun a => true::serialize a

theorem list_scan {X : Type} [Wire X] (P : ∀ x : X, Scan p q a (serialize x)
    (k * ((serialize x).length+1))) (xs : List X) : ∀ z l r : Bits,
    Runs (.spin .data (.seq (sendBit p q true) a)) (items xs++false::z,l,r)
      (out p q (items xs) z l r) ((k+9)*(items xs).length+1) := by
  induction xs with
  | nil => cases p <;> cases q <;> exact fun z l r => stop .data _ (z,l,r)
  | cons x xs ih =>
    intro z l r
    have p1 := (signal p q true (serialize x ++ (items xs++false::z)) l r).thenDo
      (P x _ _ _)
    have p2 := more p1 (ih z _ _)
    rw [show items (x::xs)=[true]++(serialize x++items xs) by simp [items],
      out_append,out_append,List.append_assoc,List.append_assoc]
    apply p2.slow
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.mul_add,Nat.add_mul,
      Nat.mul_one]
    omega

theorem scanner (p q : Bool) {X : Type} [c : Wire X] :
    ∃ a : Cmd, ∃ k : ℕ, ∀ x : X, Scan p q a (serialize x) (k*((serialize x).length+1)) := by
  induction c with
  | num =>
    refine ⟨_,9,fun x => (num_scan p q x).weaken ?_⟩
    simp [put_num,digits]
    omega
  | flag => exact ⟨_,8,fun x => (scan_bit p q x).weaken (by rw [put_bit]; simp)⟩
  | @pack A B _ _ h g =>
    obtain ⟨a,k,P⟩ := h
    obtain ⟨b,d,Q⟩ := g
    refine ⟨.seq a b,k+d+1,?_⟩
    rintro ⟨x,y⟩
    rw [put_pair]
    apply ((P x).next (Q y)).weaken
    simp only [List.length_append,Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega
  | @arr A _ h =>
    obtain ⟨a,k,P⟩ := h
    refine ⟨.seq (.spin .data (.seq (sendBit p q true) a)) (sendBit p q false),k+9,?_⟩
    intro l z s t
    rw [show serialize l=items l++[false] from rfl,List.append_assoc,out_append]
    apply ((list_scan P l z s t).thenDo (signal p q false z _ _)).slow
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.mul_add,Nat.mul_one]
    omega

#print axioms scanner
end SafeFind.Stacks
