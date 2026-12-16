import SafeFindUnmarked

/- One absolute position chosen before either input is known.
   The tape includes the genuine width, history and trailing inventory. -/
namespace OneHistoryRead
open SafeFind

def entry (e : Ban) := true :: serialize e
def size (e : Ban) := e.1.1 + e.1.2 + 5

theorem length_entry (e : Ban) : (entry e).length = size e := by
  rcases e with ⟨⟨i,j⟩,s,t⟩
  simp [entry,size,put_pair,put_num,put_bit,digits]
  omega

def prefixBits (h : ℕ) (l : History) :=
  serialize h ++ l.flatMap entry

theorem prefix_eq (h : ℕ) (l r : History) :
    serialize h ++ serialize (l++r) = prefixBits h l ++ serialize r := by
  change serialize h ++ ((l++r).flatMap entry ++ [false]) =
    (serialize h ++ l.flatMap entry) ++ (r.flatMap entry ++ [false])
  simp

private theorem head_read (e : Ban) (w : Word) (i : ℕ) (h : i ≤ e.1.1) :
    (entry e ++ w)[i+1]? = some (decide (i < e.1.1)) := by
  rcases e with ⟨⟨n,j⟩,s,t⟩
  change i ≤ n at h
  simp only [entry,put_pair,put_num,List.cons_append,List.getElem?_cons_succ,
    List.append_assoc]
  have len : (digits n).length = n := by simp [digits]
  by_cases h' : i < n
  · have h'' : i < (digits n).length := by omega
    rw [List.getElem?_append_left h'',List.getElem?_eq_getElem h'']
    simp [digits,h']
  · have : i = n := by omega
    subst i
    rw [List.getElem?_append_right (by omega),len,Nat.sub_self]
    simp

private theorem after (p a r : Word) (k : ℕ) :
    (p ++ (a ++ r))[p.length + a.length + (k + 1)]? = r[k+1]? := by
  rw [← List.append_assoc,List.getElem?_append_right (by simp),
    List.length_append]
  simp

def pick (b : Bool) (a c : Ban) := if b then c else a

theorem one (p : Word) (a b c d : Ban) (u v : Bool)
    (shift : size a < size b) (small : size b ≤ size a + c.1.1)
    (second : c.1.1 < d.1.1) (w : Word) :
    (p ++ (entry (pick u a b) ++ (entry (pick v c d) ++ w)))[p.length + size a + (c.1.1 + 1)]? = some (u || v) := by
  let k := size a + c.1.1 - size (pick u a b)
  have eq : p.length + size a + (c.1.1 + 1) =
      p.length + (entry (pick u a b)).length + (k + 1) := by
    rw [length_entry]
    cases u <;> simp [k,pick]
    omega
  have le : k ≤ (pick v c d).1.1 := by
    cases u <;> cases v <;> simp [k,pick] <;> omega
  rw [eq,after,head_read _ _ _ le]
  cases u <;> cases v <;> simp [k,pick] <;> omega

private theorem lead (a : Ban) (l : History) : serialize (a::l) = entry a ++ serialize l :=
  put_cons a l

theorem packet (h : ℕ) (l r : History) (a b c d : Ban) (u v : Bool)
    (shift : size a < size b) (small : size b ≤ size a + c.1.1)
    (second : c.1.1 < d.1.1) (w : Word) :
    bit ((serialize h ++ serialize (l ++ pick u a b :: pick v c d :: r)) ++ w)
      ((prefixBits h l).length + size a + (c.1.1 + 1)) = (u || v) := by
  rw [bit,List.getD_eq_getElem?_getD,prefix_eq,List.append_assoc]
  rw [lead,lead,List.append_assoc (entry (pick u a b)),List.append_assoc (entry (pick v c d)),
      one _ _ _ _ _ _ _ shift small second]
  rfl

theorem restore (a b c d : Ban) (u v : Bool) :
    size (pick u a b) + size (pick v c d) +
      size (pick u b a) + size (pick v d c) =
    size a + size b + size c + size d := by
  cases u <;> cases v <;> simp [pick] <;> omega

theorem copy (x a b : Bool) :
    ((x = true → a = true) ∧ (a = true → b = true) ∧ (b = true → x = true)) ↔
      a = x ∧ b = x := by
  cases x <;> cases a <;> cases b <;> decide

def allowed (x y : ℕ → Bool) (a b : ℕ) := y a = x a ∨ y b ≠ x a

/-- Before joining i to j, both logical representatives can be set arbitrarily. -/
theorem four (x : ℕ → Bool) (i j : ℕ) (ij : i < j) (u v : Bool) :
    ∃ y, y i = u ∧ y j = v ∧
      ∀ a b, a < b → (a < i ∨ a = i ∧ b < j) → allowed x y a b := by
  let y := fun a => if a < i then x a else if a = i then u
                     else if a = j then v else !x i
  refine ⟨y,by simp [y,ne_of_lt ij],by simp [y,ne_of_gt ij,show ¬j<i by omega],?_⟩
  intro a b ab prev
  rcases prev with lt|⟨rfl,h⟩
  · left; simp [y,lt]
  · right
    simp [y,ne_of_gt ab,ne_of_lt h,show ¬b<a by omega]

/-- The chosen order of extremes removes a setting at any two sites
    between the endpoints, including on nonconstant relaxed paths. -/
theorem remove (s lo hi a b v w : Bool)
    (av : a = true → v = true) (bv : b = true → w = true)
    (sa : lo = true → a = true) (sb : hi = true → b = true)
    (ban : if s then lo = true ∨ w = false else v = false ∨ hi = true) :
    a = s ∨ b ≠ s := by
  revert s lo hi a b v w
  decide

#print axioms packet
#print axioms restore
#print axioms copy
#print axioms four
#print axioms remove

end OneHistoryRead
