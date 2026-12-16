import Std.Tactic

namespace Frozen

abbrev Word := List Bool
abbrev Pattern := List (Option Bool)

def parity : Word → Bool
  | [] => false
  | b :: tail => b ^^ parity tail

def fits : Pattern → Word → Prop
  | [], [] => True
  | none :: p, _ :: w => fits p w
  | some b :: p, c :: w => b = c ∧ fits p w
  | _, _ => False

def zeroFill (p : Pattern) := p.map (fun b => b.getD false)

def finish : Pattern → Bool → Word
  | [], _ => []
  | some b :: p, t => b :: finish p (b ^^ t)
  | none :: p, t => (t ^^ parity (zeroFill p)) :: zeroFill p

theorem zeroFits (p : Pattern) : fits p (zeroFill p) := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    cases a <;> simp [zeroFill, fits] at * <;> exact ih

theorem completion (p : Pattern) (t : Bool) :
    fits p (finish p t) ∧ (none ∈ p → parity (finish p t) = t) := by
  induction p generalizing t with
  | nil => simp [finish, fits]
  | cons a p ih =>
    cases a with
    | none =>
      simp only [finish, fits, parity, zeroFits]
      cases t <;> cases parity (zeroFill p) <;> simp
    | some b =>
      obtain ⟨fits', ok⟩ := ih (b ^^ t)
      simp only [finish, fits, parity, fits', true_and]
      intro mem
      rw [ok (by simpa using mem)]
      cases b <;> cases t <;> rfl

/-- Copy the independent slots and recompute the final parity bit. -/
def restore (x : Word) := x.dropLast ++ [parity x.dropLast]

theorem append (w : Word) (b : Bool) : parity (w ++ [b]) = (parity w ^^ b) := by
  induction w with
  | nil => simp [parity]
  | cons a w ih =>
    simp only [List.cons_append, parity, ih]
    cases a <;> cases b <;> cases parity w <;> rfl

theorem restores (x : Word) (nonempty : x ≠ []) (even : parity x = false) :
    restore x = x := by
  have all := List.dropLast_concat_getLast nonempty
  have zero := congrArg parity all
  rw [append, even] at zero
  have eq : parity x.dropLast = x.getLast nonempty := by
    cases a : parity x.dropLast <;> cases b : x.getLast nonempty <;> simp_all
  rw [restore, eq, all]

variable {I : Type}

def first (test : I → Bool) : List I → Option I
  | [] => none
  | i :: is => if test i then some i else first test is

/-- The two lower answers at a candidate, assuming they are correct,
are defect and existence of an earlier good candidate. -/
theorem winning (test : I → Bool) (bank : List I) (i : I) :
    first test bank = some i ↔
    ∃ before after, bank = before ++ i :: after ∧
      (∀ j ∈ before, test j = false) ∧ test i = true := by
  constructor
  · induction bank with
    | nil => simp [first]
    | cons a l ih =>
      rw [first]
      split
      next ok =>
        intro eq
        cases eq
        exact ⟨[], l, rfl, by simp, ok⟩
      next no =>
        intro eq
        obtain ⟨u,v,rfl,neg,pos⟩ := ih eq
        exact ⟨a :: u,v,rfl, by simpa using And.intro (Bool.eq_false_iff.mpr no) neg,pos⟩
  · rintro ⟨u,v,rfl,neg,pos⟩
    induction u with
    | nil => simp [first, pos]
    | cons a u ih =>
      simp only [List.cons_append, first, neg a (by simp), Bool.false_eq_true, if_false]
      exact ih (fun j hj => neg j (by simp [hj]))

def targets (n : Nat) (mask : I → Pattern) : Option I → Word
  | none => List.replicate n false
  | some i => finish (mask i) false

theorem noExclusion (n : Nat) (mask : I → Pattern) (test : I → Bool)
    (bank : List I) (predicted : Word)
    (sound : ∀ i ∈ bank, test i = true → ¬ fits (mask i) predicted)
    (answer : predicted = targets n mask (first test bank)) :
    first test bank = none ∧ ∀ i ∈ bank, test i = false := by
  have noneSelected : first test bank = none := by
    cases h : first test bank with
    | none => rfl
    | some i =>
      obtain ⟨u,v,rfl,_,pos⟩ := (winning test bank i).mp h
      rw [h] at answer
      exact False.elim (sound i (by simp) pos (answer.symm ▸ (completion _ false).1))
  refine ⟨noneSelected, ?_⟩
  clear sound answer
  induction bank with
  | nil => simp
  | cons i l ih =>
    cases h : test i with
    | false =>
      simp only [first, h, Bool.false_eq_true, if_false] at noneSelected
      exact List.forall_mem_cons.mpr ⟨h, ih noneSelected⟩
    | true => simp [first, h] at noneSelected

theorem properCase (n : Nat) (positive : 0 < n) (mask : I → Pattern) (test : I → Bool)
    (bank : List I) (predicted : Word)
    (sound : ∀ i ∈ bank, test i = true → ¬ fits (mask i) predicted)
    (proper : ∀ i ∈ bank, test i = true → none ∈ mask i)
    (answer : predicted = restore (targets n mask (first test bank))) :
    predicted = List.replicate n false ∧ ∀ i ∈ bank, test i = false := by
  have fixed : restore (targets n mask (first test bank)) =
      targets n mask (first test bank) := by
    cases h : first test bank with
    | none =>
      apply restores
      · simp [targets, Nat.ne_of_gt positive]
      · simp only [targets]
        clear positive answer
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, parity, ih]
    | some i =>
      obtain ⟨u,v,rfl,_,pos⟩ := (winning test bank i).mp h
      have hole := proper i (by simp) pos
      apply restores
      · simp only [targets]
        cases he : mask i with
        | nil => simp [he] at hole
        | cons a l => cases a <;> simp [finish]
      · exact (completion _ false).2 hole
  rw [fixed] at answer
  obtain ⟨noneSel, disabled⟩ := noExclusion _ _ _ _ _ sound answer
  rw [noneSel] at answer
  exact ⟨answer, disabled⟩

def update : Word → Word → Bool → Word
  | b :: bs, s :: ss, value => (b ^^ (s && value)) :: update bs ss value
  | _, _, _ => []

theorem emit (w sel : Word) (value : Bool)
    (size : w.length = sel.length) :
    parity (update w sel value) = (parity w ^^ (parity sel && value)) := by
  induction w generalizing sel with
  | nil =>
    cases sel <;> simp [parity, update] at *
  | cons b w ih =>
    cases sel with
    | nil => simp at size
    | cons s ss =>
      simp only [parity, update, ih ss (by simpa using size)]
      cases value <;> cases b <;> cases s <;> cases parity w <;> cases parity ss <;> rfl

end Frozen

#print axioms Frozen.winning
#print axioms Frozen.noExclusion
#print axioms Frozen.properCase
#print axioms Frozen.emit
