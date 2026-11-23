import PhysicalPnp.ConeLoaderTable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-! Alternating full scans of a nonblank tape interval. A finite transducer may
rewrite every square, and its finite control decides at either boundary whether
to reverse or halt. The machine starts on the original input and certificate. -/
namespace PhysicalPnp.BinarySATSweep

open ConeLoader

structure Program (Q A : Type) where
  bit : Bool → A
  delimiter : A
  start : Q
  cell : Q → A → Q × A
  turn : Q → Q ⊕ Bool

def visit (f : Q → A → Q × A) (q : Q) : List A → Q × List A
  | [] => (q,[])
  | a::as =>
    let h := f q a
    let t := visit f h.1 as
    (t.1,h.2::t.2)

@[simp] theorem visit_length (f : Q → A → Q × A) (q : Q) (xs : List A) :
    (visit f q xs).2.length = xs.length := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih => simp [visit, ih]

def word (P : Program Q A) (x w : Word) := x.map P.bit ++ P.delimiter :: w.map P.bit

inductive Executes (P : Program Q A) : Q → List A → ℕ → Bool → Prop where
  | halt {q xs b} : P.turn (visit P.cell q xs).1 = .inr b → Executes P q xs 1 b
  | next {q xs r t b} : P.turn (visit P.cell q xs).1 = .inl r →
      Executes P r (visit P.cell q xs).2.reverse t b → Executes P q xs (t+1) b

private def move : Bool → Direction | true => .right | false => .left
private def stride (d : Bool) := (move d).offset

@[simp] private theorem opposite (d : Bool) : stride (!d) = -stride d := by cases d <;> rfl

private def input (P : Program Q A) : Mark → Option A
  | .blank => none
  | .bit b => some (P.bit b)
  | .delimiter => some P.delimiter

def table (P : Program Q A) : Table (Bool × Q) (Option A) where
  start := (true,P.start)
  input := input P
  act mode a := match a with
    | some v =>
      let step := P.cell mode.2 v
      ⟨move mode.1, .inl (mode.1,step.1), some step.2⟩
    | none => match P.turn mode.2 with
      | .inl r => ⟨move (!mode.1), .inl (!mode.1,r), none⟩
      | .inr b => ⟨.stay, .inr b, none⟩

private def row (a : ℤ → Option A) (d : Bool) (p : ℤ) : List A → Prop
  | [] => a p = none
  | v::vs => a p = some v ∧ row a d (p+stride d) vs

private theorem behind (a : ℤ → Option A) (d : Bool) (p j : ℤ) (v : Option A) (xs : List A)
    (outside : if d then j<p else p<j) (h : row a d p xs) : row (Function.update a j v) d p xs := by
  induction xs generalizing p with
  | nil =>
    have ne : p≠j := by cases d <;> simp_all <;> omega
    simpa [row, Function.update_of_ne ne] using h
  | cons x xs ih =>
    have ne : p≠j := by cases d <;> simp_all <;> omega
    exact ⟨(Function.update_of_ne ne ..).trans h.1, ih _ (by cases d <;> simp_all [stride, move, Direction.offset] <;> omega) h.2⟩

private def live (a : ℤ → Option A) (d : Bool) (p : ℤ) (q : Q) : Frame (Bool × Q) (Option A) :=
  ⟨p,.inl (d,q),a⟩

private theorem scan (P : Program Q A) (xs : List A) (a : ℤ → Option A) (d : Bool) (p : ℤ) (q : Q)
    (back : List A) (front : row a d p xs) (past : row a (!d) (p-stride d) back) :
    ∃ z k, (table P).run (live a d p q) xs.length = live z d k (visit P.cell q xs).1 ∧
      z k = none ∧ row z (!d) (k-stride d) ((visit P.cell q xs).2.reverse ++ back) := by
  induction xs generalizing a p q back with
  | nil => exact ⟨a,p,rfl,front,past⟩
  | cons x xs ih =>
    let z := Function.update a p (some (P.cell q x).2)
    have front' : row z d (p+stride d) xs := behind a d (p+stride d) p _ xs (by cases d <;> simp [stride, move, Direction.offset]) front.2
    have past' : row z (!d) p ((P.cell q x).2::back) := by
      refine ⟨Function.update_self .., ?_⟩
      rw [opposite, ← sub_eq_add_neg]
      exact behind a (!d) (p-stride d) p _ back (by cases d <;> simp [stride, move, Direction.offset]) past
    have step : (table P).step (live a d p q) = live z d (p+stride d) (P.cell q x).1 := by
      simp [Table.step, live, table, front.1, stride, z]
    obtain ⟨z',k,run,blank,rev⟩ := ih z (p+stride d) (P.cell q x).1 ((P.cell q x).2::back)
      front' (by simpa using past')
    refine ⟨z',k,?_,blank,?_⟩
    · rw [List.length_cons, Nat.add_comm xs.length 1, Table.run_add]
      change (table P).run ((table P).step (live a d p q)) xs.length = _
      rw [step]; exact run
    · simpa [visit, List.append_assoc] using rev

private theorem simulate (P : Program Q A) {q : Q} {xs : List A} {t : ℕ} {b : Bool}
    (h : Executes P q xs t b) (a : ℤ → Option A) (d : Bool) (p : ℤ)
    (front : row a d p xs) (past : row a (!d) (p-stride d) []) :
    ((table P).run (live a d p q) (t*(xs.length+1))).ctrl = .inr b := by
  induction h generalizing a d p with
  | @halt q xs b ends =>
    obtain ⟨z,k,done,blank,_⟩ := scan P xs a d p q [] front past
    rw [Nat.one_mul, Table.run, done]
    simp [Table.step, live, table, blank, ends]
  | @next q xs r t b turns more ih =>
    obtain ⟨z,k,done,blank,rev⟩ := scan P xs a d p q [] front past
    have turn : (table P).run (live a d p q) (xs.length+1) = live z (!d) (k-stride d) r := by
      rw [Table.run, done]
      have same := Function.update_eq_self (f := z) (a := k)
      rw [blank] at same
      simp [Table.step, live, table, blank, turns, same]
      change k+stride (!d) = k-stride d
      rw [opposite, sub_eq_add_neg]
    have later := ih z (!d) (k-stride d) (by simpa using rev) (by simpa [row] using blank)
    rw [show (t+1)*(xs.length+1) = (xs.length+1)+t*(xs.length+1) by ring, Table.run_add, turn]
    simpa using later

private theorem raw_row (P : Program Q A) (x w : Word) :
    row (input P ∘ layout x w) true 0 (word P x w) := by
  let raw := x.map Mark.bit ++ .delimiter :: w.map Mark.bit
  have all : raw.map (input P) = (word P x w).map some := by
    simp [raw, word, List.map_map, Function.comp_def, input]
  have value (i : ℕ) : (input P ∘ layout x w) i = (word P x w)[i]? := by
    have h := congrArg (fun l => l[i]?) all
    simp only [List.getElem?_map] at h
    change input P ((if (i:ℤ)<0 then .blank else
      (x.map Mark.bit ++ [.delimiter] ++ w.map Mark.bit)[(i:ℤ).toNat]?.getD .blank)) = _
    simp only [Int.natCast_nonneg, not_lt.mpr, if_false, Int.toNat_natCast, List.append_assoc,
      List.cons_append, List.nil_append]
    change input P (raw[i]?.getD .blank) = _
    cases ha : raw[i]? <;> cases hb : (word P x w)[i]? <;> simp_all [input]
  have tail (ys : List A) (i : ℕ) (eq : ∀ j : ℕ, (input P ∘ layout x w) (i+j:ℕ) = ys[j]?) :
      row (input P ∘ layout x w) true i ys := by
    induction ys generalizing i with
    | nil => simpa [row] using eq 0
    | cons v vs ih =>
      refine ⟨by simpa using eq 0, ?_⟩
      change row _ true ((i:ℤ)+1) vs
      rw [← Nat.cast_succ]
      exact ih (i+1) (fun j => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using eq (j+1))
  exact tail _ 0 (by simpa using value)

/-- One abstract sweep, in either direction, takes exactly one transition per
data square and one boundary transition on the original numerical machine. -/
noncomputable def machine [Fintype Q] [Fintype A] (P : Program Q A) : Machine :=
  (table P).machine (Fintype.equivFin _) (Fintype.equivFin _)

theorem runs [Fintype Q] [Fintype A] (P : Program Q A) (x w : Word) {t : ℕ} {b : Bool}
    (h : Executes P P.start (word P x w) t b) :
    ((machine P).run ((machine P).initial x w) (t*(x.length+w.length+2))).control = .halt b := by
  apply (table P).machine_halts_pair
  have k := simulate P h (input P ∘ layout x w) true 0 (raw_row P x w)
    (by simp [row, stride, move, Direction.offset, Function.comp_def, input, layout])
  simpa [word, Table.initialPair, table, live, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using k

end PhysicalPnp.BinarySATSweep
