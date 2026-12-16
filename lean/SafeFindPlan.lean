import SafeFindData

/-!
A first-order programming calculus. Every derivation uses fixed finite
literals and fixed subprograms. The fee index counts the selected branch
and every executed body. A loop must prove one polynomial bound on its
intermediate records, independent of any semantic promise.
-/
namespace SafeFind

inductive Prim : {X Y : Type} → [Wire X] → [Wire Y] → (X → Y) → Prop where
  | same {A} [Wire A] : Prim (fun a : A => a)
  | left {A B} [Wire A] [Wire B] : Prim (Prod.fst : A × B → A)
  | right {A B} [Wire A] [Wire B] : Prim (Prod.snd : A × B → B)
  | plus : Prim (fun p : ℕ × ℕ => p.1+p.2)
  | times : Prim (fun p : ℕ × ℕ => p.1*p.2)
  | minus : Prim (fun p : ℕ × ℕ => p.1-p.2)
  | lt : Prim (fun p : ℕ × ℕ => decide (p.1 < p.2))
  | le : Prim (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
  | eq : Prim (fun p : ℕ × ℕ => p.1 == p.2)
  | equal : Prim (fun p : Bool × Bool => p.1 == p.2)
  | neg : Prim (fun x : Bool => !x)
  | both : Prim (fun p : Bool × Bool => p.1 && p.2)
  | either : Prim (fun p : Bool × Bool => p.1 || p.2)
  | length {A} [Wire A] : Prim (List.length : List A → ℕ)
  | take {A} [Wire A] : Prim (fun p : ℕ × List A => p.2.take p.1)
  | get {A} [Wire A] : Prim (fun p : List A × ℕ × A => p.1.getD p.2.1 p.2.2)
  | cons {A} [Wire A] : Prim (fun p : A × List A => p.1 :: p.2)
  | tail {A} [Wire A] : Prim (List.tail : List A → List A)
  | append {A} [Wire A] : Prim (fun p : List A × List A => p.1 ++ p.2)
  | flat {A} [Wire A] : Prim (List.flatten : List (List A) → List A)
  | range : Prim List.range

def fillPrice (n : ℕ) := (n+1)*(n+1)
def passPrice (n : ℕ) := fillPrice (fillPrice n)

variable {A B C : Type} [Wire A] [Wire B] [Wire C]

def advance (start : A → B) (body : A × ℕ × B → B) (a : A) : ℕ → B
  | 0 => start a
  | j+1 => body (a,j,advance start body a j)

/-- Limit on stored states, over every argument of the loop. -/
def Fits (times : A → ℕ) (start : A → B) (body : A × ℕ × B → B) : Prop :=
  ∃ p : Bound, ∀ a j, j ≤ times a → wt (advance start body a j) ≤ p.eval (wt a)

def rounds (times : A → ℕ) (start : A → B) (body : A × ℕ × B → B)
    (bill : A × ℕ × B → ℕ) (a : A) :=
  ((List.range (times a)).map fun i => bill (a,i,advance start body a i)).sum

inductive Plan : {X Y : Type} → [Wire X] → [Wire Y] → (X → Y) → (X → ℕ) → Prop where
  | base {A B} [Wire A] [Wire B] {f : A → B} (ok : Prim f) : Plan f (fun a => passPrice (wt a))
  | lit {A B} [Wire A] [Wire B] (b : B) : Plan (fun _ : A => b) (fun _ => wt b + 1)
  | seq {A B C} [Wire A] [Wire B] [Wire C] {f : A → B} {g : B → C} {t : A → ℕ} {u : B → ℕ} (p : Plan f t)
        (q : Plan g u) : Plan (fun a => g (f a)) (fun a => t a + u (f a) + 1)
  | pair {A B C} [Wire A] [Wire B] [Wire C] {f : A → B} {g : A → C} {t u : A → ℕ} (p : Plan f t) (q : Plan g u) :
        Plan (fun a => (f a,g a)) (fun a => t a + u a + 1)
  | test {A B} [Wire A] [Wire B] {p : A → Bool} {f g : A → B} {r t u : A → ℕ} (hp : Plan p r)
        (yes : Plan f t) (no : Plan g u) :
        Plan (fun a => if p a then f a else g a)
          (fun a => r a + (if p a then t a else u a) + 1)
  | batch {A B C} [Wire A] [Wire B] [Wire C] {f : A × B → C} {t : A × B → ℕ} (body : Plan f t) :
        Plan (fun x : A × List B => x.2.map fun b => f (x.1,b))
          (fun x => passPrice (wt x) + (x.2.map fun b => t (x.1,b)).sum)
  | loop {A B} [Wire A] [Wire B] {n : A → ℕ} {s : A → B} {f : A × ℕ × B → B} {r t : A → ℕ}
        {u : A × ℕ × B → ℕ} (count : Plan n r) (start : Plan s t) (step : Plan f u)
        (fit : Fits n s f) :
        Plan (fun a => advance s f a (n a))
          (fun a => r a + t a + n a + rounds n s f u a + 1)

def Prog (f : A → B) : Prop := ∃ t, Plan f t

/-- Cost of the primitive list traversals and scalar operations. -/
theorem Prim.output {f : A → B} (pf : Prim f) (a : A) : wt (f a) ≤ fillPrice (wt a) := by
  have large (z : ℕ) : z+1 ≤ fillPrice z :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  induction pf with
  | same => exact le_trans (Nat.le_succ _) (large _)
  | times =>
    exact Nat.mul_le_mul (show a.1 ≤ (a.1+a.2)+1 by omega) (show a.2 ≤ (a.1+a.2)+1 by omega)
  | length =>
    exact le_trans (length_le_wt a) (le_trans (Nat.le_succ _) (large _))
  | take =>
    refine (wt_take ..).trans (le_trans ?_ (large _))
    change wt a.2 ≤ wt a.1 + wt a.2 + 1
    omega
  | get =>
    rcases a with ⟨l,i,d⟩
    simp only [List.getD_eq_getElem?_getD,wt_pair,wt_num]
    refine le_trans ?_ (large _)
    by_cases h : i < l.length
    · rw [List.getElem?_eq_getElem h,Option.getD_some]
      have := wt_le_of_mem (List.getElem_mem h)
      omega
    · rw [List.getElem?_eq_none (by omega),Option.getD_none]
      omega
  | tail =>
    cases a <;> refine le_trans ?_ (large _) <;>
      simp only [List.tail_cons,List.tail_nil,wt_cons,wt_nil] <;> omega
  | flat => exact (wt_flat a).trans ((Nat.le_succ _).trans (large _))
  | range =>
    apply le_trans (wt_le_of_all (r:=a) (by
      intro i hi
      exact (List.mem_range.mp hi).le))
    rw [List.length_range,wt_num]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  | neg => exact (show 1 ≤ 1+1 by decide).trans (large 1)
  | _ =>
    rcases a with ⟨u,v⟩
    refine le_trans ?_ (large _)
    simp only [wt_pair,wt_num,wt_flag,wt_cons,wt_append]
    omega

end SafeFind
