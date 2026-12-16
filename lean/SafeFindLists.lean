import SafeFindCharge

/- The executable list combinators reduce to the finite syntax. -/
namespace SafeFind
namespace Prog
variable {A B C : Type} [Wire A] [Wire B] [Wire C]

theorem atom {f : A → B} (p : Prim f) : Prog f := ⟨_,.base p⟩
theorem lit {b : B} : Prog (fun _ : A => b) := ⟨_,.lit b⟩
theorem same : Prog (fun x : A => x) := atom .same

theorem seq {f : A → B} {g : B → C} (q : Prog g) (p : Prog f) :
    Prog (fun a => g (f a)) := by
  obtain ⟨_,p⟩ := p
  obtain ⟨_,q⟩ := q
  exact ⟨_,.seq p q⟩

theorem pair {f : A → B} {g : A → C} (p : Prog f) (q : Prog g) :
    Prog (fun a => (f a,g a)) := by
  obtain ⟨_,p⟩ := p
  obtain ⟨_,q⟩ := q
  exact ⟨_,.pair p q⟩

theorem test {p : A → Bool} {f g : A → B} (z : Prog p) (t : Prog f) (e : Prog g) :
    Prog (fun a => if p a then f a else g a) := by
  obtain ⟨_,p⟩ := z
  obtain ⟨_,q⟩ := t
  obtain ⟨_,s⟩ := e
  exact ⟨_,.test p q s⟩

theorem loop {n : A → ℕ} {s : A → B} {f : A × ℕ × B → B} (count : Prog n)
    (start : Prog s) (step : Prog f) (fit : Fits n s f) :
    Prog (fun a => advance s f a (n a)) := by
  obtain ⟨_,p⟩ := count
  obtain ⟨_,q⟩ := start
  obtain ⟨_,r⟩ := step
  exact ⟨_,.loop p q r fit⟩

theorem left {f : A → B × C} (p : Prog f) :
    Prog (fun x => (f x).1) := seq (atom .left) p

theorem right {f : A → B × C} (p : Prog f) :
    Prog (fun x => (f x).2) := seq (atom .right) p

theorem neg {f : A → Bool} (p : Prog f) :
    Prog (fun x => !(f x)) := seq (atom .neg) p

theorem length {f : A → List B} (p : Prog f) :
    Prog (fun x => (f x).length) := seq (atom .length) p

theorem tail {f : A → List B} (p : Prog f) :
    Prog (fun x => (f x).tail) := seq (atom .tail) p

theorem flat {f : A → List (List B)} (p : Prog f) :
    Prog (fun x => (f x).flatten) := seq (atom .flat) p

theorem range {f : A → ℕ} (p : Prog f) :
    Prog (fun x => List.range (f x)) := seq (atom .range) p

theorem plus {f : A → ℕ} {g : A → ℕ} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x + g x) := seq (atom .plus) (pair p q)

theorem times {f : A → ℕ} {g : A → ℕ} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x * g x) := seq (atom .times) (pair p q)

theorem minus {f : A → ℕ} {g : A → ℕ} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x - g x) := seq (atom .minus) (pair p q)

theorem lt {f : A → ℕ} {g : A → ℕ} (p : Prog f) (q : Prog g) :
    Prog (fun x => decide (f x < g x)) := seq (atom .lt) (pair p q)

theorem le {f : A → ℕ} {g : A → ℕ} (p : Prog f) (q : Prog g) :
    Prog (fun x => decide (f x ≤ g x)) := seq (atom .le) (pair p q)

theorem eq {f : A → ℕ} {g : A → ℕ} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x == g x) := seq (atom .eq) (pair p q)

theorem equal {f : A → Bool} {g : A → Bool} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x == g x) := seq (atom .equal) (pair p q)

theorem both {f : A → Bool} {g : A → Bool} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x && g x) := seq (atom .both) (pair p q)

theorem either {f : A → Bool} {g : A → Bool} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x || g x) := seq (atom .either) (pair p q)

theorem take {f : A → ℕ} {g : A → List B} (p : Prog f) (q : Prog g) :
    Prog (fun x => (g x).take (f x)) := seq (atom .take) (pair p q)

theorem cons {f : A → B} {g : A → List B} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x :: g x) := seq (atom .cons) (pair p q)

theorem append {f : A → List B} {g : A → List B} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x ++ g x) := seq (atom .append) (pair p q)

theorem get {f : A → List B} {g : A → ℕ} {h : A → B}
    (p : Prog f) (q : Prog g) (r : Prog h) :
    Prog (fun x => (f x).getD (g x) (h x)) := seq (atom .get) (pair p (pair q r))

theorem head {f : A → List B} {h : A → B} (p : Prog f) (r : Prog h) :
    Prog (fun x => (f x).headD (h x)) := by
  have e (l : List B) (b : B) : l.headD b = l.getD 0 b := by
    cases l <;> simp
  simp only [e]
  exact get p lit r

theorem map {l : A → List B} {f : A → B → C} (p : Prog l)
    (q : Prog (fun x : A × B => f x.1 x.2)) :
    Prog (fun a => (l a).map (f a)) := by
  obtain ⟨_,q⟩ := q
  exact seq (g:=fun x : A × List B => x.2.map (f x.1)) ⟨_,.batch q⟩ (pair same p)

theorem flatMap {l : A → List B} {f : A → B → List C} (p : Prog l)
    (q : Prog (fun x : A × B => f x.1 x.2)) :
    Prog (fun a => (l a).flatMap (f a)) := by
  simp only [List.flatMap_def]
  exact flat (map p q)

theorem filter {l : A → List B} {f : A → B → Bool} (p : Prog l)
    (q : Prog (fun x : A × B => f x.1 x.2)) :
    Prog (fun a => (l a).filter (f a)) := by
  have e (a : A) (bs : List B) :
      bs.filter (f a) = bs.flatMap (fun b => if f a b then [b] else []) := by
    induction bs with
    | nil => rfl
    | cons b l ih => cases h : f a b <;> simp [List.filter_cons,h,ih]
  simp only [e]
  exact flatMap (f:=fun a b => if f a b then [b] else []) p
    (test q (cons (right same) lit) lit)

theorem empty {l : A → List B} (p : Prog l) :
    Prog (fun a => (l a).isEmpty) := by
  have e (bs : List B) : bs.isEmpty = (bs.length == 0) := by
    cases bs <;> simp
  simp only [e]
  exact eq (length p) lit

theorem any {l : A → List B} {f : A → B → Bool} (p : Prog l)
    (q : Prog (fun x : A × B => f x.1 x.2)) :
    Prog (fun a => (l a).any (f a)) := by
  have e (a : A) (bs : List B) : bs.any (f a) = !(bs.filter (f a)).isEmpty := by
    induction bs with
    | nil => rfl
    | cons b l ih => cases h : f a b <;> simp [List.filter_cons,h,ih]
  simp only [e]
  exact neg (empty (filter p q))

theorem all {l : A → List B} {f : A → B → Bool} (p : Prog l)
    (q : Prog (fun x : A × B => f x.1 x.2)) :
    Prog (fun a => (l a).all (f a)) := by
  have e (a : A) (bs : List B) : bs.all (f a) = (bs.filter fun b => !(f a b)).isEmpty := by
    induction bs with
    | nil => rfl
    | cons b l ih => cases h : f a b <;> simp [List.filter_cons,h,ih]
  simp only [e]
  exact empty (filter (f:=fun a b => !(f a b)) p (neg q))

end Prog
end SafeFind
