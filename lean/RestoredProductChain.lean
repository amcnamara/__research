import Std

/-! A hidden chain which is affine on the product fiber and full degree on the ambient cube. -/
namespace RestoredProductChain

abbrev Entry := Bool × Bool

def update (x : Bool) (u : Entry) := x ^^ (x && u.1 && u.2) ^^ u.1

def run (x : Bool) (us : List Entry) : Bool :=
  us.foldl update x

def visible (x : Bool) (us : List Entry) : Bool :=
  us.foldl (fun y u => y ^^ u.1) x

theorem compress (us : List Entry) (x : Bool)
    (ok : ∀ u ∈ us, (u.1 && u.2) = false) :
    run x us = visible x us := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih =>
    have e : update x u = (x ^^ u.1) := by
      have h := ok u (List.mem_cons_self ..)
      simp [update, Bool.and_assoc, h]
    change run (update x u) us = visible (x ^^ u.1) us
    rw [e]
    exact ih _ (fun v h => ok v (List.mem_cons_of_mem _ h))

def withHead (u : Entry) (us : List (List Entry)) := us.map (List.cons u)

def cube : Nat → List (List Entry)
  | 0 => [[]]
  | n+1 =>
    withHead (false,false) (cube n) ++ withHead (false,true) (cube n) ++
    withHead (true,false) (cube n) ++ withHead (true,true) (cube n)

def mass (x : Bool) (cs : List (List Entry)) :=
  cs.foldr (fun us b => run x us ^^ b) false

theorem append (x : Bool) (cs ds : List (List Entry)) :
    mass x (cs ++ ds) = (mass x cs ^^ mass x ds) := by
  induction cs with
  | nil => simp [mass]
  | cons u cs ih =>
    change (run x u ^^ mass x (cs ++ ds)) = ((run x u ^^ mass x cs) ^^ mass x ds)
    rw [ih, Bool.xor_assoc]

theorem prepend (x : Bool) (u : Entry) (cs : List (List Entry)) :
    mass x (withHead u cs) = mass (update x u) cs := by
  induction cs with
  | nil => rfl
  | cons t cs ih =>
    change (run (update x u) t ^^ mass x (withHead u cs)) =
        (run (update x u) t ^^ mass (update x u) cs)
    rw [ih]

theorem allWords (n : Nat) (x : Bool) : mass x (cube n) = x := by
  induction n generalizing x with
  | zero => cases x <;> rfl
  | succ n ih =>
    simp only [cube, append, prepend, ih]
    cases x <;> rfl

theorem top (n : Nat) : (mass false (cube n) ^^ mass true (cube n)) = true := by
  rw [allWords, allWords]
  rfl

#print axioms compress
#print axioms top
end RestoredProductChain
