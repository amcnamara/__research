import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Reversible two-site gates on a line

A program is an ordered list of permutations on neighboring cells. Each gate
counts as one serial layer. Routing moves a remote endpoint through adjacent
swaps and restores every intermediate cell. The same list induces a genuine
permutation on every finite register containing all its endpoints.
-/

namespace PhysicalPnp.ReversibleLine

variable {A I : Type} [DecidableEq I]

def putPair (i j : I) (p : Equiv.Perm (A × A)) (x : I → A) (k : I) : A :=
  if k = i then (p (x i, x j)).1 else if k = j then (p (x i, x j)).2 else x k

@[simp] theorem put_first (i j : I) (p : Equiv.Perm (A × A)) (x : I → A) :
    putPair i j p x i = (p (x i,x j)).1 := by simp [putPair]

@[simp] theorem put_second {i j : I} (h : i ≠ j) (p : Equiv.Perm (A × A)) (x : I → A) :
    putPair i j p x j = (p (x i,x j)).2 := by simp [putPair, h.symm]

theorem put_other {i j k : I} (h : k ≠ i) (h' : k ≠ j) (p : Equiv.Perm (A × A))
    (x : I → A) : putPair i j p x k = x k := by simp [putPair,h,h']

private theorem undo_pair {i j : I} (h : i ≠ j) (p : Equiv.Perm (A × A)) (x : I → A) :
    putPair i j p.symm (putPair i j p x) = x := by
  funext k
  by_cases hi : k = i
  · subst k; simp [put_second h]
  by_cases hj : k = j
  · subst k; simp [put_second h]
  simp [put_other hi hj]

def pairPerm (i j : I) (h : i ≠ j) (p : Equiv.Perm (A × A)) : Equiv.Perm (I → A) where
  toFun := putPair i j p
  invFun := putPair i j p.symm
  left_inv := undo_pair h p
  right_inv := undo_pair h p.symm

structure Gate (A : Type) where
  pos : ℕ
  table : Equiv.Perm (A × A)

abbrev Tape (A : Type) := ℕ → A

def Gate.perm (g : Gate A) : Equiv.Perm (Tape A) :=
  pairPerm g.pos (g.pos+1) (by omega) g.table

def run (cs : List (Gate A)) (x : Tape A) : Tape A := cs.foldl (fun y g => g.perm y) x

@[simp] theorem run_nil (x : Tape A) : run [] x = x := rfl
@[simp] theorem run_cons (g : Gate A) (gs : List (Gate A)) (x : Tape A) :
    run (g::gs) x = run gs (g.perm x) := rfl
@[simp] theorem run_single (g : Gate A) (x : Tape A) : run [g] x = g.perm x := rfl
@[simp] theorem run_append (c d : List (Gate A)) (x : Tape A) :
    run (c++d) x = run d (run c x) := List.foldl_append

def Fits (N : ℕ) (cs : List (Gate A)) : Prop := ∀ g ∈ cs, g.pos+1 < N

@[simp] theorem fits_nil (N : ℕ) : Fits N ([] : List (Gate A)) := by simp [Fits]
@[simp] theorem fits_cons (N : ℕ) (g : Gate A) (cs : List (Gate A)) :
    Fits N (g::cs) ↔ g.pos+1 < N ∧ Fits N cs := by simp [Fits]
@[simp] theorem fits_append (N : ℕ) (c d : List (Gate A)) :
    Fits N (c++d) ↔ Fits N c ∧ Fits N d := by
  simp only [Fits,List.mem_append]
  constructor
  · intro h
    exact ⟨fun g hg => h g (.inl hg), fun g hg => h g (.inr hg)⟩
  · rintro ⟨hc,hd⟩ g (hg | hg)
    · exact hc g hg
    · exact hd g hg

def finitePerm (N : ℕ) : (cs : List (Gate A)) → Fits N cs → Equiv.Perm (Fin N → A)
  | [], _ => Equiv.refl _
  | g :: gs, ok =>
    let h := (fits_cons N g gs).mp ok
    let i : Fin N := ⟨g.pos,by omega⟩
    let j : Fin N := ⟨g.pos+1,h.1⟩
    (pairPerm i j (by intro e; have := congrArg Fin.val e; dsimp [i,j] at this; omega) g.table).trans
      (finitePerm N gs h.2)

theorem finite_eq (N : ℕ) (cs : List (Gate A)) (ok : Fits N cs) (x : Tape A) :
    finitePerm N cs ok (fun i => x i.val) = fun i => run cs x i.val := by
  induction cs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    let h := (fits_cons N g gs).mp ok
    let i : Fin N := ⟨g.pos,by omega⟩
    let j : Fin N := ⟨g.pos+1,h.1⟩
    have step : putPair i j g.table (fun v : Fin N => x v.val) =
        fun v : Fin N => g.perm x v.val := by
      funext v
      simp only [Gate.perm, pairPerm, Equiv.coe_fn_mk,putPair,Fin.ext_iff]
      rfl
    change finitePerm N gs h.2 (putPair i j g.table (fun v : Fin N => x v.val)) = _
    rw [step,ih]; rfl

def swapTable (A : Type) : Equiv.Perm (A × A) := Equiv.prodComm A A

private theorem slide (a b : ℕ) (h : a < b) (p : Equiv.Perm (A × A)) (x : Tape A) :
    putPair b (b+1) (swapTable A)
      (putPair a b p (putPair b (b+1) (swapTable A) x)) = putPair a (b+1) p x := by
  have ab : a ≠ b := by omega
  have ac : a ≠ b+1 := by omega
  have bc : b ≠ b+1 := by omega
  have ba := ab.symm
  have ca := ac.symm
  funext k
  by_cases ka : k = a <;> by_cases kb : k = b <;> by_cases kc : k = b+1 <;>
    simp_all [putPair, swapTable, Equiv.prodComm_apply]

/-- The far endpoint is a+gap+1. A swap at its right end extends the route by one. -/
def walk (a : ℕ) (p : Equiv.Perm (A × A)) : ℕ → List (Gate A)
  | 0 => [⟨a,p⟩]
  | d+1 => let g := Gate.mk (a+d+1) (swapTable A); g :: (walk a p d ++ [g])

theorem walk_eq (a : ℕ) (p : Equiv.Perm (A × A)) (d : ℕ) (x : Tape A) :
    run (walk a p d) x = putPair a (a+d+1) p x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    simp only [walk,run_cons,run_append,run_single,ih]
    exact slide a (a+d+1) (by omega) p x

theorem walk_length (a : ℕ) (p : Equiv.Perm (A × A)) (d : ℕ) :
    (walk a p d).length = 2*d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [walk,ih]; omega

theorem walk_fits (a : ℕ) (p : Equiv.Perm (A × A)) (d N : ℕ) (h : a+d+1<N) :
    Fits N (walk a p d) := by
  induction d with
  | zero => simpa [walk] using h
  | succ d ih => simpa [walk,ih (by omega : a+d+1<N)] using (by omega : a+d+1+1<N)

def remote (i j : ℕ) (p : Equiv.Perm (A × A)) : List (Gate A) := walk i p (j-i-1)

theorem remote_eq {i j : ℕ} (h : i<j) (p : Equiv.Perm (A × A)) (x : Tape A) :
    run (remote i j p) x = putPair i j p x := by
  rw [remote,walk_eq,show i+(j-i-1)+1=j by omega]

theorem remote_length {i j N : ℕ} (h : j<N) (p : Equiv.Perm (A × A)) :
    (remote i j p).length ≤ 2*N := by rw [remote,walk_length]; omega

theorem remote_fits {i j N : ℕ} (h : i<j) (bound : j<N) (p : Equiv.Perm (A × A)) :
    Fits N (remote i j p) := walk_fits _ _ _ _ (by omega)

/-- A reversible update controlled by a preserved left operand. -/
def controlled (f : A → Equiv.Perm A) : Equiv.Perm (A × A) where
  toFun x := (x.1,f x.1 x.2)
  invFun x := (x.1,(f x.1).symm x.2)
  left_inv := by rintro ⟨v,w⟩; simp
  right_inv := by rintro ⟨v,w⟩; simp

theorem remote_control {i j : ℕ} (h : i<j) (f : A → Equiv.Perm A) (x : Tape A) :
    run (remote i j (controlled f)) x = Function.update x j (f (x i) (x j)) := by
  rw [remote_eq h]
  funext k
  by_cases ki : k=i <;> by_cases kj : k=j <;>
    simp_all [putPair,controlled,Function.update]

end PhysicalPnp.ReversibleLine
