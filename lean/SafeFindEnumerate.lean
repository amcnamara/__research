import SafeFindFrontier
import SafeFindCharge

/-! Project once in decreasing order and successively extend in the
reverse order. Neither loop needs a test of feasibility. -/
namespace SafeFind

abbrev Projection := ℕ × Table
abbrev Deck := List Table
abbrev Extension := ℕ × ℕ × Deck

def start (p : Projection) : Deck := [p.2]
def push (p : Projection × ℕ × Deck) : Deck :=
  hide (p.1.1 - (p.2.1+1)) (p.2.2.headD []) :: p.2.2

def down (n : ℕ) (t : Table) := advance start push (n,t)
def stack (n : ℕ) (t : Table) : Deck := down n t n
def level (n : ℕ) (t : Table) (i : ℕ) := (stack n t).getD i []

@[simp] theorem down_zero (n : ℕ) (t : Table) : down n t 0 = [t] := rfl
theorem down_succ (n : ℕ) (t : Table) (i : ℕ) :
    down n t (i+1) =
      hide (n-(i+1)) ((down n t i).headD []) :: down n t i := rfl

theorem past {n i k : ℕ} (h : i ≤ k) (t : Table) :
    (down n t k).getD (k-i) [] = (down n t i).headD [] := by
  induction k, h using Nat.le_induction with
  | base =>
    rw [Nat.sub_self]
    cases down n t i <;> simp
  | succ k h ih =>
    rw [down_succ,Nat.succ_sub h,List.getD_cons_succ,ih]

@[simp] theorem top (n : ℕ) (t : Table) : level n t n = t :=
  (show (down n t n).getD n [] = (down n t 0).headD [] from
    past (n:=n) (Nat.zero_le n) t)

theorem level_succ {i n : ℕ} (hi : i<n) (t : Table) :
    level n t i = hide i (level n t (i+1)) := by
  let j := n-(i+1)
  have e : n - (j+1) = i := by dsimp [j]; omega
  have s : n - j = i+1 := by dsimp [j]; omega
  have a := past (n:=n) (k:=n) (i:=j+1) (by omega) t
  have b := past (n:=n) (k:=n) (i:=j) (by omega) t
  rw [down_succ,e,List.headD_cons] at a
  rw [s] at b
  unfold level stack
  rw [a,b]

def seed (p : Extension) : List Word := [[]].take p.2.1
def next (p : Extension × ℕ × List Word) :=
  grow p.2.1 p.1.2.1 (p.1.2.2.getD (p.2.1+1) []) p.2.2

def up (p : Extension) := advance seed next p p.1

def enumerate (n c : ℕ) (t : Table) := up (n,c,stack n t)

theorem each_level {n i : ℕ} (h : i ≤ n) (t : Table) (c : ℕ) :
    Sample c (Joint i (level n t i)) (advance seed next (n,c,stack n t) i) := by
  induction i with
  | zero => exact root_sample ..
  | succ i ih =>
    have old := ih (by omega)
    rw [level_succ (i:=i) h] at old
    exact grow_sample old

theorem enumerate_sample (n c : ℕ) (t : Table) :
    Sample c (Joint n t) (enumerate n c t) := by
  have h := each_level (n:=n) le_rfl t c
  rw [top] at h
  exact h

#print axioms enumerate_sample

end SafeFind
