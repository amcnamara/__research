import ExtractSelection

/-! Three fixed terms for all input lengths. The length term runs on a
blank environment. The other two always read the same finite random tape,
including when they recompute the selected attempt. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


structure SearchCode where
  length : Expr
  live : Expr
  digit : Expr

namespace SearchCode

variable (S : SearchCode) {n : ℕ}

def blank (n : ℕ) : Env := Env.init (n := n) (fun _ _ _ => false) (fun _ => 0)

def coins (n : ℕ) : ℕ := S.length.eval (blank n)

def read (M : CNF n) (s : Stream) : Option (Bits n) :=
  let v := Env.init M s
  if S.live.eval v = 1 then some (fun i => mark (S.digit.eval (v.push i.val) = 1))
  else none

def run (M : CNF n) (w : Bits (S.coins n)) : Option (Bits n) :=
  S.read M (Layout.extend w)

def work (M : CNF n) (s : Stream) : ℕ :=
  let v := Env.init M s
  2*n*n + n + 1 + S.length.work (blank n) + S.coins n + S.live.work v +
    ∑ i : Fin n, (S.digit.work (v.push i.val)+1)

def bound (n : ℕ) : ℕ :=
  2*n*n + n + 1 + S.length.budget n + S.length.budget n + S.live.budget n +
    n*(S.digit.budget n+1)

theorem poly : Poly S.bound := by
  have h := ((((Poly.const 2).mul Poly.size).mul Poly.size).add Poly.size).add (Poly.const 1)
  have ht := (h.add S.length.polynomial).add S.length.polynomial
  exact (ht.add S.live.polynomial).add (Poly.size.mul (S.digit.polynomial.add (Poly.const 1)))

theorem clock (M : CNF n) (s : Stream) : S.work M s ≤ S.bound n := by
  have h₀ : (blank n).fit n := ⟨le_rfl,fun _ => Nat.zero_le _⟩
  have h : (Env.init M s).fit n := ⟨le_rfl,fun _ => Nat.zero_le _⟩
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (S.length.cost _ _ h₀)) (S.length.fits _ _ h₀)) (S.live.cost _ _ h))
    (loop_le le_rfl fun i => Nat.add_le_add_right (S.digit.cost _ _ ?_) _)
  exact ⟨le_rfl,fun j => by simp only [Env.push,Env.init]; split <;> omega⟩

theorem coins_le (n : ℕ) : S.coins n ≤ S.bound n := by
  have h := S.length.fits (blank n) n ⟨le_rfl,fun _ => Nat.zero_le _⟩
  unfold coins bound
  omega

end SearchCode

theorem build (C : Capped) (c e : ℕ) :
    ∃ S : SearchCode, (∀ n, S.coins n = randomLength c e n) ∧
      ∀ {n} (M : CNF n) (s : Stream), S.read M s = search C.reader c e M s := by
  obtain ⟨a,ha⟩ := (Has.size SearchCode.blank).randLength c e
  obtain ⟨b,hb⟩ := present C c e (id : Env → Env)
  obtain ⟨d,hd⟩ := output_bit C c e (r := bind (id : Env → Env) (fun v => v.n)) Idx.arg
  refine ⟨⟨a,b,d⟩,ha,?_⟩
  intro n M s
  let v := Env.init M s
  change (if b.eval v = 1 then some (fun i : Fin n => mark (d.eval (v.push i.val) = 1))
    else none) = computed C c e v
  have hh := hb v
  simp only [id_eq] at hh
  rw [hh]
  cases h : computed C c e v with
  | none => simp [flag_eq,sees]
  | some y =>
    simp only [flag_eq,sees, Option.some.injEq, and_true, exists_eq', if_true]
    funext i
    have hx : d.eval (v.push i.val) =
        flag (sees (fun x => x i = 1) (computed C c e v)) := hd ⟨v,i⟩
    rw [hx, h,flag_eq]
    have hy : sees (fun x => x i = 1) (some y) ↔ y i = 1 := by simp [sees]
    rw [hy]
    rcases cases_bit (y i) with h' | h' <;> simp [mark,h']

#print axioms build

/-- Includes every bounded execution, even those on a NO. -/
def Verified (S : SearchCode) (d : ℕ) : Prop :=
  ∀ n (M : CNF n), S.coins n ≤ (n+2)^d ∧
    (∀ w : Bits (S.coins n),
      S.work M (Layout.extend w) ≤ (n+2)^d ∧
      ∀ y, S.run M w = some y → verify M y = true) ∧
    ((∃ x, verify M x = true) →
      1/2 ≤ 𝔼 w : Bits (S.coins n), found (S.run M w))

theorem forCaller (C : Capped) (c e : ℕ) :
    ∃ S : SearchCode, ∃ d : ℕ, ∀ E : Tag, Bias C.reader E c e → Verified S d := by
  obtain ⟨S,len,same⟩ := build C c e
  obtain ⟨d,hd⟩ := S.poly
  refine ⟨S,d,?_⟩
  intro E premise n M
  refine ⟨(S.coins_le n).trans (hd n),?_,?_⟩
  · intro w
    refine ⟨(S.clock _ _).trans (hd n),?_⟩
    intro y h
    exact safe_stream C.reader c e M (Layout.extend w) y ((same M _).symm ▸ h)
  · intro hx
    change 1/2 ≤ 𝔼 w : Bits (S.coins n), found (S.read M (Layout.extend w))
    rw [len]
    simp_rw [same M]
    exact yes_stream premise M hx

theorem compiled (C : Machine.Code) (c e : ℕ) :
    ∃ S : SearchCode, ∃ d : ℕ, ∀ E : Tag, Bias C.reader E c e → Verified S d :=
  forCaller (rawCaller C) c e

theorem uniformSearch {C : Machine.Code} {c e : ℕ} {E : Tag} (premise : Bias C.reader E c e) :
    ∃ S : SearchCode, ∃ d, Verified S d := by
  obtain ⟨S,d,h⟩ := compiled C c e
  exact ⟨S,d,h E premise⟩

#print axioms compiled
#print axioms uniformSearch

end Loop
end
end PublicExtraction
