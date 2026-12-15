import ExtractAssembly

/-! Lay the independent finite tape out on one binary string. The payload
of the uniform sampler consists solely of fair bits. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


open Source Schedule

abbrev Stream := ℕ → Bit

structure Layout (T : Type) where
  length : ℕ
  get : Stream → ℕ → T
  parse : Bits length ≃ T
  agrees : ∀ r b, parse (fun i => r (b+i.val)) = get r b

namespace Layout
variable {A B I : Type} {a n : ℕ}

def scalar : Layout Bit where
  length := 1
  get r b := r b
  parse := Equiv.funUnique _ _
  agrees := by intros; rfl

def word (a : ℕ) : Layout (Bits a) where
  length := a
  get r b := fun i => r (b+i.val)
  parse := Equiv.refl _
  agrees := by intros; rfl

def index (a : ℕ) : Layout (Fin (2^a)) where
  length := a
  get r b := digits a ((word a).get r b)
  parse := digits a
  agrees := by intros; rfl

def pair (s : Layout A) (t : Layout B) : Layout (A × B) where
  length := s.length + t.length
  get r b := (s.get r b,t.get r (b+s.length))
  parse :=
    (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bit)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr s.parse t.parse))
  agrees := by
    intro r b
    apply Prod.ext
    · exact s.agrees r b
    · change t.parse (fun i => r (b + (s.length+i.val))) = _
      simp only [← add_assoc]
      exact t.agrees r _

def array (e : I ≃ Fin n) (s : Layout A) : Layout (I → A) where
  length := n * s.length
  get r b := fun i => s.get r (b + s.length * (e i).val)
  parse :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bit)).trans
      ((Equiv.curry _ _ _).trans (e.symm.arrowCongr s.parse))
  agrees := by
    intro r b
    funext i
    change s.parse (fun j => r (b + (j.val + s.length * (e i).val))) = _
    simp only [add_comm _ (s.length * (e i).val),← add_assoc]
    exact s.agrees r _

def rows (a b : ℕ) : Layout (Rows (Fin a) (Fin b)) :=
  pair (word b) (array (Equiv.refl _) (word b))

def history (N : ℕ) : Layout (History N) :=
  let w := index (Nat.clog 2 (N+2))
  pair (pair w w) (rows N (q N - 1))

def privateTape (t : ℕ) : Layout (Reader.Coins t) :=
  pair scalar (pair (word t) scalar)

def draws (l d t : ℕ) :
    Layout (Walsh.Trial (Fin l) (Fin d) (Reader.Coins t)) :=
  pair (rows l d)
    (array (pairCode (Equiv.refl _) (digits _)) (privateTape _))

def all (e N : ℕ) : Layout (Tapes e N) :=
  array (Equiv.refl _) (pair (history N) (draws (ell e N) (widthTag N) (steps e N)))

def extend (w : Bits n) : Stream := fun i => if hi : i < n then w ⟨i,hi⟩ else 0

theorem get_zero (s : Layout A) (w : Bits s.length) : s.get (extend w) 0 = s.parse w := by
  rw [← s.agrees]
  simp [extend]

theorem measure (s : Layout A) [Fintype A] (f : A → ℝ) :
    (𝔼 w : Bits s.length, f (s.get (extend w) 0)) = 𝔼 x, f x := by
  simp_rw [get_zero]
  exact Fintype.expect_equiv s.parse _ _ fun _ => rfl

end Layout

def randomLength (c e n : ℕ) := (Layout.all e (count n (limit c e n))).length

def search {n : ℕ} (R : Reader Query) (c e : ℕ) (M : CNF n) (r : Stream) :=
  run R c e M ((Layout.all e _).get r 0)

theorem safe_stream {n} (R : Reader Query) (c e : ℕ) (M : CNF n) (r : Stream)
    (x : Bits n) (h : search R c e M r = some x) : verify M x = true :=
  run_safe _ _ _ _ _ _ h

set_option synthInstance.maxSize 4096 in
theorem yes_stream {n c e : ℕ} {R : Reader Query} {E : Tag} (premise : Bias R E c e)
    (M : CNF n) (hx : ∃ x, verify M x = true) :
    1/2 ≤ 𝔼 w : Bits (randomLength c e n), found (search R c e M (Layout.extend w)) := by
  unfold search randomLength
  rw [Layout.measure (Layout.all e (count n (limit c e n))) (fun d => found (run R c e M d))]
  exact run_yes premise M hx

#print axioms safe_stream
#print axioms yes_stream
end
end PublicExtraction
