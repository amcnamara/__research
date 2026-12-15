import ExtractDigits
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-! A proper clause forbids one reading of three distinct variables.
The dense table takes the union of wrong readings in all local gates,
forgetting the gate index. Every permutation reads the same clause. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Source
variable {I G J : Type}

def Three (x y z : I) := x ≠ y ∧ x ≠ z ∧ y ≠ z

structure Gate (I : Type) where
  x : I
  y : I
  z : I
  test : Bit → Bit → Bit → Prop

def Gate.holds (g : Gate I) (w : Word I) := g.test (w g.x) (w g.y) (w g.z)

def Gate.touch (g : Gate I) (x y z : I) : Prop :=
  ∀ i, i = g.x ∨ i = g.y ∨ i = g.z → i = x ∨ i = y ∨ i = z

def Gate.map (f : I → J) (g : Gate I) : Gate J := ⟨f g.x, f g.y, f g.z, g.test⟩

abbrev Form (I : Type) := I → I → I → Bit → Bit → Bit → Prop
def Proper (F : Form I) : Prop := ∀ x y z a b c, F x y z a b c → Three x y z

def Models (F : Form I) (w : Word I) : Prop := ∀ x y z, ¬ F x y z (w x) (w y) (w z)

def recording [DecidableEq I] (x y : I) (a b c : Bit) : Word I :=
  fun i => if i=x then a else if i=y then b else c

def compile [DecidableEq I] (g : G → Gate I) : Form I :=
  fun x y z a b c => Three x y z ∧
    ∃ e, (g e).touch x y z ∧ ¬ (g e).holds (recording x y a b c)

theorem proper_compile [DecidableEq I] (g : G → Gate I) : Proper (compile g) :=
  fun _ _ _ _ _ _ h => h.1

theorem same_reading [DecidableEq I] (g : Gate I) (w : Word I)
    {x y z : I} (hd : Three x y z) (hp : g.touch x y z) :
    g.holds (recording x y (w x) (w y) (w z)) ↔ g.holds w := by
  have he (i : I) (h : i=g.x ∨ i=g.y ∨ i=g.z) :
      recording x y (w x) (w y) (w z) i = w i := by
    rcases hp i h with h'|h'|h'
    · simp [recording,h']
    · simp [recording,h',hd.1.symm]
    · simp [recording,h',hd.2.1.symm,hd.2.2.symm]
  unfold Gate.holds
  rw [he _ (Or.inl rfl),he _ (Or.inr (Or.inl rfl)),he _ (Or.inr (Or.inr rfl))]

theorem models_compile [DecidableEq I] (g : G → Gate I)
    (ok : ∀ e, Three (g e).x (g e).y (g e).z) (w : Word I) :
    Models (compile g) w ↔ ∀ e, (g e).holds w := by
  constructor
  · intro h e
    have idt : (g e).touch (g e).x (g e).y (g e).z := fun _ q => q
    by_contra hn
    exact h _ _ _ ⟨ok e,e,idt,mt (same_reading (g e) w (ok e) idt).mp hn⟩
  · rintro h x y z ⟨hd,e,ht,hn⟩
    exact hn ((same_reading _ _ hd ht).mpr (h e))

theorem models_map [DecidableEq J] (g : G → Gate I)
    (ok : ∀ e, Three (g e).x (g e).y (g e).z) (f : I ≃ J) (w : Word J) :
    Models (compile (fun e => (g e).map f)) w ↔ ∀ e, (g e).holds (w ∘ f) := by
  have hp (e : G) : Three ((g e).map f).x ((g e).map f).y ((g e).map f).z := by
    simp only [Three,Gate.map,ne_eq,EmbeddingLike.apply_eq_iff_eq]
    exact ok e
  exact models_compile _ hp w

/-- The name order is a mixed radix order, independent of the active clauses. -/
abbrev Site (n K : ℕ) :=
  Fin 3 ⊕ Fin n ⊕ (Fin n × Fin (n+1)) ⊕
    (Slots K × Fin (n+1) × Fin (D K)) ⊕ (Slots K × Fin n)

def count (n K : ℕ) :=
  3 + (n + (n*(n+1) + (D K * D K * ((n+1) * D K) + D K * D K * n)))

def sumCode {a b : ℕ} (f : I ≃ Fin a) (g : J ≃ Fin b) : (I ⊕ J) ≃ Fin (a+b) :=
  (Equiv.sumCongr f g).trans finSumFinEquiv

def pairCode {a b : ℕ} (f : I ≃ Fin a) (g : J ≃ Fin b) : I × J ≃ Fin (a*b) :=
  (Equiv.prodCongr f g).trans finProdFinEquiv

def number (n K : ℕ) : Site n K ≃ Fin (count n K) :=
  sumCode (Equiv.refl _) (sumCode (Equiv.refl _)
    (sumCode finProdFinEquiv
      (sumCode (pairCode finProdFinEquiv finProdFinEquiv)
        (pairCode finProdFinEquiv (Equiv.refl _)))))

variable {n K : ℕ}

def pad (i : Fin 3) : Site n K := .inl i
def original (i : Fin n) : Site n K := .inr (.inl i)
def cell (j : Fin n) (k : Fin (n+1)) : Site n K := .inr (.inr (.inl (j,k)))
def stage (d : Slots K) (k : Fin (n+1)) (c : Fin (D K)) : Site n K :=
  .inr (.inr (.inr (.inl (d,k,c))))
def data (d : Slots K) (i : Fin n) : Site n K := .inr (.inr (.inr (.inr (d,i))))

def tagged (d : Slots K) : Option (Fin n) → Site n K
  | none => stage d (Fin.last n) 0
  | some i => data d i

def extension (M : CNF n) (x : Bits n) : Word (Site n K)
  | .inl _ => 0
  | .inr (.inl i) => x i
  | .inr (.inr (.inl (j,k))) => sat M x j k
  | .inr (.inr (.inr (.inl (d,k,c)))) => passes x d k c
  | .inr (.inr (.inr (.inr (d,i)))) => passes x d (Fin.last n) 0 * x i

theorem extension_tag (M : CNF n) (x : Bits n) (d : Slots K) (i : Option (Fin n)) :
    extension M x (tagged d i) = extra K (K+1) (value x) x d i := by
  cases i <;> simp only [extension,tagged,data,stage,passes_end,extra,payload,modulus,mark]
  all_goals split <;> simp

#print axioms models_map
#print axioms extension_tag
end Source
end
end PublicExtraction
