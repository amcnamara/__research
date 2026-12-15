import ExtractParameters
import ExtractClock
import Mathlib.Tactic.Tauto

/-! The public encoding supplies the ordered activation table, the two
width indices, all affine rows, the mask and polarity. The tag is used
only to state the reader hypothesis. No extraction routine evaluates it. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Source
variable {n K : ℕ}

def sorted (F : Form (Fin n)) : Form (Fin n) :=
  fun i j k a b c => i < j ∧ j < k ∧ F i j k a b c

def Ordered (F : Form (Fin n)) := ∀ i j k a b c, F i j k a b c → i < j ∧ j < k

theorem ordered_sorted (F : Form (Fin n)) : Ordered (sorted F) :=
  fun _ _ _ _ _ _ h => ⟨h.1,h.2.1⟩

theorem order_gate (g : Gate (Fin n)) (hd : Three g.x g.y g.z) :
    ∃ i j k, i < j ∧ j < k ∧ g.touch i j k := by
  unfold Three at hd
  unfold Gate.touch
  rcases lt_or_gt_of_ne hd.1 with e|e
  · rcases lt_or_gt_of_ne hd.2.2 with f|f
    · exact ⟨_,_,_,e,f,fun _ h => h⟩
    · rcases lt_or_gt_of_ne hd.2.1 with l|l
      · exact ⟨_,_,_,l,f, fun _ h => h.imp_right Or.symm⟩
      · exact ⟨_,_,_,l,e,by tauto⟩
  · rcases lt_or_gt_of_ne hd.2.1 with f|f
    · exact ⟨_,_,_,e,f,by tauto⟩
    · rcases lt_or_gt_of_ne hd.2.2 with l|l
      · exact ⟨_,_,_,l,f,by tauto⟩
      · exact ⟨_,_,_,l,e,by tauto⟩

theorem sorted_models {G : Type} (g : G → Gate (Fin n))
    (ok : ∀ e, Three (g e).x (g e).y (g e).z) (w : Bits n) :
    Models (sorted (compile g)) w ↔ Models (compile g) w := by
  constructor
  · intro hm
    apply (models_compile g ok w).mpr
    intro e
    obtain ⟨i,j,k,hij,hjk,hg⟩ := order_gate (g e) (ok e)
    have hd : Three i j k := ⟨hij.ne,(hij.trans hjk).ne,hjk.ne⟩
    by_contra h
    exact hm i j k ⟨hij,hjk,hd,e,hg,mt (same_reading _ _ hd hg).mp h⟩
  · exact fun hm x y z h => hm x y z h.2.2

def solutions (F : Form (Fin n)) : Finset (Bits n) := by
  classical exact univ.filter (Models F)

@[simp] theorem mem_solutions {F : Form (Fin n)} {w : Bits n} :
    w ∈ solutions F ↔ Models F w := by classical simp [solutions]

def active (M : CNF n) (K : ℕ) := sorted (body M K)

theorem mem_active {M : CNF n} {w : Bits (count n K)} :
    w ∈ solutions (active M K) ↔ Models (body M K) w := by
  rw [mem_solutions]
  apply sorted_models
  intro e
  simp only [Gate.map,Three,ne_eq,EmbeddingLike.apply_eq_iff_eq]
  exact distinct M e

end Source

open Source Schedule

abbrev History (N : ℕ) := Seed (Fin N) (q N)
abbrev Mask (N : ℕ) := Bits (widthTag N)

structure Query where
  N : ℕ
  formula : Form (Fin N)
  seed : History N
  mask : Mask N
  polarity : Bit

def question {N} (F : Form (Fin N)) (s : History N) (h : Mask N) (z : Bit) : Query :=
  ⟨N,F,s,h,z⟩

/-- Slot zero is the leading one. Input bit i occurs in the first power
at slot i+1. Later powers need no decoding theorem. -/
def slot {N : ℕ} (i : Fin N) : Fin (widthTag N) :=
  ⟨i.val+1, by have := widthTag_ge N; omega⟩

structure Tag where
  label : ∀ N, Bits N → Mask N
  linear : ∀ N (x : Bits N) (i : Fin N), label N x (slot i) = x i

/-- The external assumption, quantified over every sufficiently large
satisfiable formula. Each invocation includes preparation from public data. -/
def Bias (R : Reader Query) (E : Tag) (c e : ℕ) : Prop :=
  ∀ N, 3 ≤ N → c ≤ N → ∀ F : Form (Fin N), Ordered F →
    (solutions F).Nonempty →
    R.Performance (question F) (E.label N) (bucket (solutions F)) (margin e N) (price e N)

namespace Source

variable {n K : ℕ}

def location (n K : ℕ) (d : Slots K) (i : Option (Fin n)) : Fin (widthTag (count n K)) :=
  slot (number n K (tagged d i))

theorem honest (M : CNF n) (w : Bits (count n K))
    (hw : w ∈ solutions (active M K)) : verify M (extract w) = true :=
  (models_project M (mem_active.mp hw)).1

theorem yes_lift (M : CNF n) (K : ℕ) {x : Bits n} (h : verify M x = true) :
    (solutions (active M K)).Nonempty := ⟨liftWord M x,mem_active.mpr (models_lift M h)⟩

theorem exposure (M : CNF n) (E : Tag) (h : n ≤ K) :
    Exposes (E.label _) extract (location n K) (solutions (active M K)) (K+1) := by
  apply expose_by_residues _ _ _ _ (fun w => value (extract w))
  · intro w _
    exact lt_of_lt_of_le (low_lt (extract w) n) (Nat.pow_le_pow_right (by decide) h)
  · intro w hw v hv he
    have eq := value_injective he
    exact (models_project M (mem_active.mp hw)).2.trans <|
      (congrArg (liftWord M) eq).trans (models_project M (mem_active.mp hv)).2.symm
  · intro w hw d i
    rw [location,E.linear]
    have he := congrFun (models_project M (mem_active.mp hw)).2 (number n K (tagged d i))
    rw [he]
    simpa [liftWord] using extension_tag M (extract w) d i

#print axioms mem_active
#print axioms exposure
end Source
end
end PublicExtraction
