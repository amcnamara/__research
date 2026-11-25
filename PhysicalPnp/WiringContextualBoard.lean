import PhysicalPnp.WiringSATTriples
import Mathlib.Data.Matrix.Notation

/-! The nine orthogonal bases in equations (1)–(9) of Cabello, Estebaranz
and García-Alcaine, *Bell-Kochen-Specker theorem: A proof with 18 vectors*,
Phys. Lett. A 212 (1996), 183–187, https://arxiv.org/pdf/quant-ph/9706009 .
Rays are numbered in order of first appearance. Each basis is represented
by three positive ternary exact-one rows using two complementary names.
Three further positive rows give a common zero. -/
namespace PhysicalPnp.WiringContextual

open SharingCircle (Triple)
open WiringResidue (Wiring)
open WiringSATTriples (Checks)

abbrev Ray := Fin 18
abbrev Base := Fin 9
abbrev Site := Ray ⊕ ((Base × Bool) ⊕ Fin 4)

def basis : Base → Fin 4 → Ray := ![
  ![0,1,2,3], ![0,4,5,6], ![7,8,2,9], ![7,10,6,11], ![1,4,12,13],
  ![8,10,13,14], ![15,16,3,9], ![15,17,5,11], ![16,17,12,14]]

def atom (r : Ray) : Site := .inl r
def half (c : Base) (s : Bool) : Site := .inr (.inl (c,s))
def fixed (i : Fin 4) : Site := .inr (.inr i)

def anchors : Wiring Site := [
  ⟨fixed 0,fixed 1,fixed 2⟩, ⟨fixed 0,fixed 1,fixed 3⟩, ⟨fixed 0,fixed 2,fixed 3⟩]

def rows (c : Base) : Wiring Site := [
  ⟨atom (basis c 0),atom (basis c 1),half c true⟩,
  ⟨atom (basis c 2),atom (basis c 3),half c false⟩,
  ⟨half c false,half c true,fixed 1⟩]

def board : Wiring Site := anchors ++ (List.finRange 9).flatMap rows

theorem shape : board.length=30 ∧ Fintype.card Site=40 ∧
    ∀ t∈board, t.a≠t.b ∧ t.a≠t.c ∧ t.b≠t.c := by decide +kernel

theorem twice : ∀ r : Ray, (Finset.univ.filter
    (fun t : Base × Fin 4 => basis t.1 t.2=r)).card=2 := by decide +kernel

theorem incidence_sum (f : Ray → ℕ) :
    (∑ c : Base, ∑ j : Fin 4, f (basis c j)) = 2*∑ r : Ray, f r := by
  rw [←Fintype.sum_prod_type (fun t : Base × Fin 4 => f (basis t.1 t.2))]
  calc
    _ = ∑ t : Base × Fin 4, ∑ r : Ray, if basis t.1 t.2=r then f r else 0 := by simp
    _ = ∑ r : Ray, ∑ t : Base × Fin 4, if basis t.1 t.2=r then f r else 0 := Finset.sum_comm
    _ = _ := by simp [←Finset.sum_filter,twice,Finset.mul_sum]

private theorem complete_basis (x : Site → Bool) (h : Checks board x) (c : Base) :
    (∑ j : Fin 4,(x (atom (basis c j))).toNat)=1 := by
  have anc (t) (mem : t∈anchors) := h t (List.mem_append_left _ mem)
  have a0 := anc _ (by simp [anchors] :
    (⟨fixed 0,fixed 1,fixed 2⟩ : Triple Site)∈anchors)
  have a1 := anc _ (by simp [anchors] :
    (⟨fixed 0,fixed 1,fixed 3⟩ : Triple Site)∈anchors)
  have a2 := anc _ (by simp [anchors] :
    (⟨fixed 0,fixed 2,fixed 3⟩ : Triple Site)∈anchors)
  have localRow (t) (mem : t∈rows c) := h t (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c,List.mem_finRange c,mem⟩))
  have h0 := localRow _ (by simp [rows] :
    (⟨atom (basis c 0),atom (basis c 1),half c true⟩ : Triple Site)∈rows c)
  have h1 := localRow _ (by simp [rows] :
    (⟨atom (basis c 2),atom (basis c 3),half c false⟩ : Triple Site)∈rows c)
  have h2 := localRow _ (by simp [rows] :
    (⟨half c false,half c true,fixed 1⟩ : Triple Site)∈rows c)
  simp only [Triple.Holds] at a0 a1 a2 h0 h1 h2
  rw [Fin.sum_univ_four]
  omega

/-- The nine required ones would count each selected ray twice. -/
theorem no_boolean : ¬ ∃ x : Site → Bool, Checks board x := by
  rintro ⟨x,h⟩
  have sums := incidence_sum (fun v => (x (atom v)).toNat)
  simp only [complete_basis x h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    mul_one] at sums
  change 9=2*_ at sums
  omega

end PhysicalPnp.WiringContextual
