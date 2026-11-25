import PhysicalPnp.SharingCircleShape
import PhysicalPnp.SharingCircleProbe

/-! With the site assignment held fixed, each exact-one junction toggles
its own marker on failure. Fixed markers characterize SAT on the original
words. The number of three-use variables in the connected construction
is exactly its circumference. -/

namespace PhysicalPnp.SharingCircle.Section

private instance {t : Triple V} {x : V→Bool} : Decidable (t.Holds x) :=
  inferInstanceAs (Decidable ((x t.a).toNat + (x t.b).toNat + (x t.c).toNat = 1))

def lap (e σ : Order n) (x : Site n→Bool) (markers : Junction n→Bool) : Junction n→Bool :=
  fun j=>if (triple e σ j).Holds x then markers j else !(markers j)

theorem twice (e σ : Order n) (x : Site n→Bool) :
    Function.Involutive (lap e σ x) := by
  intro markers
  funext j
  by_cases good : (triple e σ j).Holds x <;> simp [lap,good]

theorem stationary (e σ : Order n) (x : Site n→Bool) (markers : Junction n→Bool) :
    lap e σ x markers=markers ↔ Checks e σ x := by
  constructor
  · intro eq j
    have h:=congrFun eq j
    by_contra bad
    cases bit : markers j <;> simp [lap,bad,bit] at h
  · intro h
    funext j
    simp [lap,h j]

theorem fixed_iff (e σ : Order n) :
    (∃x marks,lap e σ x marks=marks) ↔ HistoryCNF.BinarySAT (word e σ) := by
  rw [word_iff]
  constructor
  · rintro ⟨x,marks,h⟩
    exact ⟨_,reduced_of_checks _ ((stationary ..).mp h)⟩
  · rintro ⟨x,h⟩
    exact ⟨lift x,fun _=>false,(stationary ..).mpr (checks_lift _ h)⟩

/-- The algebraic relaxation which checks only odd parity accepts the
all-true assignment at every junction, including the unsatisfiable seam. -/
theorem odd_only (e σ : Order n) (j : Junction n) :
    let x : Site n→Bool := fun _=>true
    let t:=triple e σ j
    ((x t.a).toNat + (x t.b).toNat + (x t.c).toNat) % 2 = 1 ∧ ¬t.Holds x := by
  change (3:ℕ)%2=1 ∧ ¬(3:ℕ)=1
  decide

theorem three_count (n : ℕ) (hn : 2≤n) (σ : Order n) :
    (Finset.univ.filter (fun u : Site n=>(incident (rot n) σ u).card=3)).card=n := by
  have siteLaw (i : Fin n) (t : Fin 4) : (incident (rot n) σ (i,t)).card=3 ↔ t=0 := by
    obtain ⟨hd,hz,ha,hb⟩:=degrees (rot n) σ (rot_free n hn) i
    simp only [data,copy,left,right] at hd hz ha hb
    fin_cases t <;> simp_all
  have eq : Finset.univ.filter (fun u : Site n=>(incident (rot n) σ u).card=3) =
      (Finset.univ : Finset (Fin n)) ×ˢ ({0} : Finset (Fin 4)) := by
    ext ⟨i,t⟩
    simpa [eq_comm] using siteLaw i t
  rw [eq]
  simp

end PhysicalPnp.SharingCircle.Section
