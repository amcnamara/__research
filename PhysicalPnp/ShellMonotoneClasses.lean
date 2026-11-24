import PhysicalPnp.ShellMonotoneLift
import PhysicalPnp.ShellFullCompiler

/-! Distinguishing false and true by two incomparable local input codes
restores all polynomial-time finite-shell decisions and verifications.
The geometry, the original single public/private frame, the polynomial clock
and every logical computation tick are preserved. -/

namespace PhysicalPnp.ShellMonotone

open ShellSerial
open HistoryBoundaryCodeCapacity (Cells)

def RailP (d : ℕ) (L : Language) : Prop :=
  ∃ (b : ℕ) (D : Device (d+2) (Cells b)), Ordered D ∧ TwoRail D ∧
    ∃ size ticks : Polynomial ℕ, ∀x,answer D (size.eval x.length) (ticks.eval x.length) x []=L x

def RailNP (d : ℕ) (L : Language) : Prop :=
  ∃ (b : ℕ) (D : Device (d+2) (Cells b)), Ordered D ∧ TwoRail D ∧
    ∃ bound size ticks : Polynomial ℕ, ∀x,L x=true ↔ ∃w : Word,w.length≤bound.eval x.length ∧
      answer D (size.eval x.length) (ticks.eval x.length) x w=true

theorem railP_iff_shell (d : ℕ) (L : Language) : RailP d L ↔ ShellP d L := by
  classical
  constructor
  · rintro ⟨b,D,_,_,size,ticks,h⟩
    let e:=Fintype.equivFin (Cells b)
    exact ⟨_,changeAlphabet e D,size,ticks,fun x=>(change_answer e D _ _ _ _).trans (h x)⟩
  · rintro ⟨q,D,size,ticks,h⟩
    exact ⟨q,lift oneHot D,ordered_lift _ _,two_rail _ _,size,ticks,
      fun x=>(answer_exact oneHot (oneHot_separated q) D _ _ _ _).trans (h x)⟩

theorem railNP_iff_shell (d : ℕ) (L : Language) : RailNP d L ↔ ShellNP d L := by
  classical
  constructor
  · rintro ⟨b,D,_,_,bound,size,ticks,h⟩
    let e:=Fintype.equivFin (Cells b)
    exact ⟨_,changeAlphabet e D,bound,size,ticks,by simpa only [change_answer] using h⟩
  · rintro ⟨q,D,bound,size,ticks,h⟩
    exact ⟨q,lift oneHot D,ordered_lift _ _,two_rail _ _,bound,size,ticks,
      by simpa only [answer_exact oneHot (oneHot_separated q)] using h⟩

theorem railP_iff (d : ℕ) (L : Language) : RailP d L ↔ InP L :=
  (railP_iff_shell d L).trans (shellP_iff d L)

theorem railNP_iff (d : ℕ) (L : Language) : RailNP d L ↔ InNP L :=
  (railNP_iff_shell d L).trans (shellNP_iff d L)

theorem sat_iff (d : ℕ) : RailP d HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (railP_iff_shell d _).trans (ShellSerial.sat_iff d)

theorem sat_verified (d : ℕ) : RailNP d HistoryCNF.binarySATLanguage :=
  (railNP_iff d _).mpr BinarySATMembership.inNP

end PhysicalPnp.ShellMonotone
