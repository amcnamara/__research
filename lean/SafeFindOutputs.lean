import SafeFindPanel

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

variable {w : Word} {o : ℕ} {a b : Strands} {x y z t : F}

theorem six (w : Word) (o : ℕ) :
    window w o 54 = window w o 9 ++
      window w (o+9) 9 ++
      window w (o+18) 9 ++
      window w (o+27) 9 ++
      window w (o+36) 9 ++
      window w (o+45) 9 := by
  rw [← divide w o 9 9,← divide w o 18 9,← divide w o 27 9,← divide w o 36 9,
    ← divide w o 45 9]

theorem take_site (ok : Site x y z t (window w o 54))
    (ia : codes w a=unit x) (ib : codes w b=unit (y+1)) :
    Holds w (panel o a b) ∧ long w o=z ∧ short w o=t := by
  have fit : o+54≤w.length := by
    have := site_size ok
    rw [window,List.length_take,List.length_drop] at this
    omega
  obtain ⟨p0,p1,p2,p3,p4,p5,parts,h0,h1,h2,h3,h4,h5,rest⟩ := ok
  rw [six] at parts
  simp only [List.append_assoc] at parts
  obtain ⟨rfl,e1⟩ := List.append_inj parts ((size_window
    (show o+9≤w.length by omega)).trans h0.1.symm)
  obtain ⟨rfl,e2⟩ := List.append_inj e1 ((size_window
    (show o+9+9≤w.length by omega)).trans h1.1.symm)
  obtain ⟨rfl,e3⟩ := List.append_inj e2 ((size_window
    (show o+18+9≤w.length by omega)).trans h2.1.symm)
  obtain ⟨rfl,e4⟩ := List.append_inj e3 ((size_window
    (show o+27+9≤w.length by omega)).trans h3.1.symm)
  obtain ⟨rfl,e5⟩ := List.append_inj e4 ((size_window
    (show o+36+9≤w.length by omega)).trans h4.1.symm)
  rw [←e5] at h5 rest
  simp only [window_fan] at rest
  rw [panel_check,ia,ib]
  exact ⟨⟨h0.2,h1.2,h2.2,h3.2,h4.2,h5.2,rest.2.2⟩,by rw [long,rest.1,select_ok],
    by rw [short,rest.2.1,select_ok,remove2]⟩

def spin (t : F) (e : Strands) :=
  if t==0 then e else if t==1 then rot e else rot (rot e)
def odd (flip : Bool) (e : Strands) :=
  if flip then (e.2.1,e.1,e.2.2) else e

theorem spin_rule (w : Word) {a : Strands} {x : F} (e : codes w a=unit x)
    (t : F) : codes w (spin t a)=unit (x+t) := by
  have r (b : Strands) : codes w (rot b) = rotate (codes w b) := rfl
  have h : t=0 ∨ t=1 ∨ t=2 := (show ∀ u : F, u=0 ∨ u=1 ∨ u=2 by decide) _
  rcases h with rfl|rfl|rfl
  · change codes w a=_
    rw [e,(show ∀ r:F, r+0=r by decide) x]
  · change codes w (rot a)=_
    rw [r,e,rotate_unit]
  · change codes w (rot (rot a))=_
    rw [r,r,e,rotate_unit,rotate_unit]
    exact congrArg unit ((show ∀ x : F, x+1+1=x+2 by decide) x)

theorem twist_rule (w : Word) {a : Strands} {x : F} (e : codes w a=unit (x+2))
    (flip : Bool) (t : F) :
    codes w (spin (t+2) (odd flip a))=unit ((if flip then -x else x)+t+1) := by
  have e' : codes w (odd flip a) = unit ((if flip then -x else x)+2) := by
    cases flip
    · exact e
    · have r : codes w (odd true a) = ((codes w a).2.1,(codes w a).1,(codes w a).2.2) := rfl
      rw [r,e]
      exact (show ∀ i : F, ((unit (i+2)).2.1,(unit (i+2)).1,(unit (i+2)).2.2)=
        unit ((0-i)+2) by decide) x
  rw [spin_rule w e']
  exact congrArg unit ((show ∀ i t : F, i+2+(t+2)=i+t+1 by decide) _ _)

#print axioms twist_rule
#print axioms take_site
end SafeFind.Raw
