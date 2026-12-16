import SafeFindTriples

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def rot (e : Strands) : Strands := (e.2.2,e.1,e.2.1)
def panel (o : ℕ) (a b : Strands) :=
  bundle o ++ bundle (o+9) ++ bundle (o+18) ++ bundle (o+27) ++
  bundle (o+36) ++ bundle (o+45) ++
  cap (triple o) (triple (o+18)) (triple (o+27)) ++
  cap (triple (o+9)) (triple (o+36)) (triple (o+45)) ++
  cap a (rot (triple (o+18))) (triple (o+36)) ++ cap b (triple (o+27)) (triple (o+45))

def select (c : Code) : F := if c.1 then 0 else if c.2.1 then 1 else 2
def long (w : Word) (o : ℕ) : F := select (fan w o)
def short (w : Word) (o : ℕ) : F := select (fan w (o+9)) - 2
def Outputs (w : Word) (o : ℕ) :=
  fan w o=unit (long w o) ∧ fan w (o+9)=unit (short w o+2)

theorem select_ok : ∀ t : F, select (unit t)=t := by decide
theorem remove2 : ∀ t : F, t+2-2=t := by decide
theorem add2 : ∀ t : F, t-2+2=t := by decide

variable {w : Word} {o : ℕ} {a b : Strands} {x y z t : F}

theorem panel_check (w : Word) (o : ℕ) (a b : Strands) :
    Holds w (panel o a b) ↔
    passes (window w o 9) = true ∧ passes (window w (o+9) 9) = true ∧
    passes (window w (o+18) 9) = true ∧ passes (window w (o+27) 9) = true ∧
    passes (window w (o+36) 9) = true ∧ passes (window w (o+45) 9) = true ∧
    atLeast (fan w o) (fan w (o+18)) (fan w (o+27)) = true ∧
    atLeast (fan w (o+9)) (fan w (o+36)) (fan w (o+45)) = true ∧
    atLeast (codes w a) (rotate (fan w (o+18))) (fan w (o+36)) = true ∧
    atLeast (codes w b) (fan w (o+27)) (fan w (o+45)) = true := by
  simp only [panel,holds_append,bundle_iff,cap_iff,and_assoc]
  rfl

theorem panel_out (ok : Holds w (panel o a b)) : Outputs w o := by
  obtain ⟨i,j,p,q,r,s,h,k,_⟩ := (panel_check ..).mp ok
  have once (u) (v : ℕ) (l : ℕ) (hu : passes (window w u 9)=true)
      (hv : passes (window w v 9)=true) (hl : passes (window w l 9)=true)
      (hc : atLeast (fan w u) (fan w v) (fan w l)=true) :
      fan w u=unit (select (fan w u)) := by
    rw [←window_fan,←window_fan,←window_fan] at hc
    obtain ⟨m,_,_,e,_⟩ := exact_one _ _ _ (owner _ hu) (owner _ hv) (owner _ hl) hc
    rw [window_fan] at e
    rw [e,select_ok]
  exact ⟨once _ _ _ i p q h,by rw [short,add2]; exact once _ _ _ j r s k⟩

theorem to_site (ok : Holds w (panel o a b)) (fit : o+54≤w.length)
    (ia : codes w a=unit x) (ib : codes w b=unit (y+1)) :
    Site x y (long w o) (short w o) (window w o 54) := by
  obtain ⟨i,j,p,q,r,s,h,k,d,e⟩ := (panel_check ..).mp ok
  have out := panel_out ok
  refine ⟨window w o 9,window w (o+9) 9,window w (o+18) 9,window w (o+27) 9,
    window w (o+36) 9,window w (o+45) 9,?_,⟨size_window (by omega),i⟩,⟨size_window (by omega),j⟩,
    ⟨size_window (by omega),p⟩,⟨size_window (by omega),q⟩,⟨size_window (by omega),r⟩,
    ⟨size_window (by omega),s⟩,?_⟩
  · rw [← divide w o 9 9,← divide w o 18 9,← divide w o 27 9,← divide w o 36 9,
      ← divide w o 45 9]
  · rw [ia] at d
    rw [ib] at e
    simp only [window_fan]
    exact ⟨out.1,out.2,h,k,d,e⟩

#print axioms to_site
end SafeFind.Raw
