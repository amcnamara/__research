import SafeFindPlug

/- The head of edge zero is exchanged with that of edge two in
upper-short numbering. Both are negative. All other edges are positive. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def swap (j : ℕ) := if j==0 then 2 else if j==2 then 0 else j
def flip (j : ℕ) := j==0 || j==2

def stem (a i : ℕ) (v : F) := spin v (triple (108*i+a))
def twig (a i : ℕ) (f : Bool) (v : F) := spin (v+2) (odd f (triple (108*i+a+9)))

def couple (n k i : ℕ) (s : Spec) :=
  let a := back n 1 i
  let j := back n k i
  panel (108*i) (stem 0 a s.1) (twig 54 (swap j) (flip j) s.2.2.2.1) ++
  panel (108*i+54) (stem 54 a s.2.1) (twig 0 i false s.2.2.1)

def Corrected (w : Word) (i : ℕ) :=
  Outputs w (108*i) ∧ Outputs w (108*i+54)

variable {i o n k : ℕ} {w : Word} {x y z t : F} {u : Hop} {s : Spec}

theorem site_outputs (h : Site x y z t (window w o 54)) :
    Outputs w o := by
  have fit : o+54≤w.length := by
    have := site_size h
    rw [window,List.length_take,List.length_drop] at this
    omega
  obtain ⟨a,b,c,d,e,f,eq,ha,hb,_,_,_,_,like,pulse,_⟩ := h
  rw [show 54=9+45 by decide,divide] at eq
  simp only [List.append_assoc] at eq
  obtain ⟨aa,tail⟩ := List.append_inj eq ((size_window (show o+9≤w.length by omega)).trans ha.1.symm)
  rw [show 45=9+36 by decide,divide] at tail
  have bb := List.append_inj_left tail ((size_window
    (show o+9+9≤w.length by omega)).trans hb.1.symm)
  rw [←aa,window_fan] at like
  rw [←bb,window_fan] at pulse
  rw [Outputs,long,short,like,pulse,select_ok,select_ok,remove2]
  exact ⟨rfl,rfl⟩

theorem column_outputs (h : ColumnWord u (block w i)) : Corrected w i := by
  have fit := (valid_column h).2.1
  rw [block,window,List.length_take,List.length_drop] at fit
  obtain ⟨⟨a,b⟩,⟨e,f,d,p,q⟩,X,Y⟩ := u
  obtain ⟨m,x,y,g,lo,hi⟩ := h
  rw [block,show 108=54+54 by decide,divide] at g
  obtain ⟨rfl,rfl⟩ := List.append_inj g
    ((size_window (show (54+54)*i+54≤w.length by omega)).trans (site_size lo).symm)
  exact ⟨site_outputs lo,site_outputs hi⟩

theorem direct_outputs (h : Holds w (couple n k i s)) : Corrected w i :=
  ⟨panel_out (holds_append.mp h).1,panel_out (holds_append.mp h).2⟩

theorem from_stem (d : F) (h : Outputs w (108*i+o)) :
    codes w (stem o i d)=unit (long w (108*i+o)+d) :=
  spin_rule w (a:=triple (108*i+o)) h.1 d

theorem from_twig (f : Bool) (d : F) (h : Outputs w (108*i+o)) :
    codes w (twig o i f d)=unit ((if f then -short w (108*i+o) else short w (108*i+o))+d+1) :=
  twist_rule w (a:=triple (108*i+o+9)) h.2 f d

theorem crossed (j : ℕ) (h : Corrected w (swap j)) (left : out w 0=0) (right : out w 2=0)
    (d : F) : codes w (twig 54 (swap j) (flip j) d)=unit (out w j+d+1) := by
  rw [from_twig (flip j) d h.2]
  by_cases a : j=0
  · subst j
    change unit ((-out w 2)+d+1) = _
    rw [left,right]; rfl
  by_cases b : j=2
  · subst j
    change unit ((-out w 0)+d+1) = _
    rw [left,right]; rfl
  simp [flip,swap,a,b,out]

theorem connectors (lt : i<n) (le : k≤n) (three : 3≤n) (len : w.length=108*n)
    (all : ∀ j<n, Corrected w j) (left : out w 0=0) (right : out w 2=0) :
    Holds w (couple n k i s) ↔ ColumnWord (arrow k n w i s) (block w i) := by
  let a := back n 1 i
  let j := back n k i
  have h := all a (back_lt (by omega) lt)
  have o := all i lt
  have lt' : j<n := back_lt le lt
  have perm : swap j<n := by unfold swap; split; omega; split <;> omega
  have a₀ := from_stem (o:=0) s.1 h.1
  have a₁ := from_stem (o:=54) s.2.1 h.2
  have j₀ := crossed j (all _ perm) left right s.2.2.2.1
  have j₁ := from_twig (o:=0) false s.2.2.1 o.1
  have eq : block w i = window w (108*i) 54 ++ window w (108*i+54) 54 :=
    divide w (108*i) 54 54
  constructor
  · intro hit
    obtain ⟨lo,hi⟩ := holds_append.mp hit
    exact ⟨short w (108*i),_,_,eq,to_site lo (by omega) a₀ j₀,
      to_site hi (by omega) a₁ j₁⟩
  · intro hit
    obtain ⟨b,x,y,e,lo,hi⟩ := hit
    rw [eq] at e
    obtain ⟨rfl,rfl⟩ := List.append_inj e
      ((size_window (show 108*i+54≤w.length by omega)).trans (site_size lo).symm)
    have low := take_site lo a₀ j₀
    rw [←low.2.2] at hi
    exact holds_append.mpr ⟨low.1,(take_site hi a₁ j₁).1⟩

#print axioms connectors
end SafeFind.Raw
