import SafeFindSizes

/-! The nine *labelled* incidences include repeated neighbours. The
inverse below is by label and uses no graph traversal. -/
namespace SafeFind.Strip

abbrev Point := ℕ × ℕ

def Inside (a : ℕ) (p : Point) := p.1 < a ∧ p.2 < a

def site (a : ℕ) (p : Point) := a * p.1 + p.2
def here (a i : ℕ) : Point := (quot i a, rem i a)
def plus (a x k : ℕ) := rem (x+k) a
def minus (a x k : ℕ) := plus a x (a - rem k a)

variable {a i x y r : ℕ} {p : Point}

theorem here_site (hp : Inside a p) : here a (site a p) = p := by
  have pos : 0<a := Nat.zero_lt_of_lt hp.2
  simp [here,site,quot,rem,Nat.mul_add_mod,Nat.mod_eq_of_lt hp.2,
    Nat.mul_add_div pos,Nat.div_eq_of_lt hp.2]

theorem site_here (a i : ℕ) : site a (here a i) = i := Nat.div_add_mod i a

theorem inside_here (pos : 0<a) (hi : i < area a) : Inside a (here a i) :=
  ⟨(Nat.div_lt_iff_lt_mul pos).mpr hi, Nat.mod_lt _ pos⟩

theorem site_lt (hp : Inside a p) : site a p < area a := by
  have h := Nat.mul_le_mul_left a hp.1
  rw [Nat.mul_succ] at h
  have := hp.2
  unfold site area
  omega

theorem plus_minus (hx : x<a) (k : ℕ) : plus a (minus a x k) k = x := by
  have le := (Nat.mod_lt k (Nat.zero_lt_of_lt hx)).le
  unfold minus plus rem
  rw [Nat.mod_add_mod,← Nat.add_mod_mod _ k a, Nat.add_assoc,
    Nat.sub_add_cancel le,Nat.add_mod_right,Nat.mod_eq_of_lt hx]

theorem minus_plus (hx : x<a) (k : ℕ) : minus a (plus a x k) k = x := by
  have le := (Nat.mod_lt k (Nat.zero_lt_of_lt hx)).le
  unfold minus plus rem
  rw [Nat.mod_add_mod,Nat.add_right_comm x k,← Nat.add_mod_mod _ k a,Nat.add_assoc,
    Nat.sub_add_cancel le,Nat.add_mod_right,Nat.mod_eq_of_lt hx]

def turn (i : ℕ) :=
  if i == 1 then 3 else if i == 2 then 4 else
  if i == 3 then 1 else if i == 4 then 2 else
  if i == 5 then 7 else if i == 6 then 8 else
  if i == 7 then 5 else if i == 8 then 6 else 0

def dest (a : ℕ) (p : Point) (i : ℕ) : Point :=
  let x := p.1
  let y := p.2
  if i == 1 then (plus a x (2*y),y) else
  if i == 2 then (plus a x (2*y+1),y) else
  if i == 3 then (minus a x (2*y),y) else
  if i == 4 then (minus a x (2*y+1),y) else
  if i == 5 then (x,plus a y (2*x)) else
  if i == 6 then (x,plus a y (2*x+1)) else
  if i == 7 then (x,minus a y (2*x)) else
  if i == 8 then (x,minus a y (2*x+1)) else p

def src (a : ℕ) (p : Point) (i : ℕ) := dest a p (turn i)

theorem in_dest (hp : Inside a p) (k : ℕ) : Inside a (dest a p k) := by
  have pos := Nat.zero_lt_of_lt hp.1
  unfold dest
  dsimp only
  split_ifs <;> first | exact hp | exact ⟨Nat.mod_lt _ pos,hp.2⟩ | exact ⟨hp.1,Nat.mod_lt _ pos⟩

theorem in_src (hp : Inside a p) (k : ℕ) : Inside a (src a p k) := in_dest hp _

private theorem labels (i : ℕ) (hi : i<9) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega

theorem dest_src (hp : Inside a p) (hi : i < 9) : dest a (src a p i) i = p := by
  rcases labels i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [src,dest,turn,plus_minus hp.1,minus_plus hp.1,plus_minus hp.2,minus_plus hp.2]

theorem src_dest (hp : Inside a p) (hi : i < 9) : src a (dest a p i) i = p := by
  rcases labels i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [src,dest,turn,plus_minus hp.1,minus_plus hp.1,plus_minus hp.2,minus_plus hp.2]

theorem site.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Point}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => site (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Point => site p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold site
  find_prog

theorem here.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => here (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => here p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold here
  find_prog

theorem plus.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => plus (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ => plus p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold plus
  find_prog

theorem minus.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => minus (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ => minus p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold minus
  find_prog

theorem turn.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => turn (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => turn p) ?_ hx1
  unfold turn
  find_prog

theorem dest.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Point} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => dest (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Point × ℕ => dest p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold dest
  find_prog

theorem src.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Point} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => src (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Point × ℕ => src p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold src
  find_prog

end SafeFind.Strip
