import PhysicalPnp.AnchoredPhaseGridPins

/-! A free lower-right square inside the positive four-pin file. The two
occupied boundary sites determine a fixed background; neither is adjacent
to the embedded grid. -/
namespace PhysicalPnp.AnchoredPhaseGrid.Interior

open Std.Sat (CNF)
open GridWitnessOrder (Site Adj Independent)
open private point from PhysicalPnp.AnchoredPhaseGridPins

private def shift (j : Fin m) : Fin (m+3) := ⟨j.val+3,by omega⟩

private theorem shift_inj : Function.Injective (shift : Fin m → Fin (m+3)) := by
  intro i j eq;apply Fin.ext;have v:=congrArg Fin.val eq;change i.val+3=j.val+3 at v;omega

def embed : Site m ↪ Site (m+3) where
  toFun p := (shift p.1,shift p.2)
  inj' := by intro a b e;exact Prod.ext (shift_inj (congrArg Prod.fst e)) (shift_inj (congrArg Prod.snd e))

private theorem site_inj (k : ℕ) : Function.Injective (site : Site k → Var k) := by
  intro p q h;simpa [site] using h

def address : Site m ↪ Var (m+3) where
  toFun p := site (embed p)
  inj' := (site_inj _).comp embed.injective

/-- Free addresses in the natural ordering of the unpinned grid. -/
def position (m : ℕ) : Fin (m*m) ↪ Var (m+3) :=
  (GridWitnessOrder.number m).symm.toEmbedding.trans address

@[simp] theorem position_number (p : Site m) : position m (GridWitnessOrder.number m p)=address p := by
  simp [position]

private def Home (m : ℕ) (p : Site (m+3)) : Prop := p=point m 0 0 ∨ p=point m 0 2
private instance (m : ℕ) (p : Site (m+3)) : Decidable (Home m p) := by unfold Home;infer_instance

def background (m : ℕ) (i : Var (m+3)) : Bool :=
  decide (i=phase (m+3) ∨ i=site (point m 0 0) ∨ i=site (point m 0 2))

private theorem bg_site (m : ℕ) (p : Site (m+3)) : background m (site p)=decide (Home m p) := by
  simp [background,phase,site,Home]

private theorem outside_box (m : ℕ) (j : Site m) (r c : Fin 3) : embed j≠point m r c := by
  intro eq;have h:=congrArg (fun p : Site (m+3)=>p.1.val) eq
  change j.1.val+3=r.val at h;have bound:=r.isLt;omega

private theorem not_home (j : Site m) : ¬Home m (embed j) := by
  rintro (eq|eq) <;> exact outside_box m j _ _ eq

theorem adjacency (a b : Site m) : Adj (embed a) (embed b) ↔ Adj a b := by
  simp only [GridWitnessOrder.Adj,GridWitnessOrder.Next,embed,Function.Embedding.coeFn_mk,shift,
    Fin.mk.injEq,Fin.ext_iff]; omega

private theorem spaced (j : Site m) (c : Fin 3) : ¬Adj (point m 0 c) (embed j) := by
  rintro (⟨row,_⟩|⟨_,a|b⟩)
  · have e:=congrArg Fin.val row;change 0=j.1.val+3 at e;omega
  · change 0+1=j.1.val+3 at a;omega
  · change j.1.val+3+1=0 at b;omega

private theorem home_apart {u v : Site (m+3)} (a : Home m u) (b : Home m v) : ¬ Adj u v := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    simp [GridWitnessOrder.Adj,GridWitnessOrder.Next,point,show ((2 : Fin 3) : ℕ)=2 by rfl]

private theorem home_interior {v : Site (m+3)} (isHome : Home m v) (j : Site m) : ¬Adj v (embed j) := by
  rcases isHome with rfl|rfl <;> apply spaced

private theorem lights (a : Site m → Bool) (x : Var (m+3) → Bool)
    (inside : ∀j,x (address j)=a j) (outside : ∀v,(∀j,address j≠v)→x v=background m v) (v : Site (m+3)) :
    x (site v)=true ↔ Home m v ∨ ∃ j : Site m, embed j=v ∧ a j=true := by
  by_cases contains : ∃ j : Site m,embed j=v
  · obtain ⟨j,rfl⟩:=contains
    have local_ : x (site (embed j))=a j := inside j
    simp [local_,not_home]
  · have out : ∀ j : Site m,address j≠site v := fun j h=>contains ⟨j,site_inj _ h⟩
    have none : ¬∃j : Site m,embed j=v ∧ a j=true := fun ⟨j,eq,_⟩=>contains ⟨j,eq⟩
    simp [outside _ out,bg_site,none]

private theorem transferred (a : Site m → Bool) (x : Var (m+3) → Bool)
    (inside : ∀j,x (address j)=a j) (outside : ∀v,(∀j,address j≠v)→x v=background m v) :
    Independent (fun p : Site (m+3)=>x (site p)) ↔ Independent a := by
  constructor
  · intro h i j edge both
    exact h (embed i) (embed j) ((adjacency i j).mpr edge) ⟨(inside i).trans both.1,(inside j).trans both.2⟩
  · intro h i j edge both
    rcases (lights a x inside outside i).mp both.1 with homeI|⟨u,rfl,onU⟩ <;>
      rcases (lights a x inside outside j).mp both.2 with homeJ|⟨v,rfl,onV⟩
    · exact home_apart homeI homeJ edge
    · exact home_interior homeI v edge
    · exact home_interior homeJ u (GridWitnessOrder.adj_symm edge)
    · exact h u v ((adjacency u v).mp edge) ⟨onU,onV⟩

def goodFormula (m : ℕ) : CNF (Var (m+3)) :=
  Pins.attach (point m 1 0) (point m 1 1) (point m 0 0) (point m 0 2) (formula (m+3))

theorem good_file (m : ℕ) : Pins.matched m true=HistoryCNF.serialize (goodFormula m) := rfl

theorem section_eval (m : ℕ) (a : Site m → Bool) (x : Var (m+3) → Bool)
    (inside : ∀ j, x (address j)=a j) (outside : ∀ v,(∀ j, address j≠v)→x v=background m v) :
    (goodFormula m).eval x=true ↔ Independent a := by
  have phase_free (j : Site m) : address j≠phase (m+3) := Fin.succ_ne_zero _
  have ph : x (phase (m+3))=true := by simp [outside _ phase_free,background]
  have rim (r c : Fin 3) : x (site (point m r c))=decide (Home m (point m r c)) :=
    (outside _ (fun j h=>outside_box m j r c (site_inj _ h))).trans (bg_site ..)
  have off (c : Fin 3) : ¬Home m (point m 1 c) := by
    rintro (h|h) <;> have rows:=congrArg (fun p : Site (m+3)=>p.1.val) h <;> change 1=0 at rows <;> contradiction
  have onA : Home m (point m 0 0) := .inl rfl
  have onB : Home m (point m 0 2) := .inr rfl
  simpa [goodFormula,Pins.attach_eval,rim,off,onA,onB,eval_iff,ph] using transferred a x inside outside

/-- Free finite coordinates of the positive file carry exactly the original
grid CNF with its ordinary numbered variables. -/
theorem section_finite (m : ℕ) (a : Fin (m*m) → Bool) (x : Var (m+3) → Bool)
    (inside : ∀i,x (position m i)=a i) (outside : ∀v,(∀i,position m i≠v)→x v=background m v) :
    (goodFormula m).eval x=true ↔ (GridWitnessOrder.formula m).eval a=true := by
  rw [GridWitnessOrder.eval_iff]
  apply section_eval
  · intro p;simpa using inside (GridWitnessOrder.number m p)
  · intro v out;exact outside v (fun i=>out ((GridWitnessOrder.number m).symm i))

def numeric (x : Var k → Bool) (i : ℕ) : Bool := if hi:i<k*k+1 then x ⟨i,hi⟩ else false

theorem mask (m : ℕ) (a : Site m → Bool) (x : Var (m+3) → Bool)
    (inside : ∀j,x (address j)=a j) (outside : ∀v,(∀j,address j≠v)→x v=background m v) :
    BinarySATVerifier.accepts (Pins.matched m true) (VerifierMaskRigidity.fullMask (Pins.matched m true) (numeric x))=true ↔
      Independent a := by
  rw [good_file,GridWitnessOrder.fullMask_iff _ _ (HistoryCNF.parse_serialize _) _,CNF.eval_relabel]
  simpa [Function.comp_def,numeric] using section_eval m a x inside outside

/-- Executable extension of any interior setting; search is over m² sites. -/
def install (a : Site m → Bool) (v : Var (m+3)) :=
  if ∃j : Site m, address j=v ∧ a j=true then true else background m v

theorem install_inside (a : Site m → Bool) (j : Site m) : install a (address j)=a j := by
  change (if ∃k : Site m,address k=address j ∧ a k=true then true else background m (site (embed j)))=_
  simp [bg_site,not_home]

theorem install_outside (a : Site m → Bool) (v : Var (m+3)) (out : ∀j : Site m,address j≠v) :
    install a v=background m v := if_neg (fun ⟨j,eq,_⟩=>out j eq)

theorem installed_mask (m : ℕ) (a : Site m → Bool) : BinarySATVerifier.accepts (Pins.matched m true)
    (VerifierMaskRigidity.fullMask (Pins.matched m true) (numeric (install a)))=true ↔ Independent a :=
  mask m a (install a) (install_inside a) (install_outside a)

end PhysicalPnp.AnchoredPhaseGrid.Interior
