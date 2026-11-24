import PhysicalPnp.TourSwitchChart
import PhysicalPnp.TourSwitchPresentation
import PhysicalPnp.TourSwitchMerge

/-! Read the recovered lane matchings by updating the images of just three
lanes per layer. A positive result writes the successor for every original
vertex. Operations here count indexed local table reads, writes and tests. -/
namespace PhysicalPnp.TourSwitchChartDecision

open Equiv TourSwitchLayers TourSwitchThree
open TourSwitchChart (Chart Size Raw)
open TourSwitchMerge (Meter Table Stores)

abbrev Triple := Lane × Lane × Lane

def scan : List Local → Triple → Meter Triple
  | [], t => ⟨t,1⟩
  | g::gs, (a,b,c) =>
    let step := scan gs (g a,g b,g c)
    ⟨step.value,step.work+7⟩

theorem scan_value (gs : List Local) (a b c : Lane) :
    (scan gs (a,b,c)).value = (runList gs a,runList gs b,runList gs c) := by
  induction gs generalizing a b c with
  | nil => rfl
  | cons g gs ih => exact ih (g a) (g b) (g c)

theorem scan_work (gs : List Local) (t : Triple) : (scan gs t).work=7*gs.length+1 := by
  induction gs generalizing t with
  | nil => rfl
  | cons g gs ih => rcases t with ⟨a,b,c⟩; simp [scan,ih]; omega

def test (f : Fin (m+1) → Local) (b : Bool) : Meter Bool :=
  let list := List.ofFn (choices f b)
  let readout := scan list (0,1,2)
  let (x,y,z) := readout.value
  ⟨(x != 0) && (y != 1) && (z != 2),readout.work+5*list.length+5⟩

theorem test_value (f : Fin (m+1) → Local) (b : Bool) :
    (test f b).value = movesAll (lap (choices f b)) := by
  simp only [test,scan_value,←lap_list]
  generalize lap (choices f b) = p
  exact (by decide +kernel : ∀ p : Local,
    ((p 0 != 0) && (p 1 != 1) && (p 2 != 2)) = movesAll p) p

theorem test_work (f : Fin (m+1) → Local) (b : Bool) :
    (test f b).work = 12*(m+1)+6 := by simp [test,scan_work]; omega

def pick (f : Fin (m+1) → Local) : Meter (Option Bool) :=
  let a := test f false
  if a.value then ⟨some false,a.work+1⟩ else
    let b := test f true
    ⟨if b.value then some true else none,a.work+b.work+2⟩

theorem pick_value (f : Fin (m+1) → Local) : (pick f).value=select f := by
  unfold pick select
  simp only [test_value]
  split <;> rfl

theorem pick_work (f : Fin (m+1) → Local) : (pick f).work ≤ 24*(m+1)+14 := by
  dsimp only [pick]
  split <;> simp [test_work] <;> omega

def perm (c : Chart m) (flag : Bool) := c.labels.symm.permCongr (lift (choices c.forbidden flag))

def solve (c : Chart m) : Meter (Option (Table (Size m))) :=
  let step := pick c.forbidden
  match step.value with
  | none => ⟨none,step.work+1⟩
  | some b => ⟨some (TourSwitchMerge.initial (perm c b)),step.work+10*Size m+2⟩

def Witness (A : TourSwitchParse.Matrix n) (w : Table n) : Prop :=
  ∃ p : TourSwitchParse.Perm n, Stores w p ∧ TourSwitchParse.Cover A p ∧ p.IsCycleOn Set.univ

theorem solve_sound {A : TourSwitchParse.Matrix (Size m)} {c : Chart m} (ok : TourSwitchChart.Exact A c)
    {w} (hit : (solve c).value=some w) : Witness A w := by
  cases hs : select c.forbidden with
  | none => simp [solve,pick_value,hs] at hit
  | some b =>
    obtain rfl : TourSwitchMerge.initial (perm c b) = w := by simpa [solve,pick_value,hs] using hit
    have chosen := select_sound c.forbidden hs
    have undo : c.labels.permCongr (perm c b) = lift (choices c.forbidden b) := by
      apply Equiv.ext; intro u; simp [perm,Equiv.permCongr_apply]
    refine ⟨_,TourSwitchMerge.initial_stores _,(TourSwitchPresentation.conjugate_cover ok _).1 ?_,
      (TourSwitchPresentation.conjugate_tour c.labels _).1 ?_⟩
    · exact undo.symm ▸ chosen.1
    · exact undo.symm ▸ chosen.2

theorem solve_complete {A : TourSwitchParse.Matrix (Size m)} {c : Chart m} (ok : TourSwitchChart.Exact A c) :
    (solve c).value.isSome=true ↔ ∃ p, TourSwitchParse.Cover A p ∧ p.IsCycleOn Set.univ := by
  rw [←TourSwitchPresentation.chart_tour_iff ok,←select_iff]
  cases hs : select c.forbidden <;> simp [solve,pick_value,hs]

theorem solve_work (c : Chart m) : (solve c).work ≤ 24*(m+1)+10*Size m+16 := by
  have h := pick_work c.forbidden
  dsimp only [solve]; split <;> dsimp only <;> omega

end PhysicalPnp.TourSwitchChartDecision
