import PhysicalPnp.TourSwitchAffinePrimeField

/-! A positive number of layers with a prime number of lanes. The two
offered matchings at each layer share a nonzero slope. Compute the
affine return of the base cover. Its slope decides existence and its
offset tells whether to exchange the first-layer matching. -/
namespace PhysicalPnp.TourSwitchAffinePrime
open Equiv Equiv.Perm TourSwitchLayers

structure Chart (m p : ℕ) where
  a : Fin (m+1)→ZMod p
  b : Fin (m+1)→ZMod p
  c : Fin (m+1)→ZMod p
  nonzero : ∀i,a i≠0
  different : ∀i,b i≠c i

abbrev Vertex (m p : ℕ) := Fin (m+1) × ZMod p
abbrev Flags (m : ℕ) := Fin (m+1)→Bool
variable {m p : ℕ} [Fact p.Prime]

def edge (H : Chart m p) (u v : Vertex m p) : Bool :=
  decide (v.1=finRotate (m+1) u.1 ∧
    (v.2=H.a u.1*u.2+H.b u.1 ∨ v.2=H.a u.1*u.2+H.c u.1))

def Cover (H : Chart m p) (q : Perm (Vertex m p)) : Prop := ∀u,edge H u (q u)=true
def Tour (H : Chart m p) : Prop := ∃q,Cover H q ∧ q.IsCycleOn Set.univ

def offset (H : Chart m p) (use : Flags m) (i : Fin (m+1)) :=
  if use i then H.c i else H.b i

def matching (H : Chart m p) (use : Flags m) (i : Fin (m+1)) :=
  affine (H.a i) (offset H use i) (H.nonzero i)

theorem lift_cover (H : Chart m p) (use : Flags m) : Cover H (lift (matching H use)) := by
  rintro ⟨i,x⟩
  cases flag : use i <;> simp [edge,lift,matching,offset,flag]

theorem extract (H : Chart m p) (q : Perm (Vertex m p)) (allowed : Cover H q) :
    ∃use : Flags m,q=lift (matching H use) := by
  have h (i) (x : ZMod p) := of_decide_eq_true (allowed (i,x))
  let g (i : Fin (m+1)) : Perm (ZMod p) :=
    let injects : Function.Injective (fun x : ZMod p=>(q (i,x)).2) := fun x y eq=>
      congrArg Prod.snd (q.injective (Prod.ext ((h i x).1.trans (h i y).1.symm) eq))
    Equiv.ofBijective _ ⟨injects,Finite.surjective_of_injective injects⟩
  let use (i) := decide (g i 0=H.c i)
  have eq (i) : g i=matching H use i := by
    rcases (alternatives _ _ _ (H.nonzero i) (H.different i) (g i)).1 (fun x=>(h i x).2) with left|right
    · have flag : use i=false := decide_eq_false (by simpa [left] using H.different i)
      simp only [matching,offset,flag,Bool.false_eq_true,if_false,left]
    · have flag : use i=true := decide_eq_true (by simp [right])
      simp only [matching,offset,flag,if_true,right]
  exact ⟨use,Equiv.ext (fun ⟨i,x⟩=>Prod.ext (h i x).1 (Equiv.congr_fun (eq i) x))⟩

/-- Compose affine coefficients in traveler order, with three field
operations (two multiplications and one addition) per visited layer. -/
def scan (H : Chart m p) (use : Flags m) : List (Fin (m+1))→ZMod p × ZMod p
  | []=>(1,0)
  | i::is=>
    let tail:=scan H use is
    (tail.1*H.a i,tail.1*offset H use i+tail.2)

theorem scan_spec (H : Chart m p) (use : Flags m) (layers : List (Fin (m+1))) (x : ZMod p) :
    runList (layers.map (matching H use)) x=(scan H use layers).1*x+(scan H use layers).2 := by
  induction layers generalizing x with
  | nil=>simp [scan,runList]
  | cons i is ih=>
    simp only [List.map_cons,runList,mul_apply,ih,scan,matching,affine_apply]
    ring

theorem scan_slope (H : Chart m p) (use : Flags m) (layers : List (Fin (m+1))) :
    (scan H use layers).1=(layers.map H.a).prod := by
  induction layers with
  | nil=>rfl
  | cons i is ih=>simp [scan,ih,mul_comm]

def coefficients (H : Chart m p) (use : Flags m) := scan H use (List.finRange (m+1))
def slope (H : Chart m p) := (List.ofFn H.a).prod

theorem coefficients_slope (H : Chart m p) (use : Flags m) : (coefficients H use).1=slope H := by
  simp only [coefficients,slope,List.ofFn_eq_map,scan_slope]

theorem lap_rule (H : Chart m p) (use : Flags m) (x : ZMod p) :
    lap (matching H use) x=slope H*x+(coefficients H use).2 := by
  have stats:=scan_spec H use (List.finRange (m+1)) x
  rw [scan_slope] at stats
  simpa only [lap_list,List.ofFn_eq_map,coefficients,slope] using stats

def firstOnly (change : Bool) : Flags m := fun i=> change && decide (i=0)
def selected (H : Chart m p) (change : Bool) := lift (matching H (firstOnly change))

theorem different_offsets (H : Chart m p) :
    (coefficients H (firstOnly false)).2≠(coefficients H (firstOnly true)).2 := by
  have read (b : Bool) : (coefficients H (firstOnly b)).2=lap (matching H (firstOnly b)) 0 :=
    by simpa using (lap_rule H (firstOnly b) 0).symm
  rw [read,read,lap_list,lap_list,List.ofFn_succ,List.ofFn_succ]
  have tail : (fun i : Fin m=>matching H (firstOnly true) i.succ)=
      fun i=>matching H (firstOnly false) i.succ := by
    funext i
    simp [matching,offset,firstOnly,Fin.succ_ne_zero]
  rw [tail]
  simp [runList,mul_apply,matching,offset,firstOnly,H.different]

/-- One coefficient scan chooses between the base cover and the cover
that changes only the zero layer. -/
def select (H : Chart m p) : Option Bool :=
  let v:=coefficients H (firstOnly false)
  if v.1=1 then some (decide (v.2=0)) else none

theorem select_slope (H : Chart m p) : (select H).isSome=true ↔ slope H=1 := by
  by_cases h : slope H=1 <;> simp [select,coefficients_slope,h]

theorem select_sound (H : Chart m p) {b : Bool} (found : select H=some b) :
    Cover H (selected H b) ∧ (selected H b).IsCycleOn Set.univ := by
  have hs:=(select_slope H).1 (Option.isSome_iff_exists.mpr ⟨b,found⟩)
  have flag : decide ((coefficients H (firstOnly false)).2=0)=b := by
    simpa [select,coefficients_slope,hs] using found
  refine ⟨lift_cover H _,(tour_iff _).2 ((affine_cycle_iff _ _ _ (lap_rule H (firstOnly b))).2 ⟨hs,?_⟩)⟩
  rw [←flag]
  by_cases base_zero : (coefficients H (firstOnly false)).2=0
  · simpa only [base_zero,decide_true] using
      (fun ht=>(different_offsets H) (base_zero.trans ht.symm) :
        (coefficients H (firstOnly true)).2≠0)
  · simpa only [decide_eq_false base_zero] using base_zero

theorem tour_iff_slope (H : Chart m p) : Tour H ↔ slope H=1 := by
  constructor
  · rintro ⟨q,allowed,tour⟩
    obtain ⟨use,rfl⟩:=extract H q allowed
    exact ((affine_cycle_iff _ _ _ (lap_rule H use)).1 ((tour_iff _).1 tour)).1
  · intro hs
    obtain ⟨b,hit⟩:=Option.isSome_iff_exists.mp ((select_slope H).2 hs)
    exact ⟨_,select_sound H hit⟩

theorem select_iff (H : Chart m p) : (select H).isSome=true ↔ Tour H :=
  (select_slope H).trans (tour_iff_slope H).symm

end PhysicalPnp.TourSwitchAffinePrime
