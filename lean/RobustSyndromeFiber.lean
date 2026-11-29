import RobustSyndromePairing
import PositiveSyndromeSum

/-! Exact finite raw words on the numbered source; each feasible syndrome has the clean multiplicity. -/
namespace RobustLift.Positive
open RobustLift

def width (F : Formula n) (c : Colors n) := 2*(roster F c).length
def pack (N : Nat) (w : Raw) := (List.range N).map (fun i => w (i+1))
def unpack (xs : List Bool) : Raw := fun i => xs[i-1]?.getD false
def Fits (N : Nat) (w : Raw) := w 0=w 1 ∧ ∀ i, N<i → w i=false

theorem unpack_fits (xs : List Bool) : Fits xs.length (unpack xs) := by
  refine ⟨rfl,?_⟩
  intro i hi
  simp [unpack,List.getElem?_eq_none (by omega : xs.length≤i-1)]

theorem pack_length (N : Nat) (w : Raw) : (pack N w).length=N := by simp [pack]

theorem pack_unpack (xs : List Bool) : pack xs.length (unpack xs)=xs := by
  apply List.ext_getElem (pack_length _ _)
  intro i _ hi
  simp [pack,unpack,List.getElem?_eq_getElem hi]

theorem unpack_pack (w : Raw) (fit : Fits N w) : unpack (pack N w)=w := by
  have atSucc (j : Nat) : unpack (pack N w) (j+1)=w (j+1) := by
    by_cases inrange : j<N
    · simp [unpack,pack,List.getElem?_map,List.getElem?_range inrange]
    · have outside := fit.2 (j+1) (by omega)
      simp [unpack,pack,List.getElem?_map,List.getElem?_eq_none (by simp; omega : (List.range N).length≤j),outside]
  funext i
  cases i with
  | zero => exact (atSucc 0).trans fit.1.symm
  | succ j => exact atSucc j

theorem add_fits (x y : Raw) (hx : Fits N x) (hy : Fits N y) : Fits N (addRaw x y) := by
  exact ⟨by simp [addRaw,hx.1,hy.1],fun i hi => by simp [addRaw,hx.2 i hi,hy.2 i hi]⟩

theorem section_fits (F : Formula n) (c : Colors n) (v : Wire n → Bool) (h : GateID n → Fin 6 → Bool) :
    Fits (width F c) (freeSection F c v h) := by
  refine ⟨rfl,?_⟩
  intro i hi
  have out : (roster F c).length≤(i-1)/2 := by unfold width at hi; omega
  simp [freeSection,rawWord,rawBit,List.getElem?_eq_none out,atBit]

theorem mate_fits (F : Formula n) (c : Colors n) (u x : Raw)
    (hu : Fits (width F c) u) (hx : Fits (width F c) x) : Fits (width F c) (mate F c u x) := by
  apply add_fits _ _ _ (section_fits F c _ _)
  exact add_fits _ _ hx (add_fits _ _ hu (section_fits F c _ _))

def pairedWord (F : Formula n) (c : Colors n) (u : Raw) (xs : List Bool) :=
  pack (width F c) (mate F c u (unpack xs))

theorem unpack_paired (F : Formula n) (c : Colors n) (u : Raw) (hu : Fits (width F c) u)
    (xs : List Bool) (hx : xs.length=width F c) :
    unpack (pairedWord F c u xs)=mate F c u (unpack xs) := by
  exact unpack_pack _ (mate_fits F c u _ hu (hx ▸ unpack_fits xs))

private theorem paired_twice (F : Formula n) (c : Colors n) (u : Raw) (hu : Fits (width F c) u)
    (xs : List Bool) (hx : xs.length=width F c) : pairedWord F c u (pairedWord F c u xs)=xs := by
  change pack _ (mate _ _ _ (unpack (pairedWord F c u xs)))=xs
  rw [unpack_paired F c u hu xs hx,mate_twice,←hx,pack_unpack]

theorem cube_involution (N : Nat) (P : List Bool → List Bool)
    (into : ∀ x ∈ cube N, P x ∈ cube N) (inv : ∀ x ∈ cube N, P (P x)=x) (weight : List Bool → Nat) :
    total (fun x => weight (P x)) (cube N)=total weight (cube N) := by
  have bound (f : List Bool → Nat) : total (fun x => f (P x)) (cube N)≤total f (cube N) := by
    rw [←total_map]
    apply subset_total _ _ _ (nodup_map_on _ _ (cube_unique N) (fun x hx y hy eq =>
      (inv x hx).symm.trans ((congrArg P eq).trans (inv y hy))))
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact into y hy
  apply Nat.le_antisymm (bound weight)
  calc
    _ = total (fun x => weight (P (P x))) (cube N) := total_congr _ _ _ (fun x hx => by rw [inv x hx])
    _ ≤ _ := bound (fun x => weight (P x))

theorem paired_total (F : Formula n) (c : Colors n) (u : Raw) (hu : Fits (width F c) u)
    (weight : List Bool → Nat) :
    total (fun xs => weight (pairedWord F c u xs)) (cube (width F c))=total weight (cube (width F c)) :=
  cube_involution (width F c) (pairedWord F c u) (fun _ _ => (cube_mem _ _).mpr (pack_length _ _))
    (fun x hx => paired_twice _ _ u hu x ((cube_mem _ _).mp hx)) weight

def zeroMask (F : Formula n) (c : Colors n) := (cleanRows F c).map (fun _ => false)

theorem syndrome_cost (F : Formula n) (c : Colors n) (x : Raw) : pop (syndrome F c x)=cleanLoss F c x := by
  rw [pop,syndrome,total_map,clean_rows_cost]

theorem zero_pop (F : Formula n) (c : Colors n) : pop (zeroMask F c)=0 := by
  rw [pop,zeroMask,total_map]; apply total_zero; intros; rfl

theorem mate_zero (F : Formula n) (c : Colors n) (u x : Raw) :
    syndrome F c (mate F c u x)=zeroMask F c ↔ syndrome F c x=syndrome F c u := by
  constructor
  · intro clean
    apply List.map_inj_left.mpr
    intro r hr
    have bit := List.map_inj_left.mp clean r hr
    change rowBit (mate F c u x) r=false at bit
    rw [mate_row F c u x r hr] at bit
    exact (by decide : ∀ a b : Bool, (a ^^ b)=false → a=b) _ _ bit
  · intro eq
    apply List.map_inj_left.mpr
    intro r hr
    have same := List.map_inj_left.mp eq r hr
    change rowBit x r=rowBit u r at same
    change rowBit (mate F c u x) r=false
    rw [mate_row F c u x r hr,same,Bool.xor_self]

def sliceMass (F : Formula n) (c : Colors n) (tag : List Bool) (weight : Raw → Nat) :=
  total (fun xs => if syndrome F c (unpack xs)=tag then weight (unpack xs) else 0) (cube (width F c))

/-- Every realized clean syndrome has exactly the same number of fully named raw words. -/
theorem kernel_multiplicity (F : Formula n) (c : Colors n) (u : Raw) (hu : Fits (width F c) u) :
    sliceMass F c (syndrome F c u) (fun _ => 1) = sliceMass F c (zeroMask F c) (fun _ => 1) := by
  unfold sliceMass
  rw [←paired_total F c u hu (fun xs => if syndrome F c (unpack xs)=zeroMask F c then 1 else 0)]
  apply total_congr; intro xs hx
  rw [unpack_paired F c u hu xs ((cube_mem _ _).mp hx)]
  simp only [mate_zero]

end RobustLift.Positive
