import PhysicalPnp.IncidenceBagFormulaRaw
import PhysicalPnp.IncidenceBagWorkRows

/-! A charged syntax comparison. Both levels use two-way membership, so no
sorting or canonical allocation of sets is needed in the executable test. -/
namespace PhysicalPnp.IncidenceBag.Formula.Setup

open Std.Sat
open Work (Job)

def scan (stop : Bool) (f : A→Job Bool) : List A → Job Bool
  | []=>⟨!stop,1⟩
  | a::as=>let head:=f a
            if head.value=stop then ⟨stop,head.work+2⟩ else
              let rest:=scan stop f as
              ⟨rest.value,head.work+rest.work+2⟩

@[simp] theorem scan_any (f : A→Job Bool) (xs : List A) :
    (scan true f xs).value=xs.any (fun x=>(f x).value) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases v:(f x).value <;> simp [scan,v,ih]

@[simp] theorem scan_all (f : A→Job Bool) (xs : List A) :
    (scan false f xs).value=xs.all (fun x=>(f x).value) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases v:(f x).value <;> simp [scan,v,ih]

theorem scan_work (s : Bool) (f : A→Job Bool) (xs : List A) (H : ∀x∈xs,(f x).work ≤ p) :
    (scan s f xs).work ≤ 1+xs.length*(p+2) := by
  induction xs with
  | nil=>simp [scan]
  | cons x xs ih=>
    have head:=H x (by simp)
    have tail:=ih (fun y hy=>H y (by simp [hy]))
    simp only [scan,List.length_cons,Nat.succ_mul]
    split <;> dsimp <;> omega

def contained (f : A→A→Job Bool) (xs ys : List A) :=
  scan false (fun x=>scan true (f x) ys) xs

def sameLists (f : A→A→Job Bool) (xs ys : List A) : Job Bool :=
  let a:=contained f xs ys
  if a.value then
    let b:=contained f ys xs
    ⟨b.value,a.work+b.work+1⟩
  else ⟨false,a.work+1⟩

private theorem subset {K : Type*} [DecidableEq K] (key : A→K) (f : A→A→Job Bool)
    (good : ∀a b,(f a b).value=true ↔ key a=key b) (xs ys : List A) :
    (contained f xs ys).value=true ↔ (xs.map key).toFinset ⊆ (ys.map key).toFinset := by
  simp only [contained,scan_all,List.all_eq_true,scan_any,List.any_eq_true]
  constructor
  · intro h a mem
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp mem)
    obtain ⟨y,hy,e⟩:=h x hx
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,((good x y).mp e).symm⟩)
  · intro h x hx
    obtain ⟨y,hy,e⟩:=List.mem_map.mp (List.mem_toFinset.mp (h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩))))
    exact ⟨y,hy,(good x y).mpr e.symm⟩

theorem same_iff [DecidableEq K] (key : A→K) (f : A→A→Job Bool)
    (good : ∀a b,(f a b).value=true ↔ key a=key b) (xs ys : List A) :
    (sameLists f xs ys).value=true ↔ (xs.map key).toFinset=(ys.map key).toFinset := by
  have h : (sameLists f xs ys).value=true ↔ (contained f xs ys).value=true ∧ (contained f ys xs).value=true := by
    cases v:(contained f xs ys).value <;> simp [sameLists,v]
  rw [h,subset key f good xs ys,subset key f good ys xs]
  exact ⟨fun ⟨a,b⟩=>Finset.Subset.antisymm a b,fun e=>⟨e.le,e.ge⟩⟩

def compareCost (S p : ℕ) := 2*(1+S*((1+S*(p+2))+2))+1

theorem same_work (f : A→A→Job Bool) (xs ys : List A) (bound : xs.length ≤ S) (other : ys.length ≤ S)
    (pair : ∀x∈xs,∀y∈ys,(f x y).work ≤ p ∧ (f y x).work ≤ p) :
    (sameLists f xs ys).work ≤ compareCost S p := by
  have layer (a b : List A) (ha:a.length ≤ S) (hb:b.length ≤ S)
      (small:∀i∈a,∀j∈b,(f i j).work ≤ p) :
      (contained f a b).work ≤ 1+S*((1+S*(p+2))+2) := by
    apply (scan_work _ _ _ (p:=1+S*(p+2)) ?_).trans (by gcongr)
    intro i hi
    exact (scan_work _ _ _ (small i hi)).trans (by gcongr)
  have left:=layer xs ys bound other (fun x hx y hy=>(pair x hx y hy).1)
  have right:=layer ys xs other bound (fun y hy x hx=>(pair x hx y hy).2)
  cases eq:(contained f xs ys).value <;> simp only [sameLists,eq,Bool.false_eq_true,if_false,if_true,compareCost] <;> omega

def equality [BEq A] (price : ℕ) (x y : A) : Job Bool := ⟨x==y,price+1⟩

def uniqueNames (price : ℕ) : List ℕ → Job Bool
  | []=>⟨true,1⟩
  | i::is=>let found:=scan true (equality price i) is
           if found.value then ⟨false,found.work+2⟩
           else let after:=uniqueNames price is; ⟨after.value,found.work+after.work+2⟩

@[simp] theorem unique_iff (p : ℕ) (names : List ℕ) : (uniqueNames p names).value=true ↔ names.Nodup := by
  induction names with
  | nil=>simp [uniqueNames]
  | cons i is ih=>
    have hit : (scan true (equality p i) is).value=true ↔ i∈is := by simp [equality,List.any_eq_true]
    rw [List.nodup_cons]
    by_cases h:i∈is
    · have v:=hit.mpr h
      simp only [uniqueNames,v,if_true,Bool.false_eq_true,h,not_true_eq_false,false_and]
    · have v: ¬(scan true (equality p i) is).value=true := fun e=>h (hit.mp e)
      simp only [uniqueNames,v,Bool.false_eq_true,if_false,ih,h,not_false_eq_true,true_and]

def uniqueCost (n p : ℕ) := 1+n*(1+n*(p+3)+2)

theorem unique_work (p : ℕ) (xs : List ℕ) (n : ℕ) (h : xs.length ≤ n) :
    (uniqueNames p xs).work ≤ uniqueCost n p := by
  have bound (l : List ℕ) (sz : l.length ≤ n) :
      (uniqueNames p l).work ≤ 1+l.length*(1+n*(p+3)+2) := by
    induction l with
    | nil=>simp [uniqueNames]
    | cons i is ih=>
      have small : is.length ≤ n := by simp at sz; omega
      have head:=scan_work true (equality p i) is (p:=p+1) (fun _ _=>le_refl _)
      have cap : (scan true (equality p i) is).work ≤ 1+n*(p+3) := head.trans (by gcongr)
      have tail:=ih small
      simp only [uniqueNames,List.length_cons,Nat.succ_mul]
      split <;> dsimp <;> omega
  exact (bound xs h).trans (by unfold uniqueCost; gcongr)

def compareFormula (price : ℕ) (f g : CNF ℕ) :=
  sameLists (sameLists (equality price)) f g

theorem compare_iff (price : ℕ) (f g : CNF ℕ) :
    (compareFormula price f g).value=true ↔ normal f=normal g := by
  apply same_iff List.toFinset
  intro c d
  simpa [equality] using same_iff id (equality price) (fun (i j : ℕ×Bool)=>by simp [equality]) c d

def Fits (S : ℕ) (f : CNF ℕ) := f.length ≤ S ∧ ∀ c∈f,c.length ≤ S

theorem compare_work (price S : ℕ) (f g : CNF ℕ) (a : Fits S f) (b : Fits S g) :
    (compareFormula price f g).work ≤ compareCost S (compareCost S (price+1)) := by
  apply same_work _ _ _ a.1 b.1
  intro x hx y hy
  exact ⟨same_work _ _ _ (a.2 x hx) (b.2 y hy) (fun _ _ _ _=>⟨le_refl _,le_refl _⟩),
    same_work _ _ _ (b.2 y hy) (a.2 x hx) (fun _ _ _ _=>⟨le_refl _,le_refl _⟩)⟩

end PhysicalPnp.IncidenceBag.Formula.Setup
