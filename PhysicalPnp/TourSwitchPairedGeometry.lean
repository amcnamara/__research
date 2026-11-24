import PhysicalPnp.TourSwitchWeightPairedRoots
import PhysicalPnp.TourSwitchFrontierWindow

/-! In block-major order a switch touches six geometric vertices. Except
at the wrap from the last block to the first, a vertex can occur only at
two consecutive switch positions. -/
namespace PhysicalPnp.TourSwitchPaired.Geometry

open TourSwitchLaneIndex (Block around route orient)
open TourSwitchWeights.Paired (Key)

abbrev Event (m : ℕ) := Fin ((m+1)*2)

def eventKey (m : ℕ) : Event m ≃ Key m :=
  finProdFinEquiv.symm.trans (Equiv.prodComm _ _)

def time (k : Key m) : ℤ := k.1.val+2*(k.2.val:ℤ)

theorem event_time (j : Event m) : time (eventKey m j)=j.val := by
  obtain ⟨⟨i,l⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp [time,eventKey,finProdFinEquiv_apply_val]

def sources (k : Key m) : Finset (Vertex m) :=
  Finset.univ.image (fun a : Fin 3 => (k.1,a,k.2))

def touched (k : Key m) : Finset (Vertex m) := sources k ∪ (sources k).image (straight m)

theorem source_mem (l : Fin 2) (a : Fin 3) (i : Block m) : (l,a,i)∈sources (l,i) :=
  Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

theorem target_mem {u : Vertex m} (h : u∈sources k) : straight m u∈touched k :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

theorem touched_card (k : Key m) : (touched k).card≤6 := by
  have three : (sources k).card≤3 := by
    exact (Finset.card_image_le).trans (by simp)
  exact (Finset.card_union_le ..).trans (Nat.add_le_add three (Finset.card_image_le.trans three))

def start (v : Vertex m) : ℤ :=
  if v.1=0 ∧ v.2.1=0 then 2*(v.2.2.val:ℤ)-1 else 2*(v.2.2.val:ℤ)

private theorem route_zero (m : ℕ) : route (zero m)=around m := by
  have eq : orient (zero m)=1 := by
    apply Equiv.ext
    rintro ⟨a,i⟩
    rfl
  simp [route,eq]

private theorem front (a : Fin 3) (i : Block m) : straight m (0,a,i)=(1,a,i) := rfl

private theorem back (a : Fin 3) (i : Block m) : straight m (1,a,i)=(0,around m (a,i)) := by
  change (0,route (zero m) (a,i))=_
  rw [route_zero]

private theorem source_time (l : Fin 2) (a : Fin 3) (i : Block m) :
    start (l,a,i)≤time (l,i) ∧ time (l,i)≤start (l,a,i)+1 := by
  fin_cases l <;> fin_cases a <;> norm_num [start,time] <;> omega

private theorem target_time (l : Fin 2) (a : Fin 3) (i : Block m)
    (ordinary : straight m (l,a,i)≠(0,0,0)) :
    start (straight m (l,a,i))≤time (l,i) ∧ time (l,i)≤start (straight m (l,a,i))+1 := by
  fin_cases l
  · change start (straight m (0,a,i))≤time (0,i) ∧ time (0,i)≤start (straight m (0,a,i))+1
    rw [front]
    norm_num [time,start]
  · change straight m (1,a,i)≠(0,0,0) at ordinary
    change start (straight m (1,a,i))≤time (1,i) ∧ time (1,i)≤start (straight m (1,a,i))+1
    rw [back] at ordinary ⊢
    fin_cases a
    · change start (0,1,i)≤time (1,i) ∧ time (1,i)≤start (0,1,i)+1
      norm_num [start,time]
      omega
    · change start (0,2,i)≤time (1,i) ∧ time (1,i)≤start (0,2,i)+1
      norm_num [start,time]
      omega
    · change (0,0,finRotate (m+1) i)≠((0,0,0) : Vertex m) at ordinary
      have ne : i≠Fin.last m := by
        rintro rfl
        exact ordinary (by rw [finRotate_last])
      change start (0,0,finRotate (m+1) i)≤time (1,i) ∧ time (1,i)≤start (0,0,finRotate (m+1) i)+1
      simp only [start,time,and_self,if_true,coe_finRotate_of_ne_last ne,Nat.cast_add,Nat.cast_one]
      norm_num
      omega

theorem touched_time (k : Key m) (v : Vertex m) (here : v∈touched k) (ordinary : v≠(0,0,0)) :
    start v≤time k ∧ time k≤start v+1 := by
  rcases Finset.mem_union.mp here with src|dst
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp src
    exact source_time k.1 a k.2
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp dst
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    exact target_time k.1 a k.2 ordinary

end PhysicalPnp.TourSwitchPaired.Geometry
