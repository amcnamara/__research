import PhysicalPnp.TourSwitchLaneIndex
import PhysicalPnp.FixedSearchDotCrossingPartition
import Mathlib.Data.Int.Interval

/-! Double the number of three-lane blocks and set the second half of
the mask to false. The final block of rows in the sender's original
adjacency square is then identical on every input. Each internal cut
in those rows separates the two private masks on the actual input tape. -/
namespace PhysicalPnp.TourSwitchLaneGap
open TourSwitchLaneIndex (Bits Block sender receiver)
open TourSwitchLaneChannel (file half)

def ambient (m : ℕ) := 2*m+1
def lanes (m : ℕ) := 3*(ambient m+1)
theorem lanes_eq (m : ℕ) : lanes m=6*(m+1) := by unfold lanes ambient; ring

def embed (x : Bits m) : Bits (ambient m) := fun j=>
  if h : j.val<m+1 then x ⟨j.val,h⟩ else false

def left (x : Bits m) := half 0 (sender (embed x))
def right (y : Bits m) := half 1 (receiver (embed y))
def input (x y : Bits m) := file (sender (embed x)) (receiver (embed y))

theorem input_length (x y : Bits m) : (input x y).length=144*(m+1)^2 := by
  change (file (k:=lanes m) _ _).length=_
  rw [TourSwitchLaneChannel.file_length,lanes_eq]
  ring

theorem tour_iff (x y : Bits m) :
    TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*lanes m) (input x y)) ↔
      ∀i,x i=true → y i=false := by
  refine (TourSwitchLaneIndex.raw_disjoint (embed x) (embed y)).trans ?_
  constructor
  · intro disjoint i selected
    let j : Block (ambient m) := ⟨i.val,by have h:=i.isLt; unfold ambient; omega⟩
    exact (by simpa [embed,j,i.isLt] using disjoint j (by simpa [embed,j,i.isLt] using selected))
  · intro disjoint i selected
    by_cases small : i.val<m+1
    · simp only [embed,dif_pos small] at selected ⊢
      exact disjoint _ selected
    · simp [embed,small] at selected

/-- First bit of the common row interval. -/
def start (m : ℕ) := (5*(m+1))*(2*lanes m)
/-- First bit of the receiver's half. -/
def stop (m : ℕ) := 2*(lanes m)^2
theorem start_eq (m : ℕ) : start m=60*(m+1)^2 := by rw [start,lanes_eq]; ring
theorem stop_eq (m : ℕ) : stop m=72*(m+1)^2 := by rw [stop,lanes_eq]; ring
theorem left_length (x : Bits m) : (left x).length=stop m := TourSwitchLaneChannel.half_length ..

/-- In row-major order these are precisely the final m+1 lanes: their
first coordinate is 2, and their within-group block index is inactive. -/
theorem row_coordinates (u : Fin (lanes m)) (late : 5*(m+1)≤u.val) :
    (finProdFinEquiv.symm u : Fin 3 × Block (ambient m)).1=2 ∧
      m+1≤(finProdFinEquiv.symm u : Fin 3 × Block (ambient m)).2.val := by
  obtain ⟨⟨a,j⟩,rfl⟩:=(finProdFinEquiv (m:=3) (n:=ambient m+1)).surjective u
  simp only [Equiv.symm_apply_apply]
  change 5*(m+1)≤j.val+(ambient m+1)*a.val at late
  have ja := j.isLt
  have amax : a.val≤2 := by have h:=a.isLt; omega
  have mulmax:=Nat.mul_le_mul_left (ambient m+1) amax
  constructor
  · apply Fin.ext
    change a.val=2
    by_contra ne
    have one : a.val≤1 := by omega
    have h:=Nat.mul_le_mul_left (ambient m+1) one
    unfold ambient at ja late h
    omega
  · unfold ambient at late mulmax
    omega

theorem trailing_row (x : Bits m) (u : Fin (lanes m)) (late : 5*(m+1)≤u.val) :
    sender (embed x) u=u := by
  let e : Fin 3 × Block (ambient m) ≃ Fin (lanes m) := finProdFinEquiv
  have inactive : embed x (e.symm u).2=false :=
    dif_neg (show ¬(e.symm u).2.val<m+1 from Nat.not_lt.mpr (row_coordinates u late).2)
  have stays : TourSwitchLaneIndex.prefixPerm (embed x) (e.symm u)=e.symm u := by
    change (TourSwitchLaneIndex.twist (embed x (e.symm u).2) (e.symm u).1,(e.symm u).2)=e.symm u
    rw [inactive]
    rfl
  change e (TourSwitchLaneIndex.prefixPerm (embed x) (e.symm u))=u
  rw [stays,Equiv.apply_symm_apply]

theorem trailing_bit (x x' : Bits m) (z : Fin (lanes m*(2*lanes m))) (late : start m≤z.val) :
    (left x)[z.val]?=(left x')[z.val]? := by
  let row:=(finProdFinEquiv.symm z : Fin (lanes m) × Fin (2*lanes m)).1
  have width : 0<2*lanes m := by rw [lanes_eq]; omega
  have hr : 5*(m+1)≤row.val := (Nat.le_div_iff_mul_le width).2 late
  have a:=trailing_row x row hr
  have b:=trailing_row x' row hr
  have size : z.val<3*(ambient m+1)*(2*(3*(ambient m+1))) := z.isLt
  simp only [left,half,List.getElem?_ofFn,dif_pos size,Fin.eta]
  exact congrArg (fun dest=>some (decide ((finProdFinEquiv.symm z : Fin (lanes m) × Fin (2*lanes m)).2=
    finProdFinEquiv (finRotate 2 0,dest)))) (a.trans b.symm)

theorem common_tail (x x' : Bits m) (j : ℕ) (late : start m≤j) :
    (left x).drop j=(left x').drop j := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop,List.getElem?_drop]
  by_cases h : j+i<lanes m*(2*lanes m)
  · exact trailing_bit x x' ⟨j+i,h⟩ (late.trans (Nat.le_add_right j i))
  · have size : ¬j+i<3*(ambient m+1)*(2*(3*(ambient m+1))) := h
    simp only [left,half,List.getElem?_ofFn,dif_neg size]

def leftPart (j : ℕ) (x : Bits m) := (left x).take j
def rightPart (j : ℕ) (y : Bits m) := (left (m:=m) (fun _=>false)).drop j ++ right y

theorem input_split (x y : Bits m) (j : ℕ) (late : start m≤j) :
    input x y=leftPart j x++rightPart j y := by
  change left x++right y=(left x).take j++((left (fun _=>false : Bits m)).drop j++right y)
  rw [←common_tail x _ j late,←List.append_assoc,List.take_append_drop]

theorem leftPart_length (j : ℕ) (x : Bits m) (inside : j≤stop m) : (leftPart j x).length=j := by
  simp [leftPart,left_length,Nat.min_eq_left inside]

def cuts (m : ℕ) : Finset ℤ := Finset.Ioc (start m : ℤ) (stop m : ℤ)

theorem cuts_card (m : ℕ) : (cuts m).card=12*(m+1)^2 := by
  rw [cuts,Int.card_Ioc,start_eq,stop_eq]
  generalize (m+1)^2=t
  omega

theorem separated (M : Machine) (m : ℕ) (j : ℤ) (hj : j∈cuts m) :
    FixedSearch.DotCrossing.Separated M j (input (m:=m)) := by
  obtain ⟨lo,hi⟩:=Finset.mem_Ioc.mp hj
  have lo' : start m≤j.toNat := by omega
  have pos : 0<j.toNat := by omega
  have within : j.toNat≤stop m := by omega
  have restore : (j.toNat : ℤ)=j := by omega
  have divided := FixedSearch.DotCrossing.split M (leftPart (m:=m) j.toNat) (rightPart (m:=m) j.toNat)
    j.toNat pos (fun x=>leftPart_length _ x within)
  have spell : (fun x y=>leftPart j.toNat x++rightPart j.toNat y)=input (m:=m) :=
    funext (fun x=>funext (fun y=>(input_split x y _ lo').symm))
  rwa [restore,spell] at divided

end PhysicalPnp.TourSwitchLaneGap
