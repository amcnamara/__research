import PhysicalPnp.FixedSearchCrossingParallel
import PhysicalPnp.FixedSearchCrossingBound

/-! A matched nearest-neighbor upper bound for the exact canonical files of
the one-head crossing lower bound. Both blocks include every raw framing
and name bit. One known sign bit differs even for equal names. -/
namespace PhysicalPnp.FixedSearch.Crossing.Parallel

open Files (Payload file name lanes)

def block (sign : Bool) (a : Payload n) : Word := [true,true,sign]++lanes (name a)++[false,false]

def width (n : ℕ) := 4*n+5

theorem blocks (a b : Payload n) : file a b=block false a++block true b++[false] := by
  rw [Files.shape]
  simp [block,Files.left,Files.gap,Files.right,name,lanes,List.flatMap_append,List.append_assoc]

private theorem lane_length (w : Word) : (lanes w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => change (lanes w).length+1+1=2*(w.length+1); omega

theorem block_length (sign : Bool) (a : Payload n) : (block sign a).length=width n := by
  simp [block,lane_length,name,width]; omega

private theorem lane_injective : Function.Injective lanes := by
  intro u v eq
  induction u generalizing v with
  | nil => cases v <;> simp_all [lanes]
  | cons a as ih =>
    cases v with
    | nil => simp [lanes] at eq
    | cons b bs =>
      change true::a::lanes as=true::b::lanes bs at eq
      simp only [List.cons.injEq,true_and] at eq
      exact congrArg₂ List.cons eq.1 (ih eq.2)

private theorem block_injective (sign : Bool) : Function.Injective (@block n sign) := by
  intro a b same
  have body : lanes (name a)=lanes (name b) := by simpa [block,List.append_assoc] using same
  exact Files.name_injective _ (lane_injective body)

private theorem except_sign (a : Payload n) (j : ℕ) (off : j≠2) : (block true a)[j]?=(block false a)[j]? := by
  have fixed : (block false a).set 2 true=block true a := rfl
  rw [←fixed,List.getElem?_set_ne off.symm]

/-- The shift takes each bit from the same offset of the other block, on
these actual serialized words. -/
theorem paired_at (a b : Payload n) (j : ℕ) (hj : j<width n) :
    (file a b)[j]?=(block false a)[j]? ∧ (file a b)[width n+j]?=(block true b)[j]? := by
  have l : j<(block false a).length := by simpa [block_length] using hj
  have r : j<(block true b).length := by simpa [block_length] using hj
  have far : (block false a).length≤width n+j := by rw [block_length]; omega
  simp only [blocks,List.append_assoc,List.getElem?_append_left l,List.getElem?_append_right far,block_length,
    Nat.add_sub_cancel_left,List.getElem?_append_left r,and_self]

theorem sign_ports (a b : Payload n) : (file a b)[2]?=some false ∧ (file a b)[width n+2]?=some true := by
  have h := paired_at a b 2 (by dsimp [width]; omega)
  exact ⟨h.1,h.2⟩

theorem end_bit (a b : Payload n) : (file a b)[2*width n]?=some false := by
  rw [blocks,List.getElem?_append_right (by simp [block_length]; omega),List.length_append,block_length,block_length]
  rw [show 2*width n-(width n+width n)=0 by omega]; rfl

private theorem differs (a b : Payload n) :
    (∃j,j<width n ∧ j≠2 ∧ (block false a)[j]?.getD false≠(block true b)[j]?.getD false) ↔ a≠b := by
  constructor
  · rintro ⟨j,_,off,diff⟩ rfl
    exact diff (congrArg (fun v : Option Bool => v.getD false) (except_sign a j off).symm)
  · intro ne
    by_contra none
    apply ne
    apply block_injective true
    apply List.ext_getElem
    · simp [block_length]
    · intro j ha hb
      by_cases sign : j=2
      · subst j; rfl
      · have first : (block false a)[j]?.getD false=(block true b)[j]?.getD false := by
          by_contra wrong
          exact none ⟨j,by simpa [block_length] using ha,sign,wrong⟩
        rw [←except_sign a j sign,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb] at first
        exact first

/-- A criterion stated solely on the actual raw bits. Independent
readers may use it without invoking the scheduled line. -/
theorem raw_difference (a b : Payload n) :
    (∃j,j<width n ∧ j≠2 ∧ (file a b)[j]?.getD false≠(file a b)[width n+j]?.getD false) ↔ a≠b := by
  rw [←differs]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  rw [(paired_at a b j hj).1,(paired_at a b j hj).2]

theorem raw_sat_iff (a b : Payload n) :
    (∃j,j<width n ∧ j≠2 ∧ (file a b)[j]?.getD false≠(file a b)[width n+j]?.getD false) ↔
      HistoryCNF.binarySATLanguage (file a b)=true := by
  rw [raw_difference,Files.sat,decide_eq_true_eq]

/-- Every accepted answer is read at the fixed left endpoint. The only
external schedule argument is the length of the raw input. -/
theorem correct (a b : Payload n) : (run (file a b)).1=HistoryCNF.binarySATLanguage (file a b) := by
  have size : (file a b).length=2*width n+1 := by rw [Files.file_length]; dsimp [width]; omega
  apply Bool.eq_iff_iff.mpr
  rw [compares _ _ size (by dsimp [width]; omega),raw_sat_iff]

theorem serialized_correct (a b : Payload n) :
    (run (HistoryCNF.serialize (Files.typed a b))).1=HistoryCNF.binarySATLanguage (file a b) := by
  rw [Files.serialized,correct]

/-- There are L stations with three bits per cell and four possible
uniform opcodes. The raw-to-cell fanout is one local initialization layer.
There are L subsequent layers and exactly L² local gate evaluations. -/
theorem accounting (a b : Payload n) :
    let x := file a b
    let L := 8*n+11
    (load x).size=L ∧ Fintype.card Cell=8 ∧ Fintype.card Op=4 ∧ (schedule x.length).length=L ∧
      1+(schedule x.length).length=L+1 ∧ (run x).2=L^2 := by
  let x := file a b
  let L := 8*n+11
  have length : x.length=L := Files.file_length a b
  have layers : (schedule x.length).length=L := by rw [depth,length]; dsimp [L]; omega
  have work := (resources (schedule x.length) (load x)).2
  have loaded : 1+(schedule x.length).length=L+1 := by rw [layers,Nat.add_comm]
  refine ⟨by simpa using length,by decide,by decide,layers,loaded,?_⟩
  change (execute (schedule x.length) (load x)).2=L^2
  rw [work,load_size,length]
  rw [length] at layers
  rw [layers,pow_two]

/-- Match the depth and the one-head time bounds on a single concrete
diagonal input selected for the proposed native decider. -/
theorem matched (M : Machine) (n : ℕ) (positive : 0<n)
    (decides : ∀ a b : Payload n, ∃t,(M.run (M.initial (file a b) []) t).control=.halt (decide (a≠b))) :
    ∃a : Payload n, let x := file a a
      (run x)=(false,x.length^2) ∧ (schedule x.length).length=x.length ∧
      ∀t,(M.run (M.initial x []) t).control=.halt false → n*((n-1)/bits M)≤2*t := by
  obtain ⟨a,hard⟩ := quadratic M n positive decides
  have size := Files.file_length a a
  have stats := accounting a a
  have answer : (run (file a a)).1=false := by simp [correct,Files.sat]
  have cost : (run (file a a)).2=(file a a).length^2 := size.symm ▸ stats.2.2.2.2.2
  exact ⟨a,Prod.ext answer cost,stats.2.2.2.1.trans size.symm,hard⟩

end PhysicalPnp.FixedSearch.Crossing.Parallel
