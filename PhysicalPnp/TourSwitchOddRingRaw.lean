import PhysicalPnp.TourSwitchOddRingWidth
import PhysicalPnp.TourSwitchOddRingConnected
import PhysicalPnp.TourSwitchHybrid

/-! The actual row-major files have the same size and opposite decisions.
Every parsed hint has many long factors and a large frontier. On this
matched family a single addressed adjacency bit suffices after reading
the file length. -/
namespace PhysicalPnp.TourSwitchOddRing

open Equiv Equiv.Perm
open TourSwitchParse (Board Represents)

theorem parsed (m : ℕ) (yes : Bool) :
    ∃ B : Board (size m), TourSwitchParse.parse (size m) (word m yes)=some B := by
  apply Option.isSome_iff_exists.mp
  rw [TourSwitchParse.parse_isSome]
  refine ⟨TourSwitchWord.encode_length _,?_⟩
  simpa only [word,TourSwitchWord.matrix_encode] using regular (number m) (base m yes)

theorem parsed_spec (m : ℕ) (yes : Bool) (B : Board (size m))
    (hit : TourSwitchParse.parse (size m) (word m yes)=some B) :
    Represents B (matrix (number m) (base m yes)) := by
  simpa only [word,TourSwitchWord.matrix_encode] using TourSwitchParse.parse_spec _ _ B hit

theorem parsed_counts (m : ℕ) (yes : Bool) (B : Board (size m))
    (hit : TourSwitchParse.parse (size m) (word m yes)=some B) :
    B.large.length=side m ∧ B.small=[] :=
  directory_counts B.directory (number m) (base m yes) (parsed_spec m yes B hit)

theorem parsed_width (m : ℕ) (yes : Bool) (hint : Option (List ℕ)) :
    2*side m-1≤TourSwitchFrontier.widthAt hint (size m) (word m yes) := by
  obtain ⟨B,hit⟩ := parsed m yes
  change _≤((TourSwitchParse.parse (size m) (word m yes)).map _).getD 0
  rw [hit]
  exact all_orders B.directory (number m) (base m yes) (parsed_spec m yes B hit) _
    (TourSwitchFrontier.orderFor_perm _ hint)

theorem raw_decision (m : ℕ) (yes : Bool) (hint : Option (List ℕ)) :
    (TourSwitchRawBranch.solve (word m yes)).isSome=yes ∧
    (TourSwitchFrontier.solveWith hint (word m yes)).isSome=yes := by
  let A := matrix (number m) (base m yes)
  have ha := regular (number m) (base m yes)
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [word,TourSwitchRawBranch.solve_encode,matched]
    exact and_iff_right ha
  · apply Bool.eq_iff_iff.mpr
    rw [TourSwitchFrontier.solveWith_complete]
    constructor
    · rintro ⟨v,len,_,tour⟩
      have square : (word m yes).length=size m*size m := TourSwitchWord.encode_length _
      obtain rfl : v=size m := by nlinarith
      rw [word,TourSwitchWord.matrix_encode] at tour
      exact (matched _ _).mp tour
    · intro good
      refine ⟨size m,TourSwitchWord.encode_length _,?_⟩
      simpa only [word,TourSwitchWord.matrix_encode] using And.intro ha ((matched _ _).mpr good)

theorem hybrid_profile (m : ℕ) (yes : Bool) (hint : Option (List ℕ)) :
    (TourSwitchHybrid.measureWith hint (word m yes)).value=
      some ⟨side m,TourSwitchFrontier.widthAt hint (size m) (word m yes)⟩ := by
  obtain ⟨B,hit⟩ := parsed m yes
  rw [TourSwitchHybrid.measure_parsed hint _ B hit,(parsed_counts m yes B hit).1]
  have measured : TourSwitchFrontier.widthAt hint (size m) (word m yes)=
      TourSwitchFrontier.width (TourSwitchFrontier.groups B.directory (TourSwitchFrontier.orderFor B.directory hint)) := by
    change ((TourSwitchParse.parse (size m) (word m yes)).map _).getD 0 = _
    rw [hit]
    rfl
  rw [measured]

theorem hybrid_exponent (m : ℕ) (yes : Bool) (hint : Option (List ℕ)) :
    TourSwitchHybrid.exponent (TourSwitchHybrid.measureWith hint (word m yes)).value=side m := by
  rw [hybrid_profile]
  apply min_eq_left
  have budget : side m≤2*side m-1 := by unfold side; omega
  exact budget.trans (parsed_width m yes hint)

theorem hybrid_decision (m : ℕ) (yes : Bool) (hint : Option (List ℕ)) :
    (TourSwitchHybrid.solveWith hint (word m yes)).isSome=yes := by
  apply Bool.eq_iff_iff.mpr
  rw [TourSwitchHybrid.solveWith_complete,←TourSwitchFrontier.solveWith_complete hint,
    (raw_decision m yes hint).2]

theorem raw_connected (m : ℕ) (yes : Bool) (i j : Fin (size m)) :
    Relation.ReflTransGen (fun a b => TourSwitchParse.matrix (size m) (word m yes) a b=true) i j := by
  rw [word,TourSwitchWord.matrix_encode]
  exact strongly_connected _ _ i j

/-- The canonical position tests lane zero in layer one, from the last lane
of layer zero. The ordinary word stores this true precisely on the yes file. -/
def read (w : Word) : Bool :=
  let n := TourSwitchWord.side w.length
  let s := TourSwitchWord.side n
  w[(s-1)*n+s]?.getD false

theorem read_word (m : ℕ) (yes : Bool) : read (word m yes)=yes := by
  let l : Lane m := Fin.last (2*m+2)
  let u := (number m).symm (0,l)
  let v := (number m).symm (1,0)
  have length : (word m yes).length=size m*size m := TourSwitchWord.encode_length _
  have one : (1 : Lane m).val=1 := by
    change 1 % (2*m+3)=1
    exact Nat.mod_eq_of_lt (by omega)
  have source : u.val=side m-1 := by
    simp only [u,number,Equiv.symm_symm,finProdFinEquiv_apply_val,Fin.val_zero,Nat.mul_zero,
      Nat.add_zero,l,Fin.val_last,side,Nat.add_sub_cancel]
    omega
  have target : v.val=side m := by
    simp only [v,number,Equiv.symm_symm,finProdFinEquiv_apply_val,Fin.val_zero,one,Nat.mul_one,Nat.zero_add]
  have fromFile : read (word m yes)=matrix (number m) (base m yes) u v := by
    have h := congrFun (congrFun (TourSwitchWord.matrix_encode (matrix (number m) (base m yes))) u) v
    change (word m yes).toArray[u.val*size m+v.val]?.getD false=_ at h
    rw [source,target,List.getElem?_toArray] at h
    simpa only [read,length,TourSwitchWord.side_square] using h
  have l0 : l≠0 := by
    intro h
    have hh := congrArg Fin.val h
    change 2*m+2=0 at hh
    omega
  have l1 : l≠1 := by
    intro h
    have hh := (congrArg Fin.val h).trans one
    change 2*m+2=1 at hh
    omega
  have last : rot m l=0 := finRotate_last
  rw [fromFile]
  cases yes <;> simp [matrix,edge,u,v,finRotate_apply_zero,base,last,Equiv.swap_apply_def,
    l0,l1,Ne.symm l0,Ne.symm l1]

end PhysicalPnp.TourSwitchOddRing
