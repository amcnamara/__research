import PhysicalPnp.TourSwitchBranchRoute
import PhysicalPnp.TourSwitchParseCovers
import PhysicalPnp.TourSwitchWord

/-! A row-major Boolean adjacency word carries no names, programs or
switch directory. Only a nonempty loopless graph of in/out degree two
can pass the parser. On success the answer lists one destination number
per source vertex, in the original row order. -/
namespace PhysicalPnp.TourSwitchRawBranch
open TourSwitchParse TourSwitchWord
open TourSwitchMerge (Table Stores)

def Hamiltonian (A : Matrix n) : Prop :=
  ∃p : Perm n,Cover A p ∧ p.IsCycleOn Set.univ

def boardSearch (B : Board n) : Option (Table n) :=
  let D:=B.directory
  (TourSwitchBranch.solve B.base D.large D.small).map TourSwitchBranch.Witness.next

theorem board_sound (B : Board n) (A : Matrix n) (spec : Represents B A) (v : Table n)
    (hit : boardSearch B=some v) : ∃p : Perm n,Stores v p ∧ Cover A p ∧ p.IsCycleOn Set.univ := by
  obtain ⟨w,found,rfl⟩:=Option.map_eq_some'.mp hit
  have h:=TourSwitchBranch.sound B.base B.large B.small w found
  refine ⟨_,h.stored,?_,h.tour⟩
  exact B.directory.subproducts_cover spec (TourSwitchBranch.select_sublist w.flags B.large) h.available

theorem board_complete (B : Board n) (A : Matrix n) (spec : Represents B A) :
    (boardSearch B).isSome=true ↔ Hamiltonian A := by
  constructor
  · intro success
    obtain ⟨v,hit⟩:=Option.isSome_iff_exists.mp success
    obtain ⟨p,_,legal,tour⟩:=board_sound B A spec v hit
    exact ⟨p,legal,tour⟩
  · rintro ⟨p,legal,tour⟩
    obtain ⟨big,little,hb,hl,rfl⟩:=(cover_iff_subproducts spec p).1 legal
    exact (by simpa [boardSearch] using
      (TourSwitchBranch.complete B.base B.large B.small).2 ⟨big,little,hb,hl,tour⟩)

def atSize (n : ℕ) (bits : Word) : Option (Table n) := (parse n bits).bind boardSearch

theorem atSize_complete (n : ℕ) (bits : Word) :
    (atSize n bits).isSome=true ↔ bits.length=n*n ∧ Regular (matrix n bits) ∧ Hamiltonian (matrix n bits) := by
  constructor
  · intro yes
    obtain ⟨v,returned⟩:=Option.isSome_iff_exists.mp yes
    obtain ⟨B,parsed,found⟩:=Option.bind_eq_some.mp returned
    have shape:=(parse_isSome n bits).1 (Option.isSome_iff_exists.mpr ⟨B,parsed⟩)
    exact ⟨shape.1,shape.2,(board_complete B _ (parse_spec n bits B parsed)).1
      (Option.isSome_iff_exists.mpr ⟨v,found⟩)⟩
  · rintro ⟨len,regular,ham⟩
    obtain ⟨B,parsed⟩:=Option.isSome_iff_exists.mp ((parse_isSome n bits).2 ⟨len,regular⟩)
    simpa [atSize,parsed] using (board_complete B _ (parse_spec n bits B parsed)).2 ham

def typed (bits : Word) := atSize (side bits.length) bits

def destinations (v : Table n) : List ℕ := List.ofFn (fun i=>(v.get i).val)

def solve (bits : Word) : Option (List ℕ) := (typed bits).map destinations

theorem solve_isSome (bits : Word) : (solve bits).isSome=(typed bits).isSome := by
  unfold solve
  cases typed bits <;> rfl

theorem solve_complete (bits : Word) : (solve bits).isSome=true ↔
    ∃n,bits.length=n*n ∧ Regular (matrix n bits) ∧ Hamiltonian (matrix n bits) := by
  rw [solve_isSome,typed,atSize_complete]
  constructor
  · exact fun h=>⟨_,h⟩
  · rintro ⟨n,len,regular,ham⟩
    have inferred : side bits.length=n := len ▸ side_square n
    rw [inferred]
    exact ⟨len,regular,ham⟩

theorem solve_encode (A : Matrix n) :
    (solve (encode A)).isSome=true ↔ Regular A ∧ Hamiltonian A := by
  rw [solve_isSome,typed,atSize_complete]
  have inferred : side (encode A).length=n := by rw [encode_length,side_square]
  rw [inferred,encode_length,matrix_encode]
  simp

theorem output_spec (bits : Word) (out : List ℕ) (found : solve bits=some out) :
    ∃p : Perm (side bits.length),out=List.ofFn (fun i=>(p i).val) ∧
      Cover (matrix (side bits.length) bits) p ∧ p.IsCycleOn Set.univ := by
  obtain ⟨v,accepted,rfl⟩:=Option.map_eq_some'.mp found
  obtain ⟨B,parsed,located⟩:=Option.bind_eq_some.mp accepted
  obtain ⟨p,stored,legal,tour⟩:=board_sound B _ (parse_spec _ bits B parsed) v located
  exact ⟨p,congrArg List.ofFn (funext fun i=>congrArg Fin.val (stored i)),legal,tour⟩

end PhysicalPnp.TourSwitchRawBranch
