import PhysicalPnp.TourSwitchFrontierRaw
import PhysicalPnp.TourSwitchRawBranchCheck
import PhysicalPnp.TourSwitchBasis

/-! Select a reachable flag word with binary linear algebra, turn the answer
back into source-ordered original vertex numbers, and check that table against
the input. The default uses the native order of the recovered roots. -/
namespace PhysicalPnp.TourSwitchFrontier
open TourSwitchParse (Board Directory Represents Cover Regular matrix parse)
open TourSwitchBasis (dot follow)
open TourSwitchMerge (Table Stores)
open TourSwitchRawBranch (Hamiltonian destinations verify)
open TourSwitchWord (side)
open private flags_of_map from PhysicalPnp.TourSwitchFrontierRaw

variable {n : ℕ} {B : Board (n+1)}

def recover (D : Directory B) (order : List (Fin (n+1))) (flags : List Bool) : Table (n+1) :=
  let table:=flags.toArray
  Vector.ofFn (fun i=> B.base
    (if table[order.idxOf (D.root i)]?.getD false then B.switch i else i))

theorem recover_stores (D : Directory B) (order : List (Fin (n+1))) (ord : order.Perm D.roots)
    (bits : Fin (n+1)→Bool) : Stores (recover D order (order.map bits)) (selected D bits) := by
  intro i
  have mem : D.root i∈order := ord.mem_iff.mpr ((D.mem_roots _).mpr (D.root_root _))
  simp [recover,Vector.get,selected_apply,List.getElem?_map,List.getElem?_idxOf mem]

def boardSolve (D : Directory B) (order : List (Fin (n+1))) : Option (Table (n+1)) :=
  (TourSwitchBasis.solve (unit _) (layers (groups D order)) (unit _)).map (recover D order)

theorem board_sound (D : Directory B) (order : List (Fin (n+1))) (ord : order.Perm D.roots)
    {A : TourSwitchParse.Matrix (n+1)} (rep : Represents B A) (v : Table (n+1))
    (found : boardSolve D order=some v) :
    ∃p : Equiv.Perm (Fin (n+1)), Stores v p ∧ Cover A p ∧ p.IsCycleOn Set.univ := by
  obtain ⟨flags,ans,rfl⟩:=Option.map_eq_some_iff.mp found
  obtain ⟨endVec,path,one⟩:=TourSwitchBasis.sound _ _ _ flags ans
  have len : flags.length=order.length := by
    simpa [layers,groups] using TourSwitchBasis.follow_length path
  obtain ⟨bits,rfl⟩:=flags_of_map order (ord.nodup_iff.mpr D.roots_nodup) flags len
  refine ⟨selected D bits,recover_stores D order ord bits,(cover_iff_selected D rep _).mpr ⟨bits,rfl⟩,?_⟩
  by_contra no
  have h:=fixed_tour D order ord bits
  simp [path,one,no] at h

theorem board_complete (D : Directory B) (order : List (Fin (n+1))) (ord : order.Perm D.roots)
    {A : TourSwitchParse.Matrix (n+1)} (rep : Represents B A) :
    (boardSolve D order).isSome=true ↔ Hamiltonian A := by
  constructor
  · intro yes
    obtain ⟨v,hv⟩:=Option.isSome_iff_exists.mp yes
    obtain ⟨p,_,legal,full⟩:=board_sound D order ord rep v hv
    exact ⟨p,legal,full⟩
  · rintro ⟨p,legal,full⟩
    obtain ⟨bits,rfl⟩:=(cover_iff_selected D rep _).mp legal
    have h:=fixed_tour D order ord bits
    rw [if_pos full] at h
    obtain ⟨v,path,one⟩:=Option.map_eq_some_iff.mp h
    simpa [boardSolve] using (TourSwitchBasis.complete (unit _) (layers (groups D order)) (unit _)).mpr
      ⟨order.map bits,v,path,one⟩

def named (v : ℕ) (xs : List ℕ) : List (Fin v) :=
  xs.filterMap (fun x=>if h:x<v then some ⟨x,h⟩ else none)

/-- An optional proposal is used only if it lists the full root directory
exactly once. Any other proposal falls back to the recovered order. -/
def orderFor (D : Directory B) (hint : Option (List ℕ)) : List (Fin (n+1)) :=
  let roots:=D.roots
  match hint with
  | none=>roots
  | some names=>
    if names.length=roots.length then
      let rs:=named (n+1) names
      if rs.Perm roots then rs else roots
    else roots

theorem orderFor_perm (D : Directory B) (hint : Option (List ℕ)) : (orderFor D hint).Perm D.roots := by
  cases hint with
  | none=>rfl
  | some names=>
    simp only [orderFor]
    split
    · split
      · assumption
      · rfl
    · rfl

@[simp] theorem named_map (v : ℕ) (xs : List (Fin v)) : named v (xs.map Fin.val)=xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simpa [named,x.isLt] using ih

/-- A numeric presentation of a valid chosen order installs that order. -/
theorem orderFor_named (D : Directory B) (order : List (Fin (n+1))) (ord : order.Perm D.roots) :
    orderFor D (some (order.map Fin.val))=order := by
  simp [orderFor,named_map,ord.length_eq,ord]

def atSize (hint : Option (List ℕ)) : ℕ→Word→Option (List ℕ)
  | 0,_=>none
  | n+1,w=> (parse (n+1) w).bind (fun B=>
    let D:=B.directory
    (boardSolve D (orderFor D hint)).map destinations)

theorem atSize_complete (hint : Option (List ℕ)) (v : ℕ) (w : Word) : (atSize hint v w).isSome=true ↔
    w.length=v*v ∧ Regular (matrix v w) ∧ Hamiltonian (matrix v w) := by
  cases v with
  | zero =>
    exact ⟨fun h=>by contradiction,fun h=>False.elim (Nat.not_lt_zero _ h.2.1.positive)⟩
  | succ n =>
    cases result : parse (n+1) w with
    | none =>
      have no : ¬(w.length=(n+1)*(n+1) ∧ Regular (matrix (n+1) w)) := by
        intro yes
        have h:=(TourSwitchParse.parse_isSome _ w).mpr yes
        simp [result] at h
      simp [atSize,result]
      tauto
    | some B =>
      have shape:=(TourSwitchParse.parse_isSome _ w).mp (Option.isSome_iff_exists.mpr ⟨B,result⟩)
      simp only [atSize,result,Option.bind_some,Option.isSome_map,shape.1,shape.2,true_and]
      change ((boardSolve B.directory (orderFor B.directory hint)).map destinations).isSome=true ↔ _
      have h:=board_complete B.directory (orderFor B.directory hint) (orderFor_perm _ hint)
        (TourSwitchParse.parse_spec _ w B result)
      cases hit : boardSolve B.directory (orderFor B.directory hint) <;> simpa [hit] using h

theorem atSize_witness (hint : Option (List ℕ)) (v : ℕ) (w : Word) (out : List ℕ)
    (hit : atSize hint v w=some out) : ∃p : Equiv.Perm (Fin v), out=List.ofFn (fun i=>(p i).val) ∧
      Cover (matrix v w) p ∧ p.IsCycleOn Set.univ := by
  cases v with
  | zero => contradiction
  | succ n =>
    obtain ⟨B,parsed,found⟩:=Option.bind_eq_some.mp hit
    obtain ⟨table,ok,rfl⟩:=Option.map_eq_some_iff.mp found
    obtain ⟨p,stored,legal,full⟩:=board_sound _ _ (orderFor_perm _ hint)
      (TourSwitchParse.parse_spec _ w B parsed) table ok
    exact ⟨p,congrArg List.ofFn (funext fun i=>congrArg Fin.val (stored i)),legal,full⟩

def candidate (hint : Option (List ℕ)) (w : Word) := atSize hint (side w.length) w

theorem candidate_verified (hint : Option (List ℕ)) (w : Word) (out : List ℕ)
    (hit : candidate hint w=some out) : verify w out=true := by
  have yes:=(atSize_complete hint (side w.length) w).mp (Option.isSome_iff_exists.mpr ⟨out,hit⟩)
  exact (TourSwitchRawBranch.verify_iff w out).mpr ⟨yes.1,yes.2.1,atSize_witness hint _ w out hit⟩

def solveWith (hint : Option (List ℕ)) (w : Word) := (candidate hint w).filter (verify w)
def solve (w : Word) := solveWith none w

theorem solveWith_eq (hint : Option (List ℕ)) (w : Word) : solveWith hint w=candidate hint w := by
  unfold solveWith
  cases h : candidate hint w with
  | none=>rfl
  | some out=>simp [candidate_verified hint w out h]

theorem solveWith_complete (hint : Option (List ℕ)) (w : Word) :
    (solveWith hint w).isSome=true ↔
      ∃v,w.length=v*v ∧ Regular (matrix v w) ∧ Hamiltonian (matrix v w) := by
  rw [solveWith_eq,candidate,atSize_complete]
  constructor
  · exact fun h=>⟨_,h⟩
  · rintro ⟨v,len,reg,full⟩
    have sideEq : side w.length=v := len ▸ TourSwitchWord.side_square v
    rw [sideEq]
    exact ⟨len,reg,full⟩

theorem solve_complete (w : Word) : (solve w).isSome=true ↔
    ∃v,w.length=v*v ∧ Regular (matrix v w) ∧ Hamiltonian (matrix v w) := solveWith_complete none w

theorem output_spec (w : Word) (out : List ℕ) (hit : solve w=some out) :
    ∃p : Equiv.Perm (Fin (side w.length)),out=List.ofFn (fun i=>(p i).val) ∧
      Cover (matrix (side w.length) w) p ∧ p.IsCycleOn Set.univ := by
  rw [solve,solveWith_eq] at hit
  exact atSize_witness none _ w out hit

theorem verified (w : Word) (out : List ℕ) (hit : solve w=some out) : verify w out=true := by
  rw [solve,solveWith_eq] at hit
  exact candidate_verified none w out hit

end PhysicalPnp.TourSwitchFrontier
