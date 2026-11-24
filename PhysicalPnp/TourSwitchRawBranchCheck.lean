import PhysicalPnp.TourSwitchRawBranch

/-! An independent verifier for an alleged successor list. It checks every
row for a legal outgoing edge, all pairs for injectivity, and the full
orbit from a starting vertex. It also validates the original input shape
and degree before accepting. -/
namespace PhysicalPnp.TourSwitchRawBranch
open TourSwitchParse TourSwitchWord
open TourSwitchMerge (Table Stores)

private def labels (n : ℕ) : List ℕ→Option (List (Fin n))
  | []=>some []
  | j::js=>if h:j<n then (labels n js).map (fun rest=>⟨j,h⟩::rest) else none

private theorem labels_map (xs : List (Fin n)) : labels n (xs.map Fin.val)=some xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [labels,x.isLt,ih]

private theorem labels_sound (out : List ℕ) (xs : List (Fin n)) (found : labels n out=some xs) :
    xs.map Fin.val=out := by
  induction out generalizing xs with
  | nil=>simpa [labels] using congrArg (Option.map (List.map Fin.val)) found.symm
  | cons j js ih=>
    by_cases bound : j<n
    · simp only [labels,dif_pos bound] at found
      obtain ⟨rest,h,rfl⟩:=Option.map_eq_some'.mp found
      simp [ih rest h]
    · simp [labels,bound] at found

def readTable (n : ℕ) (out : List ℕ) : Option (Table n) := do
  let xs←labels n out
  if h : xs.length=n then some ⟨xs.toArray,by simpa using h⟩ else none

private theorem destinations_eq (v : Table n) : destinations v=v.toList.map Fin.val := by
  apply List.ext_getElem
  · simp [destinations]
  · intros
    simp [destinations,Vector.get]

theorem readTable_iff (n : ℕ) (out : List ℕ) (v : Table n) :
    readTable n out=some v ↔ destinations v=out := by
  constructor
  · intro found
    obtain ⟨xs,h,eq⟩:=Option.bind_eq_some.mp found
    by_cases len : xs.length=n
    · simp only [dif_pos len,Option.some.injEq] at eq
      subst v
      simpa [destinations_eq] using labels_sound out xs h
    · simp [len] at eq
  · rintro rfl
    simp [readTable,destinations_eq,labels_map]

def fullTable (A : Matrix n) (v : Table n) : Bool :=
  let sites:=List.finRange n
  sites.all (fun i=>A i (v.get i)) &&
  sites.all (fun i=>sites.all (fun j=>decide (v.get i=v.get j → i=j))) &&
  (TourSwitchMerge.check v).value

theorem fullTable_iff (A : Matrix n) (v : Table n) : fullTable A v=true ↔
    ∃p : Perm n,Stores v p ∧ Cover A p ∧ p.IsCycleOn Set.univ := by
  simp only [fullTable,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨legal,inj⟩,tour⟩
    let p : Perm n := Equiv.ofBijective v.get ⟨fun i j=>inj i j,Finite.surjective_of_injective (fun {i j}=>inj i j)⟩
    have stored : Stores v p := fun _=>rfl
    exact ⟨p,stored,legal,(TourSwitchMerge.check_spec v p stored).1 tour⟩
  · rintro ⟨p,stored,legal,tour⟩
    exact ⟨⟨fun i=>stored i ▸ legal i,fun i j h=>p.injective ((stored i).symm.trans (h.trans (stored j)))⟩,
      (TourSwitchMerge.check_spec v p stored).2 tour⟩

def verify (bits : Word) (out : List ℕ) : Bool :=
  let n:=side bits.length
  let data:=bits.toArray
  let A:=bytes n data
  (data.size==n*n) && validate A (census A) && (readTable n out).any (fullTable A)

theorem verify_iff (bits : Word) (out : List ℕ) :
    verify bits out=true ↔ bits.length=(side bits.length)*(side bits.length) ∧
      Regular (matrix (side bits.length) bits) ∧
      ∃p : Perm (side bits.length),out=List.ofFn (fun i=>(p i).val) ∧
        Cover (matrix (side bits.length) bits) p ∧ p.IsCycleOn Set.univ := by
  let n:=side bits.length
  let A:=matrix n bits
  change (bits.toArray.size==n*n && validate A (census A) && (readTable n out).any (fullTable A))=true ↔ _
  have results (o : Option (Table n)) : o.any (fullTable A)=true ↔ ∃v,o=some v ∧ fullTable A v=true := by
    cases o <;> simp
  simp only [Bool.and_eq_true,beq_iff_eq,List.size_toArray,validate_iff,results]
  constructor
  · rintro ⟨⟨len,shape⟩,v,read,ok⟩
    obtain ⟨p,stored,legal,tour⟩:=(fullTable_iff A v).1 ok
    have names:=(readTable_iff n out v).1 read
    refine ⟨len,shape,p,names.symm.trans ?_,legal,tour⟩
    exact congrArg List.ofFn (funext fun i=>congrArg Fin.val (stored i))
  · rintro ⟨len,reg,p,names,legal,tour⟩
    let v:=TourSwitchMerge.initial p
    have stored:=TourSwitchMerge.initial_stores p
    have names' : destinations v=out :=
      (congrArg List.ofFn (funext fun i=>congrArg Fin.val (stored i))).trans names.symm
    exact ⟨⟨len,reg⟩,v,(readTable_iff n out v).2 names',(fullTable_iff A v).2 ⟨p,stored,legal,tour⟩⟩

theorem verifies_output (bits : Word) (out : List ℕ) (found : solve bits=some out) :
    verify bits out=true := by
  have yes : (typed bits).isSome=true := (solve_isSome bits) ▸ Option.isSome_iff_exists.mpr ⟨out,found⟩
  have h:=(atSize_complete _ bits).1 yes
  exact (verify_iff bits out).2 ⟨h.1,h.2.1,output_spec bits out found⟩

end PhysicalPnp.TourSwitchRawBranch
