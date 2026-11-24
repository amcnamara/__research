import PhysicalPnp.VerifierMaskRigidity

/-! The actual accepting masks form a union over satisfying assignments.
Intersections may be nonempty because a selection can omit true literals.
The full marks distinguish assignments on the occurring names. -/
namespace PhysicalPnp.VerifierMaskRigidity

open Std.Sat BinarySATGrammar
open BinarySATRaw (value meaning)
open VerifierMaskSlots (candidates mem_iff)
open private erase input_formula chosen choices agreement chosen_iff marked_formula eval_raw from PhysicalPnp.BinarySATGrammar
open private notes from PhysicalPnp.VerifierMaskRigidityMarks

private theorem recover_flags (M : MarkedFormula) : ∃f : Flags (erase M), marked (erase M) f=M := by
  let row (j : Fin (erase M).length) : Fin M.length := ⟨j.val,by simpa [erase] using j.isLt⟩
  let col (j : Fin (erase M).length) (i : Fin ((erase M).get j).length) : Fin (M.get (row j)).length :=
    ⟨i.val,by simpa [erase,row] using i.isLt⟩
  let f : Flags (erase M) := fun j i=>((M.get (row j)).get (col j i)).2
  refine ⟨f,?_⟩
  apply List.ext_getElem
  · simp [marked,erase]
  · intro j hj hm
    simp only [marked,List.getElem_ofFn,notes]
    apply List.ext_getElem <;> simp [erase,f,row,col]

private theorem supported_of_marked (R : BinarySATRaw.Formula) (f : Flags R)
    (cov : Covered (marked R f)) (same : Consistent (choices (marked R f))) :
    ∃a,Supported R a f := by
  obtain ⟨a,h⟩:=(agreement _).mp same
  have rows (j : Fin R.length) : notes (R.get j) (f j)∈marked R f :=
    List.mem_ofFn.mpr ⟨j,rfl⟩
  refine ⟨a,fun j=>?_,fun j i bit=>?_⟩
  · obtain ⟨l,hl,yes⟩:=List.any_eq_true.mp (cov _ (rows j))
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hl
    exact ⟨i,yes⟩
  · exact beq_iff_eq.mpr ((chosen_iff _ _).mp h _ (rows j) _ (List.mem_ofFn.mpr ⟨i,rfl⟩) bit)

theorem supported_model (R : BinarySATRaw.Formula) (a : ℕ→Bool) (f : Flags R) (good : Supported R a f) :
    (meaning R).eval a=true := by
  apply (eval_raw R a).mpr
  intro c hc
  obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hc
  obtain ⟨i,yes⟩:=good.1 j
  exact ⟨_,List.get_mem _ i,beq_iff_eq.mp (good.2 j i yes)⟩

theorem accepts_iff_fixed (R : BinarySATRaw.Formula) (w : Word) :
    BinarySATVerifier.accepts (BinarySATRaw.code R) w=true ↔
      ∃a,(meaning R).eval a=true ∧ w∈fixedMasks R a := by
  refine ⟨fun hit=>?_,fun ⟨a,_,mem⟩=>fixed_accepted R a w mem⟩
  obtain ⟨len,valid_,consistent⟩:=(BinarySATMembership.accepts_iff _ _).mp hit
  let T:=(BinarySATRaw.code R).zip w
  obtain ⟨M,tape,cov⟩:=(run_iff T).mp (of_decide_eq_true valid_)
  have bytes : T.map Prod.fst=BinarySATRaw.code R := List.map_fst_zip len.ge
  have flags : T.map Prod.snd=w := List.map_snd_zip len.le
  have same : Consistent (chosen T) := by simpa only [chosen,bytes,flags] using consistent
  rw [tape,marked_formula] at same
  rw [tape,input_formula] at bytes
  have orig : erase M=R := Option.some.inj (by simpa using congrArg spelling bytes)
  subst R
  obtain ⟨f,rebuild⟩:=recover_flags M
  obtain ⟨a,supported⟩:=supported_of_marked (erase M) f (by rw [rebuild]; exact cov) (by rw [rebuild]; exact same)
  refine ⟨a,supported_model _ _ _ supported,(mem_fixed _ _ _).mpr ⟨f,supported,?_⟩⟩
  simpa only [mask,rebuild,←tape] using flags

private theorem fixed_singleton (R : BinarySATRaw.Formula) (a : ℕ→Bool) (sat : (meaning R).eval a=true)
    (once : ∀c∈meaning R,c.countP (truth a)=1) :
    fixedMasks R a={fullMask (BinarySATRaw.code R) a} := by
  have n := fixed_count R a
  have prod_ (cs : CNF ℕ) (h : ∀ c∈cs,c.countP (truth a)=1) :
      (cs.map (fun c=>2^c.countP (truth a)-1)).prod=1 := by
    induction cs with
    | nil=>rfl
    | cons c cs ih=>
      simp [h c (by simp),ih (fun v hv=>h v (by simp [hv]))]
  rw [prod_ _ once] at n
  have mem : fullMask (BinarySATRaw.code R) a∈fixedMasks R a := by
    exact (mem_fixed _ _ _).mpr ⟨_,full_supported R a sat,(fullMask_code _ _).symm⟩
  obtain ⟨z,eq⟩:=Finset.card_eq_one.mp n
  rw [eq,Finset.mem_singleton] at mem
  rw [eq,mem]

/-- A singleton is equivalent to exactly one model on the occurring names
and exactly one true occurrence in every clause of this model. -/
theorem singleton_iff (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F) :
    Nat.card (VerifierProjectionLine.Fiber x true)=1 ↔
      ∃a,F.eval a=true ∧ (∀c∈F,c.countP (fun l=>a l.1 == l.2)=1) ∧
        ∀b,F.eval b=true → ∀i∈SpectralRawFormula.names F,a i=b i := by
  constructor
  · intro one
    obtain ⟨⟨a,sat⟩,once,agree_⟩:=singleton x F parsed one
    exact ⟨a,sat,once a sat,fun b hb=>agree_ a b sat hb⟩
  · obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff _ _).mp parsed
    rintro ⟨a,sat,once,agree_⟩
    let x:=BinarySATRaw.code R
    let witness:=fullMask x a
    have fullEquiv (b : ℕ→Bool) (hb : (meaning R).eval b=true) : full R a=full R b :=
      (full_ext R a b).mpr (agree_ b hb)
    have rowEq (b : ℕ→Bool) (hb : (meaning R).eval b=true) (c : CNF.Clause ℕ) (hc : c∈meaning R) :
        c.countP (truth b)=1 := by
      have sameRules : c.countP (truth b)=c.countP (truth a) := by
        apply List.countP_congr
        intro l hl
        rw [truth,truth,agree_ b hb l.1 (SpectralRawFormula.member _ _ _ hc hl)]
      exact sameRules.trans (once c hc)
    have all : (candidates x).toFinset={witness} := by
      ext w
      rw [List.mem_toFinset,mem_iff,Finset.mem_singleton]
      constructor
      · intro hit
        obtain ⟨b,hb,hw⟩:=(accepts_iff_fixed R w).mp hit
        rw [fixed_singleton R b hb (rowEq b hb),Finset.mem_singleton,fullMask_code] at hw
        exact (hw.trans (congrArg (mask R) (fullEquiv b hb).symm)).trans (fullMask_code R a).symm
      · rintro rfl
        exact fullMask_accepts _ _ parsed _ sat
    rw [VerifierMaskEntropy.card_fiber,←List.toFinset_card_of_nodup (VerifierMaskSlots.candidates_nodup _),all,
      Finset.card_singleton]

end PhysicalPnp.VerifierMaskRigidity
