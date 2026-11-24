import PhysicalPnp.VerifierMaskHornRecoveryParityChain

/-! Count physical masks, which may in general outnumber satisfying models.
Here every satisfying model has exactly one true occurrence in each clause. -/
namespace PhysicalPnp.VerifierMaskHornRecovery.ParityChain
open Std.Sat (CNF)
open QuantumRawParity (Bits instantiate edges chain word Source)
open ClauseOverlapLadder (total)
open private pieces native_model accepts_forces from PhysicalPnp.VerifierMaskHornRecoveryParityChain

private theorem in_range (F : CNF (Fin n)) (k : ℕ) (h : k∈SpectralRawFormula.names (F.relabel Fin.val)) :
    ∃j : Fin n,j.val=k := by
  obtain ⟨c,hc,here⟩:=List.mem_flatMap.mp (List.mem_dedup.mp h)
  obtain ⟨row,_,rfl⟩:=List.mem_map.mp hc
  obtain ⟨l,hl,rfl⟩:=List.mem_map.mp here
  obtain ⟨p,_,rfl⟩:=List.mem_map.mp hl
  exact ⟨p.1,rfl⟩

private theorem once (x : Bits n) (v : Bits (n+1)) (model : (chain x).eval v=true) :
    ∀ c∈chain x, c.countP (fun l=>v l.1 == l.2)=1 := by
  obtain ⟨start,finish,links⟩:=(QuantumRawParity.chain_ok x v).1 model
  intro c member
  rw [pieces] at member
  simp only [List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_finRange,true_and] at member
  rcases member with (rfl|⟨i,hit⟩)|rfl
  · simp [start]
  · simp [instantiate,edges,Source.read] at hit
    rcases hit with rfl|rfl <;>
      cases a : v i.castSucc <;> cases b : x i <;> simp [links,ClauseOverlapLadder.next,a,b]
  · simp [finish]

private theorem one_fiber (x : Bits n) (yes : total x=true) : Nat.card (VerifierProjectionLine.Fiber (word x) true)=1 := by
  apply (VerifierMaskRigidity.singleton_iff _ _ (HistoryCNF.parse_serialize _)).mpr
  refine ⟨SignStream.onNat (nodes x),native_model x yes,?_,?_⟩
  · intro c hc
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hc
    rw [CNF.Clause.relabel,List.countP_map]
    simpa [Function.comp_def,SignStream.onNat] using once x (nodes x) ((by
      simpa [CNF.eval_relabel,Function.comp_def,SignStream.onNat] using native_model x yes)) r hr
  · intro b hb j hj
    obtain ⟨i,rfl⟩:=in_range _ _ hj
    have ok : (chain x).eval (b ∘ Fin.val)=true := by simpa [CNF.eval_relabel] using hb
    obtain ⟨first,_,steps⟩:=(QuantumRawParity.chain_ok x _).1 ok
    have forced:=ClauseOverlapLadder.path_unique (fun _=>false) x (b ∘ Fin.val) steps
    rw [first] at forced
    simpa [nodes,Function.comp_def,SignStream.onNat] using (congrFun forced i).symm

/-- The actual unobserved-mask fiber of the verifier is a singleton precisely
on odd programs, and is empty on even ones, including the zero-edge chain. -/
theorem fiber (x : Bits n) :
    Nat.card (VerifierProjectionLine.Fiber (word x) true)=(if total x then 1 else 0) := by
  cases h : total x with
  | true=>simpa using one_fiber x h
  | false=>
    rw [VerifierMaskEntropy.card_fiber]
    change (VerifierMaskSlots.candidates (word x)).length=0
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    have hit:=accepts_forces _ w ((VerifierMaskSlots.mem_iff _ _).1 hw)
    rw [QuantumRawParity.decision,h] at hit
    contradiction

/-- One fixed native output machine produces a passing certificate on every
member with a nonempty fiber, and halts in the same time on nonmembers. -/
theorem control (x : Bits n) :
    let raw:=word x
    let C:=SignStream.lift code
    let M:=Mealy.machine C
    let done:=M.run (M.initial raw []) (2*raw.length+3)
    done.control=.halt true ∧ MachineReduction.Fresh M (Mealy.display C) (proposal raw) done ∧
      BinarySATVerifier.accepts raw (proposal raw)=HistoryCNF.binarySATLanguage raw ∧
      Nat.card (VerifierProjectionLine.Fiber raw true)=(if HistoryCNF.binarySATLanguage raw then 1 else 0) := by
  obtain ⟨finished,fresh⟩:=Mealy.native (SignStream.lift code) (word x)
  exact ⟨finished,fresh,(accepted x).trans (QuantumRawParity.decision x).symm,by
    rw [QuantumRawParity.decision,fiber]⟩

end PhysicalPnp.VerifierMaskHornRecovery.ParityChain
