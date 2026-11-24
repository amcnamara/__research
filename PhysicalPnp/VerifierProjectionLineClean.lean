import PhysicalPnp.VerifierProjectionLineFiber
import PhysicalPnp.VerifierProjectionLineResources

/-! A Bennett compute–copy–uncompute schedule on the finite line. The
record is one initially chosen bit at the origin. Each instruction and
each of its inverses is a unit nearest-neighbor permutation. Every other
input and working cell returns exactly to its initial state. -/
namespace PhysicalPnp.VerifierProjectionLine.Clean

open ReversibleLine
open BinarySATMembership (verifier)
open private zip paired wall from PhysicalPnp.VerifierProjectionLine

attribute [local irreducible] BinarySATMembership.verifier

private def carry (g : Gate A) : Gate (A×Bool) :=
  let e:=Equiv.prodProdProdComm A Bool A Bool
  ⟨g.pos,e.trans ((g.table.prodCongr (Equiv.refl _)).trans e.symm)⟩

private def join (x : Tape A) (b : Tape Bool) : Tape (A×Bool) := fun j=>(x j,b j)

private theorem carry_step (g : Gate A) (x : Tape A) (b : Tape Bool) :
    (carry g).perm (join x b)=join (g.perm x) b := by
  funext k
  by_cases hi : k=g.pos <;> by_cases hj : k=g.pos+1 <;>
    simp_all [carry,join,Gate.perm,pairPerm,putPair,Equiv.prodProdProdComm]

private theorem carry_run (cs : List (Gate A)) (x : Tape A) (b : Tape Bool) :
    run (cs.map carry) (join x b)=join (run cs x) b := by
  induction cs generalizing x with
  | nil => rfl
  | cons g gs ih => simp [carry_step,ih]

private def backward (g : Gate A) : Gate A := ⟨g.pos,g.table.symm⟩

private theorem reverse_step (g : Gate A) (x : Tape A) : (backward g).perm (g.perm x)=x :=
  (g.perm).symm_apply_apply _

private theorem reverse_run (cs : List (Gate A)) (x : Tape A) :
    run (cs.reverse.map backward) (run cs x)=x := by
  induction cs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons,List.map_append,List.map_singleton,run_append,run_cons,run_single,run_nil,ih,reverse_step]

private def copyOp (read : A→Bool) : Equiv.Perm ((A×Bool)×(A×Bool)) where
  toFun p:=((p.1.1,p.1.2 ^^ read p.1.1),p.2)
  invFun p:=((p.1.1,p.1.2 ^^ read p.1.1),p.2)
  left_inv p:=by rcases p with ⟨⟨a,b⟩,s⟩; change ((a,(b ^^ read a) ^^ read a),s)=_; simp [Bool.xor_assoc]
  right_inv p:=by rcases p with ⟨⟨a,b⟩,s⟩; change ((a,(b ^^ read a) ^^ read a),s)=_; simp [Bool.xor_assoc]

private def copyGate (read : A→Bool) : Gate (A×Bool) := ⟨0,copyOp read⟩

private theorem copy_run (read : A→Bool) (x : Tape A) (b : Tape Bool) :
    (copyGate read).perm (join x b)=join x (Function.update b 0 (b 0 ^^ read (x 0))) := by
  funext k
  by_cases origin : k=0 <;> by_cases next : k=1 <;>
    simp_all [Gate.perm,pairPerm,putPair,copyGate,copyOp,join,Function.update_apply]

def schedule (cs : List (Gate A)) (read : A→Bool) : List (Gate (A×Bool)) :=
  cs.map carry ++ [copyGate read] ++ (cs.reverse.map backward).map carry

theorem effect (cs : List (Gate A)) (read : A→Bool) (x : Tape A) (b : Tape Bool) :
    run (schedule cs read) (join x b)=join x (Function.update b 0 (b 0 ^^ read (run cs x 0))) := by
  simp only [schedule,run_append,run_single,carry_run,copy_run,reverse_run]

theorem cost (cs : List (Gate A)) (read : A→Bool) : (schedule cs read).length=2*cs.length+1 := by
  simp [schedule]; omega

theorem fits (cs : List (Gate A)) (read : A→Bool) (fit : Fits N cs) (enough : 1<N) : Fits N (schedule cs read) := by
  simp only [schedule,fits_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro g hg
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hg
    exact fit s mem
  · simpa [Fits,copyGate] using enough
  · intro g hg
    obtain ⟨s,outer,rfl⟩ := List.mem_map.mp hg
    obtain ⟨e,inner,rfl⟩ := List.mem_map.mp outer
    exact fit e (List.mem_reverse.mp inner)

noncomputable def gates (n : ℕ) := schedule (VerifierProjectionLine.gates n) (port verifier)

theorem resources (n : ℕ) : Fits (slots n) (gates n) ∧ (gates n).length=2*(instructions n).length+1 := by
  refine ⟨fits _ _ (VerifierProjectionLine.resources n).1 (by unfold slots space firstFresh; omega),?_⟩
  rw [gates,cost,(VerifierProjectionLine.resources n).2.2]

abbrev State (n : ℕ) := Fin (slots n)→(Alphabet×Bool)
noncomputable def evolution (n : ℕ) : Equiv.Perm (State n) := finitePerm _ _ (resources n).1

private def record (b : Bool) : Tape Bool := fun j=>if j=0 then b else false

noncomputable def prepared (x w : Word) (b : Bool) : State x.length :=
  fun i=>(initial x w i,record b i.val)

private theorem record_update (b q : Bool) : Function.update (record b) 0 ((record b) 0 ^^ q)=record (b ^^ q) := by
  funext j
  by_cases h : j=0 <;> simp [record,Function.update_apply,h]

private theorem wire (x w : Word) :
    read x w=port verifier (run (VerifierProjectionLine.gates x.length)
      (zip (wall x) (paired verifier.device x w)) 0) :=
  congrArg (port verifier) (congrFun (finite_eq _ _ (VerifierProjectionLine.resources x.length).1
    (zip (wall x) (paired verifier.device x w))) (origin x.length))

/-- The reversible action on every prepared port bit. This is an equality
of all physical cells, including the verifier history and both input tracks. -/
theorem clean (x w : Word) (b : Bool) :
    evolution x.length (prepared x w b)=prepared x w (b ^^ read x w) := by
  let source:=zip (wall x) (paired verifier.device x w)
  have eq:=finite_eq _ _ (resources x.length).1 (join source (record b))
  have result : run (gates x.length) (join source (record b))=join source (record (b ^^ read x w)) := by
    rw [gates,effect,record_update,wire]
  refine eq.trans ?_
  rw [result]
  rfl

theorem verdict (x w : Word) (short : w.length≤x.length) :
    evolution x.length (prepared x w false)=prepared x w (BinarySATVerifier.accepts x w) := by
  rw [clean,Bool.false_xor,read_eq x w short]

/-- An external observer reads the stationary public key and the one
copied result at the origin. The private tape is outside this readout. -/
noncomputable def observation {n : ℕ} (s : State n) : Word×Bool :=
  (key (fun i=>(s i).1),(s (origin n)).2)

private theorem initial_key (x w : Word) : key (initial x w)=x := by
  refine Eq.trans ?_ (key_final x w)
  unfold key
  apply congrArg List.ofFn
  funext j
  rw [public_unchanged]
  rfl

private theorem prepared_observation (x w : Word) (b : Bool) : observation (prepared x w b)=(x,b) :=
  Prod.ext (initial_key x w) (by change record b 0=b; simp [record])

theorem observed (x w : Word) (b : Bool) :
    observation (evolution x.length (prepared x w b))=(x,b ^^ read x w) :=
  (congrArg observation (clean x w b)).trans (prepared_observation x w _)

end PhysicalPnp.VerifierProjectionLine.Clean
