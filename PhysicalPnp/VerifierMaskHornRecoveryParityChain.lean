import PhysicalPnp.VerifierMaskHornRecoverySignStream
import PhysicalPnp.QuantumRawParityChain
import PhysicalPnp.VerifierMaskRigidityUnion

/-! A native certificate proposal for the signed parity chain. Its running
state stores the current path value and, while emitting the four occurrence
flags of an edge, the value at the next node. No file-specific controls are
supplied. -/
namespace PhysicalPnp.VerifierMaskHornRecovery.ParityChain

open Std.Sat (CNF)
open QuantumRawParity (Bits instantiate edges chain word Source)
open ClauseOverlapLadder (path total)
open SignStream (Trace truthTrace)

inductive Stage
  | first | left (p : Bool) | sign (p : Bool)
  | second (p next : Bool) | last (p next : Bool)
  deriving Fintype

def code : Mealy.Code Stage where
  first:=.first
  step
    | .first,_=>.left false
    | .left p,_=>.sign p
    | .sign p,s=>.second p (p ^^ s)
    | .second p z,_=>.last p z
    | .last _ z,_=>.left z
  emit
    | .first,_=>true
    | .left p,_=>p
    | .sign p,_=>!p
    | .second p _,_=>!p
    | .last p _,_=>p

def proposal := Mealy.output (SignStream.lift code)

theorem writes : MachineReduction.Writes proposal := Mealy.writes _

def nodes (x : Bits n) := path false (fun _=>false) x

private theorem pieces (x : Bits n) :
    chain x = [[(0,false)]] ++ (List.finRange n).flatMap (fun i=>instantiate x (edges i)) ++
      [[(Fin.last n,true)]] := by
  simp [QuantumRawParity.chain,QuantumRawParity.rows,instantiate,List.map_flatMap,Source.read,Function.comp_def]

private theorem ordered (C : Mealy.Code Q) (t : Fin n→BinarySATGrammar.Tape) (s : Fin (n+1)→Q)
    (moves : ∀i,Trace C (s i.castSucc) (t i) (s i.succ)) :
    Trace C (s 0) (List.ofFn t).flatten (s (Fin.last n)) := by
  induction n with
  | zero=>exact .nil _
  | succ n ih=>
    rw [List.ofFn_succ,List.flatten_cons]
    apply (moves 0).append
    exact ih (Fin.tail t) (Fin.tail s) (fun i=>moves i.succ)

private theorem edge_trace (x : Bits n) (v : Bits (n+1)) (i : Fin n)
    (link : v i.succ=(v i.castSucc ^^ x i)) :
    Trace code (.left (v i.castSucc)) (truthTrace (instantiate x (edges i)) v) (.left (v i.succ)) := by
  cases a : v i.castSucc <;> cases s : x i <;>
    simp [truthTrace,instantiate,edges,Source.read,link,a,s,Bool.xor] <;>
    exact .cons rfl (.cons rfl (.cons rfl (.cons rfl (.nil _))))

private theorem truth_append (F G : CNF (Fin n)) (v : Bits n) :
    truthTrace (F++G) v=truthTrace F v++truthTrace G v := List.flatMap_append ..

private theorem runs (x : Bits n) : Trace code .first (truthTrace (chain x) (nodes x))
    (.sign (nodes x (Fin.last n))) := by
  let v:=nodes x
  have one : Trace code .first (truthTrace [[(0,false)]] v) (.left (v 0)) := by
    simp [truthTrace,v,nodes,ClauseOverlapLadder.path_first]
    exact .cons rfl (.nil _)
  have last : Trace code (.left (v (Fin.last n))) (truthTrace [[(Fin.last n,true)]] v)
      (.sign (v (Fin.last n))) := by
    cases h : v (Fin.last n) <;> simp [truthTrace,h] <;> exact .cons rfl (.nil _)
  have mid := ordered code (fun i=>truthTrace (instantiate x (edges i)) v) (fun j=>.left (v j))
    (fun i=>edge_trace x v i (by simpa [v,nodes,ClauseOverlapLadder.next] using
      ClauseOverlapLadder.path_step false (fun _=>false) x i))
  have unwrap : truthTrace ((List.finRange n).flatMap (fun i=>instantiate x (edges i))) v =
      (List.ofFn (fun i=>truthTrace (instantiate x (edges i)) v)).flatten := by
    simp [truthTrace,List.flatMap_assoc,List.ofFn_eq_map,←List.flatMap_def,Function.comp_def]
  rw [pieces,truth_append,truth_append,unwrap]
  exact (one.append mid).append last

theorem wrote (x : Bits n) : proposal (word x)=VerifierMaskRigidity.fullMask (word x) (SignStream.onNat (nodes x)) :=
  SignStream.full_output code (chain x) (nodes x) _ (runs x)

private theorem model (x : Bits n) (yes : total x=true) : (chain x).eval (nodes x)=true := by
  apply (QuantumRawParity.chain_ok x _).2
  refine ⟨ClauseOverlapLadder.path_first ..,?_,fun i=>ClauseOverlapLadder.path_step ..⟩
  simp [nodes,ClauseOverlapLadder.path_last,ClauseOverlapLadder.total_false,ClauseOverlapLadder.next,yes]

private theorem native_model (x : Bits n) (yes : total x=true) :
    ((chain x).relabel Fin.val).eval (SignStream.onNat (nodes x))=true := by
  simpa [CNF.eval_relabel,Function.comp_def,SignStream.onNat] using model x yes

private theorem accepts_forces (x w : Word) (h : BinarySATVerifier.accepts x w=true) :
    HistoryCNF.binarySATLanguage x=true := (BinarySATGrammar.sat_iff x).2 ⟨w,(BinarySATMembership.accepts_iff x w).1 h⟩

theorem accepted (x : Bits n) :
    BinarySATVerifier.accepts (word x) (proposal (word x))=total x := by
  cases h : total x with
  | true=>
    rw [wrote]
    exact VerifierMaskRigidity.fullMask_accepts _ _ (HistoryCNF.parse_serialize _) _ (native_model x h)
  | false=>
    apply Bool.eq_false_iff.mpr
    intro any_
    have y:=accepts_forces _ _ any_
    simp [QuantumRawParity.decision,h] at y

end PhysicalPnp.VerifierMaskHornRecovery.ParityChain
