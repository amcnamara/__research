import PhysicalPnp.EqualityChainCutScan
import PhysicalPnp.WarmEqualityChain

/-! Deterministic coordinated flips for the published equality-chain
compiler. The compact output is its chain index and the instruction to
activate the all-true assignment. Its interpreter returns the full spin
mask on the original routed verifier. The first eight input bits decide
the promised family. Reading the following index gives a reusable mask
description without carrying the original formula as an external oracle. -/

namespace PhysicalPnp.EqualityChainCut
open LocalReferenceSpin (Formula)
open WarmEqualityChain (formula link)
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

theorem zero_violations (F : Formula d) (a : Fin d→Bool) :
    violations F a=0 ↔ F.eval a=true := by
  simp [violations,Std.Sat.CNF.eval,List.filter_eq_nil_iff,List.all_eq_true]

theorem chain_violations (n : ℕ) (b : Bool) :
    violations (formula n b) (fun _ => true) = if b then 0 else 1 := by
  have edges : violations (LocalCNF.each (fun i : Fin n => link i)) (fun _ => true) = 0 :=
    (zero_violations ..).mpr ((LocalCNF.eval_each ..).mpr (fun _ => (WarmEqualityChain.link_eval ..).mpr rfl))
  cases b <;> simpa [formula,violations,Std.Sat.CNF.Clause.eval] using edges

def plan (n : ℕ) := candidate (formula n true) (fun _ => true)

theorem plan_weight (n : ℕ) : IsingImprovement.weight (formula n true) (plan n) = -2 := by
  rw [plan,candidate_weight,chain_violations]
  decide

theorem paired_weight (n : ℕ) : IsingImprovement.weight (formula n false)
    (candidate (formula n false) (fun _ => true)) = 2 := by
  rw [candidate_weight,chain_violations]
  decide

theorem no_negative (n : ℕ) (mask : IsingTwoTrackVerifier.State (formula n false)) :
    0 ≤ IsingImprovement.weight (formula n false) mask := by
  by_contra! neg
  exact Bool.noConfusion ((WarmEqualityChain.eval_iff n false _).mp
    (IsingImprovement.modelOfCut _ mask neg).property).1

theorem chain_source (n : ℕ) (b : Bool) : let F := formula n b
    SignedCutQuotient.sourceWeight (IsingTwoTrackVerifier.source F) (SignedCutQuotientExamples.standbySource F)
      (sourceCandidate F (fun _ => true)) = if b then -1 else 1 := by
  dsimp only
  rw [source_weight,chain_violations]
  cases b <;> decide

def raw (n : ℕ) (b : Bool) := HistoryCNF.serialize (formula n b)

/-- The second unit's polarity occurs before its little-endian name digits. -/
def endpoint : Word → Bool
  | true::true::true::false::false::true::true::b::_ => b
  | _ => false

private theorem spelling (n : ℕ) (b : Bool) : ∃ tail,raw n b =
    true::true::true::false::false::true::true::b::(frame (fun v => [v]) n.bits ++ tail) := by
  refine ⟨false :: emitFormula ((LocalCNF.each (fun i : Fin n => link i)).relabel Fin.val),?_⟩
  simp [raw,HistoryCNF.serialize,formula,Std.Sat.CNF.relabel,Std.Sat.CNF.Clause.relabel,
    emitFormula,emitLiteral,frame,List.append_assoc]

theorem endpoint_raw (n : ℕ) (b : Bool) : endpoint (raw n b) = b := by
  obtain ⟨tail,h⟩ := spelling n b
  rw [h]
  rfl

theorem endpoint_decides (n : ℕ) (b : Bool) : endpoint (raw n b)=true ↔
    ∃ mask, IsingImprovement.weight (formula n b) mask < 0 := by
  rw [endpoint_raw]
  cases b
  · simp [not_lt.mpr (no_negative n _)]
  · exact ⟨fun _ => ⟨plan n,by rw [plan_weight]; decide⟩,fun _ => rfl⟩

/-- Consume a framed little-endian natural using one step per digit. -/
def digitsRead : Word → Option ℕ × ℕ
  | false::_ => (some 0,1)
  | true::b::rest =>
    let h := digitsRead rest
    (h.1.map (Nat.bit b),h.2+2)
  | xs => (none,xs.length)

theorem digit_result (bits tail : Word) : digitsRead (frame (fun b => [b]) bits ++ tail) =
    (some (bits.foldr Nat.bit 0),2*bits.length+1) := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [frame,List.cons_append,List.singleton_append,List.length_cons,List.foldr_cons]
    change ((digitsRead (frame (fun b => [b]) bs ++ tail)).1.map (Nat.bit b),
      (digitsRead (frame (fun b => [b]) bs ++ tail)).2+2) = _
    rw [ih]
    simp only [Option.map_some]
    congr 1

private theorem restore (n : ℕ) : n.bits.foldr Nat.bit 0=n := by
  induction n using Nat.binaryRec' with
  | z => simp
  | f b k hk ih => simp [Nat.bits_append_bit k b hk,ih]

/-- The returned index completely specifies the mask. On a rejected endpoint
the encoder stops before reading the remaining index bits. -/
def request : Word → Option ℕ × ℕ
  | true::true::true::false::false::true::true::true::rest =>
    let h := digitsRead rest
    (h.1,h.2+8)
  | _ => (none,8)

theorem request_raw (n : ℕ) (b : Bool) : request (raw n b) =
    if b then (some n,2*n.bits.length+9) else (none,8) := by
  obtain ⟨tail,h⟩ := spelling n b
  rw [h]
  cases b
  · simp [request]
  · change ((digitsRead (frame (fun v => [v]) n.bits ++ tail)).1,
      (digitsRead (frame (fun v => [v]) n.bits ++ tail)).2+8)=(some n,2*n.bits.length+9)
    rw [digit_result,restore]

theorem request_reads (n : ℕ) (b : Bool) : (request (raw n b)).2 ≤ (raw n b).length := by
  obtain ⟨tail,h⟩ := spelling n b
  have size (bits : Word) : (frame (fun b => [b]) bits).length=2*bits.length+1 := by
    induction bits with | nil => rfl | cons v vs ih => simp [frame,ih]; omega
  rw [request_raw,h]
  cases b
  · change 8≤_; simp only [List.length_cons,List.length_append,size]; omega
  · change 2*n.bits.length+9≤_; simp only [List.length_cons,List.length_append,size]; omega

def output (word : Word) : Option ((n : ℕ) × IsingTwoTrackVerifier.State (formula n true)) :=
  (request word).1.map (fun n => ⟨n,plan n⟩)

theorem output_yes (n : ℕ) : output (raw n true) = some ⟨n,plan n⟩ := by rw [output,request_raw]; rfl
theorem output_no (n : ℕ) : output (raw n false) = none := by rw [output,request_raw]; rfl

/-- A tiny satisfiable CNF on which both constant-assignment proposals fail. -/
def mixed : Formula 2 := [[(0,true)],[(1,false)]]

theorem misses_mixed : (∃ mask,IsingImprovement.weight mixed mask<0) ∧
    ∀ b, IsingImprovement.weight mixed (candidate mixed (fun _ => b))=2 := by
  constructor
  · exact (IsingImprovement.cuts_iff _).mpr ⟨fun i => i==0,by decide⟩
  · intro b
    rw [candidate_weight]
    cases b <;> decide

end PhysicalPnp.EqualityChainCut
