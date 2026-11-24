import PhysicalPnp.QuantumSearchDecisionRaw

/-! The public spelling exposes two literal polarity bits. Indexing starts at
zero. For every setting of the intervening input bits the optimal exact
classical decision tree reads two bits. Its address may depend on the length. -/
namespace PhysicalPnp.QuantumSearchDecisionBits
open QuantumCoolingPinned (Bits)
open QuantumSearchDecisionRaw (formula raw decision single_bit)
open Std.Sat (CNF)
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF
open private ending ending_size from PhysicalPnp.QuantumSearchDecisionRaw

private def tailRows (w : Bits n) : CNF ℕ := List.ofFn (fun i=>[(i.succ.val,w i)])

/-- The first polarity is the third bit. Everything after the first unit's
header depends only on the remaining logical values and the final polarity. -/
theorem front (w : Bits (n+1)) (b : Bool) : raw w b=
    [true,true,w 0,false,false]++emitFormula (tailRows (Fin.tail w)++[[(0,b)]]) := by
  rw [raw,HistoryCNF.serialize,formula,QuantumCoolingPinned.formula,ProductFieldCyclic.units,List.ofFn_succ]
  simp only [List.cons_append,CNF.relabel,List.map_cons,List.map_append,List.map_ofFn,Function.comp_def,
    CNF.Clause.relabel,List.map_nil,List.append_nil]
  change true::true::w 0::((frame (fun t=>[t]) (0:ℕ).bits++[false])++_) = _
  simp [frame,tailRows,Fin.tail,emitFormula]

theorem first_bit (w : Bits (n+1)) (b : Bool) : (raw w b)[2]?=some (w 0) := by rw [front]; rfl

theorem last_bit (w : Bits (n+1)) (b : Bool) : (raw w b)[(raw w b).length-4]?=some b := by
  obtain ⟨pre,same⟩ := single_bit w
  rw [same]
  have index : (pre++b::ending).length-4=pre.length := by simp [ending_size]
  rw [index,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem length_lower (w : Bits (n+1)) (b : Bool) : 9≤(raw w b).length := by
  rw [front]
  have tailLong (F : CNF ℕ) : 4≤(emitFormula (F++[[(0,b)]])).length := by
    induction F with
    | nil => simp [emitFormula,emitLiteral,frame]
    | cons c cs ih =>
      change 4≤(true::(frame emitLiteral c++emitFormula (cs++[[(0,b)] ]))).length
      simp only [List.length_cons,List.length_append]; omega
  simpa using tailLong (tailRows (Fin.tail w))

def address (L : ℕ) (port : Bool) : ℕ := if port then L-4 else 2

def ports (L : ℕ) (large : 9≤L) : Bool ↪ Fin L :=
  ⟨fun b=>⟨address L b,by cases b <;> simp [address] <;> omega⟩,
   by intro a b same; have h := congrArg Fin.val same; cases a <;> cases b <;> simp_all [address] <;> omega⟩

theorem reads (w : Bits (n+1)) (b port : Bool) :
    (raw w b).get (ports _ (length_lower w b) port)=if port then b else w 0 := by
  cases port
  · exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (first_bit w b))
  · exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (last_bit w b))

def ordinary (s : Word) := s[2]?==s[s.length-4]?

theorem two_reads (w : Bits (n+1)) (b : Bool) : ordinary (raw w b)=HistoryCNF.binarySATLanguage (raw w b) := by
  apply Bool.eq_iff_iff.mpr
  rw [ordinary,first_bit,last_bit,decision]
  simp

private def input (tail : Bits n) (a : Bool) : Bits (n+1) := Fin.cons a tail

private theorem change_first (tail : Bits n) (b : Bool) (q : ℕ) (off : q≠2) :
    (raw (input tail false) b)[q]?=(raw (input tail true) b)[q]? := by
  rw [front,front]
  cases q with
  | zero => rfl
  | succ q =>
    cases q with
    | zero => rfl
    | succ q =>
      cases q with
      | zero => contradiction
      | succ q => rfl

private theorem common_length (tail : Bits n) (a b : Bool) :
    (raw (input tail a) b).length=(raw (input tail false) false).length := by
  rw [QuantumSearchDecisionRaw.same_length (input tail a) b false,front,front]
  rfl

/-- The reader may choose any address from the public length, including an
out-of-range one, and compute any function of its answer and the length. -/
theorem one_insufficient (tail : Bits n) (select : ℕ→ℕ) (post : ℕ→Option Bool→Bool) :
    ¬∀a b : Bool,let s := raw (Fin.cons (α:=fun _ : Fin (n+1)=>Bool) a tail) b
      post s.length s[select s.length]?=HistoryCNF.binarySATLanguage s := by
  intro correct
  let L := (raw (input tail false) false).length
  have law (a b : Bool) : post L (raw (input tail a) b)[select L]?=(a==b) := by
    have h := correct a b
    change post (raw (input tail a) b).length (raw (input tail a) b)[select (raw (input tail a) b).length]? = _ at h
    rw [common_length tail a b] at h
    have verdict : HistoryCNF.binarySATLanguage (raw (input tail a) b)=(a==b) :=
      Bool.eq_iff_iff.mpr ((decision ..).trans beq_iff_eq.symm)
    exact h.trans verdict
  by_cases atFirst : select L=2
  · have yes := law false false
    have no := law false true
    rw [atFirst,first_bit] at yes no
    simp [input] at yes no
    exact Bool.noConfusion (yes.symm.trans no)
  · have yes := law false false
    have no := law true false
    rw [change_first tail false _ atFirst] at yes
    exact Bool.noConfusion (yes.symm.trans no)

end PhysicalPnp.QuantumSearchDecisionBits
