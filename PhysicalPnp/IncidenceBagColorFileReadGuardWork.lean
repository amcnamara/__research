import PhysicalPnp.IncidenceBagColorFileReadGuard

/-! Original-word charges for recognition and its total-solver dispatcher.
The structural validator is polynomial on every candidate which passes the
length gate. Only an unsuccessful recognition invokes the general solver. -/
namespace PhysicalPnp.IncidenceBag.Color.FileRead.Guard

open Formula.Setup
open Work (Term Job)
open private attempt candidate from PhysicalPnp.IncidenceBagColorFileReadGuard
open private collect_size parsed_length inspect inspect_work from PhysicalPnp.IncidenceBagColorFileRead

/-- A legal recovered vector has length twice the base odd cycle's order. -/
def nodeCap (L : ℕ) := 31*L+7

def sizeCap (L : ℕ) :=
  let N:=nodeCap L
  L+(N+1)*N+N+N^2+2

theorem mounted_cap (x : Word) (k : ℕ) (f : Bits (Cycle.size k*2)) (room : Cycle.size k*2≤x.length) :
    let t:=term k f
    Work.nodes t≤nodeCap x.length ∧ slots t≤nodeCap x.length ∧
    footprint t≤(nodeCap x.length+1)*nodeCap x.length ∧
    nameBits (keys (slots t))≤(nodeCap x.length)^2 ∧
    extent x t (keys (slots t))≤sizeCap x.length := by
  let t:=term k f
  have nodes:Work.nodes t≤nodeCap x.length := (source_nodes k f).trans (by unfold nodeCap; omega)
  have num:slots t≤nodeCap x.length := (source_slots _).trans nodes
  have records:footprint t≤(nodeCap x.length+1)*nodeCap x.length :=
    (source_footprint t).trans (Nat.mul_le_mul (Nat.succ_le_succ nodes) nodes)
  have name:nameBits (keys (slots t))≤(nodeCap x.length)^2 := (key_bits _).trans (Nat.pow_le_pow_left num 2)
  refine ⟨nodes,num,records,name,?_⟩
  change extent x t (keys (slots t))≤sizeCap x.length
  simp only [extent,sizeCap,keys,List.size_toArray,List.length_range] at *
  omega

private theorem collected_room (x : Word) (bs : Word) (ok:(demand x).value=some bs) : bs.length≤x.length := by
  cases raw:HistoryCNF.parse x with
  | none=>rw [FileRead.malformed x raw] at ok; contradiction
  | some F=>
    simp only [demand,ClauseLocalBlocks.parseNames_value,raw,Option.some.injEq] at ok
    rw [←ok]; exact (collect_size F).trans (parsed_length x F raw)

private theorem pair_steps (bs : Word) : (decidePairs bs).work≤11*bs.length+3 := by
  have e:=inspect_work bs.toArray (bs.toArray.size/2)
  simp only [List.size_toArray] at e
  simp only [decidePairs,List.size_toArray]; omega

def attemptBudget (L : ℕ) := 100*(L+2)*(nodeCap L+1) + 4*(nodeCap L+L+1)+
  1024*(sizeCap L+2)^5+11*L+4

private theorem attempt_work (x bs : Word) (k : ℕ) (sz:Cycle.size k*2=bs.length) (small:bs.length≤x.length) :
    (attempt x bs k).work≤attemptBudget x.length := by
  let f:=asBits bs.toArray (Cycle.size k*2)
  let t:=term k f
  obtain ⟨nn,ss,_,_,extentSmall⟩:=mounted_cap x k f (sz.trans_le small)
  change Work.nodes t≤nodeCap x.length at nn
  change slots t≤nodeCap x.length at ss
  have check : (validate x t (keys (slots t))).work≤1024*(sizeCap x.length+2)^5 :=
    (validate_polynomial x t _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right extentSmall 2) 5))
  have body : 100*(bs.length+2)*(Work.nodes t+1) ≤ 100*(x.length+2)*(nodeCap x.length+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 100 (Nat.add_le_add_right small 2)) (Nat.succ_le_succ nn)
  have pair:=pair_steps bs
  let mounting:=100*(bs.length+2)*(Work.nodes t+1)+4*(slots t+bs.length+1)
  have amount : (attempt x bs k).work =
      (if (validate x t (keys (slots t))).value then
        mounting+(validate x t (keys (slots t))).work+(decidePairs bs).work+1
       else mounting+(validate x t (keys (slots t))).work+1) := by
    simp only [attempt,size_value,size_work]
    split <;> rfl
  rw [amount]
  dsimp only [mounting,attemptBudget]
  split <;> omega

/-- A degree-ten polynomial in the original file length, valid on every word.
No exponential table is built by recognition. -/
def budget (L : ℕ) := 18*(L+1)^4+10*(L+1)+attemptBudget L+3*L+9

theorem read_work (x : Word) : (read x).work≤budget x.length := by
  have d:=demand_work x
  cases raw:(demand x).value with
  | none=>simp only [read,raw,budget]; omega
  | some bs=>
    have small:=collected_room x bs raw
    by_cases size:Cycle.size (parameter bs.length)*2=bs.length
    · have search:=attempt_work x bs (parameter bs.length) size small
      simp only [read,raw,candidate,size,if_true,budget]; omega
    · simp only [read,raw,candidate,size,if_false,budget]; omega

theorem canonical_work (k : ℕ) (f : Bits (Cycle.size k*2)) :
    let x:=file (Twins.graph k) 2 f
    (solve x).work≤budget x.length+1 := by
  dsimp only
  rw [accepted_charge _ _ (read_file k f)]
  exact Nat.succ_le_succ (read_work _)

theorem total_work (x : Word) : (solve x).work≤budget x.length+1+
    (35*(x.length+1)^4+30*(x.length+1)+1024*(fallbackExtent x.length+2)^5+
    (3*x.length+1)*(1425*(x.length+2)^3*2^(4*(x.length+1)))+20) := by
  have g:=read_work x
  have e:=default_work x
  cases h:(read x).value <;> simp only [solve,h] <;> omega

end PhysicalPnp.IncidenceBag.Color.FileRead.Guard
