import PhysicalPnp.WiringSATTriplesRaw
import PhysicalPnp.ClauseLocalBlocksPack

/-! Construction work on the actual input, including parsing, dense packing,
row generation, and all directory comparisons. Units are list visits and
operations on indexed words. A printed tagged name consists of a fixed
number of tags and indices; an original numeric name uses at most the raw
word's bit length. This meter concerns constructing the numeric board. -/

namespace PhysicalPnp.WiringSATTriples.Work

open LocalReferenceSpin (Formula ClauseId Occ literalCount allOccurrences)
open SharingCircle (Triple)
open WiringResidue (Wiring move)
open ClauseEnergyPolynomial (Meter)
open private unique unique_value unique_work from PhysicalPnp.ClauseWalshTemplateCost

private def blocks (f : α→Meter (List β)) : List α→Meter (List β)
  | [] => ⟨[],1⟩
  | a::as =>
    let h := f a
    let t := blocks f as
    ⟨h.value++t.value,h.work+t.work+2*h.value.length+3⟩

private theorem blocks_value (f : α→Meter (List β)) (xs : List α) :
    (blocks f xs).value=xs.flatMap (fun a=>(f a).value) := by
  induction xs with | nil=>rfl | cons a xs ih=>simp [blocks,ih]

private theorem blocks_work (f : α→Meter (List β)) (xs : List α) (H : ℕ)
    (budget : ∀a∈xs,(f a).work+2*(f a).value.length+3≤H) :
    (blocks f xs).work≤1+xs.length*H := by
  induction xs with
  | nil=>simp [blocks]
  | cons a xs ih=>
    have one := budget a List.mem_cons_self
    have tail := ih (fun a h=>budget _ (List.mem_cons_of_mem _ h))
    simp only [blocks,List.length_cons,Nat.succ_mul]
    omega

private def stageRows (F : Formula n) (c : ClauseId F) : Meter (Wiring (Site F)) :=
  let k := F[c].length
  ⟨(List.finRange (k+1)).map (fun j=>stagePair F ⟨c,j⟩),16*(k+2)+3*c.val⟩

private def pinRows (F : Formula n) (c : ClauseId F) : Meter (Wiring (Site F)) :=
  ⟨pins F c,3*(c.val+F[c].length+1)+16⟩

/-- Both list indices in the literal lookup are charged, including repeated
access to the pair in the definition of the gate. -/
private def gatePacket (F : Formula n) (c : ClauseId F) (j : Fin F[c].length) :
    Meter (Wiring (Site F)) := ⟨gate F ⟨c,j⟩,8*(c.val+j.val+2)+24⟩

private def gateRows (F : Formula n) (c : ClauseId F) : Meter (Wiring (Site F)) :=
  let k := F[c].length
  let rows := blocks (gatePacket F c) (List.finRange k)
  ⟨rows.value,rows.work+3*c.val+7*k+6⟩

private def tagged (F : Formula n) : Meter (Wiring (Site F)) :=
  let ids := List.finRange F.length
  let ss := blocks (stageRows F) ids
  let ps := blocks (pinRows F) ids
  let gs := blocks (gateRows F) ids
  ⟨anchors F++(List.finRange n).map (dataPair F)++ss.value++ps.value++gs.value,
    5*(ss.work+ps.work+gs.work)+30*(n+F.length+10)⟩

private theorem tagged_value (F : Formula n) : (tagged F).value=compile F := by
  simp [tagged,compile,blocks_value,stageRows,pinRows,gateRows,gatePacket,stages,allOccurrences,
    List.map_flatMap,List.flatMap_assoc,List.flatMap_map,List.map_map,Function.comp_def]

private theorem row_size (F : Formula n) (c : ClauseId F) : F[c].length≤literalCount F :=
  List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem c.isLt))

private theorem tagged_work (F : Formula n) (d : ℕ) (names : n≤d) (clauses : F.length≤d)
    (lits : literalCount F≤d) : (tagged F).work≤1200*(d+1)^3 := by
  have stamp (c : ClauseId F) := (row_size F c).trans lits
  have ci (c : ClauseId F) : c.val≤d := c.isLt.le.trans clauses
  have stageBudget (c : ClauseId F) : (stageRows F c).work+2*(stageRows F c).value.length+3≤48*(d+1) := by
    simp only [stageRows,List.length_map,List.length_finRange]; have := stamp c; have := ci c; omega
  have pinBudget (c : ClauseId F) : (pinRows F c).work+2*(pinRows F c).value.length+3≤32*(d+1) := by
    change 3*(c.val+F[c].length+1)+16+2*2+3≤_; have := stamp c; have := ci c; omega
  have rowBudget (c : ClauseId F) : (gateRows F c).work+2*(gateRows F c).value.length+3≤80*(d+1)^2 := by
    have packet (j : Fin F[c].length) :
        (gatePacket F c j).work+2*(gatePacket F c j).value.length+3≤56*(d+1) := by
      change 8*(c.val+j.val+2)+24+2*3+3≤_; have := j.isLt.le.trans (stamp c); have := ci c; omega
    have bounds := blocks_work (gatePacket F c) (List.finRange _) _ (fun j _=>packet j)
    rw [List.length_finRange] at bounds
    have small := bounds.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (stamp c)) 1)
    simp only [gateRows,blocks_value,gatePacket,flat_length (fun j : Fin F[c].length=>gate F ⟨c,j⟩) 3
      (fun _=>rfl),List.length_finRange]
    nlinarith only [small,ci c,stamp c,Nat.zero_le d,Nat.zero_le (d*d)]
  have count_ : (List.finRange F.length).length≤d := by simpa only [List.length_finRange] using clauses
  have total (f : ClauseId F→Meter (Wiring (Site F))) (H : ℕ)
      (lim : ∀c,(f c).work+2*(f c).value.length+3≤H) :
      (blocks f (List.finRange F.length)).work≤1+d*H :=
    (blocks_work f _ H (fun c _=>lim c)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count_) 1)
  change 5*(_+_+_)+30*(n+F.length+10)≤_
  nlinarith only [total _ _ stageBudget,total _ _ pinBudget,total _ _ rowBudget,names,clauses,
    Nat.zero_le d,Nat.zero_le (d*d),Nat.zero_le (d*d*d)]

private def position [DecidableEq α] (v : α) : List α→Meter ℕ
  | []=>⟨0,1⟩
  | a::as=>if v=a then ⟨0,1⟩ else let t := position v as; ⟨t.value+1,t.work+2⟩

private theorem position_spec [DecidableEq α] (v : α) (ks : List α) :
    (position v ks).value=ks.idxOf v ∧ (position v ks).work≤2*ks.length+1 := by
  induction ks with
  | nil=>simp [position]
  | cons a ks ih=>
    by_cases eq : a=v
    · simp [position,List.idxOf_cons,eq]
    · simp [position,List.idxOf_cons,eq,Ne.symm eq,ih.1]; omega

private def addressRows [DecidableEq α] (ks : List α) : Wiring α→Meter (Wiring ℕ)
  | []=>⟨[],1⟩
  | t::ts=>
    let a := position t.a ks
    let b := position t.b ks
    let c := position t.c ks
    let rest := addressRows ks ts
    ⟨⟨a.value,b.value,c.value⟩::rest.value,rest.work+a.work+b.work+c.work+5⟩

private theorem address_value [DecidableEq α] (ks : List α) (ts : Wiring α) :
    (addressRows ks ts).value=ts.map (move ks.idxOf) := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>simp [addressRows,ih,(position_spec ..).1,move]

private theorem address_work [DecidableEq α] (ks : List α) (ts : Wiring α) :
    (addressRows ks ts).work≤1+ts.length*(6*ks.length+8) := by
  induction ts with
  | nil=>simp [addressRows]
  | cons t ts ih=>
    simp only [addressRows,List.length_cons]
    rw [Nat.add_mul,Nat.one_mul]
    have a := (position_spec t.a ks).2; have b := (position_spec t.b ks).2
    have c := (position_spec t.c ks).2
    omega

private def emit [DecidableEq α] (ts : Wiring α) : Meter (Wiring ℕ) :=
  let printed := ts.flatMap Triple.sites
  let keys := unique printed
  let result := addressRows keys.value ts
  ⟨result.value,8*(result.work+keys.work)+12*ts.length+3⟩

private theorem emit_value [DecidableEq α] (ts : Wiring α) : (emit ts).value=dense ts := by
  simp [emit,address_value,unique_value,dense,directory]

private theorem emit_work [DecidableEq α] (ts : Wiring α) : (emit ts).work≤300*(ts.length+1)^2 := by
  let ps := ts.flatMap Triple.sites
  have count_ : ps.length=ts.length*3 := flat_length _ 3 (fun _=>rfl) ts
  have pool := (List.dedup_sublist ps).length_le.trans count_.le
  have u := unique_work ps
  rw [count_] at u
  have a := (address_work ps.dedup ts).trans (Nat.add_le_add_left (Nat.mul_le_mul_left ts.length
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 pool) 8)) 1)
  change 8*((addressRows (unique ps).value ts).work+(unique ps).work)+12*ts.length+3≤_
  rw [unique_value]
  nlinarith only [u,a,Nat.zero_le ts.length,Nat.zero_le (ts.length*ts.length)]

private def readSource (w : Word) : Meter SpectralRawFormula.Packed :=
  let parsed := ClauseLocalBlocks.parsePacked w
  match parsed.value with
  | none=>⟨contradiction,parsed.work+2⟩
  | some p=>⟨clean p,parsed.work+3*p.formula.length+3⟩

private theorem read_value (w : Word) : (readSource w).value=source w := by
  cases h : SpectralRawFormula.parse w <;> simp [readSource,source,ClauseLocalBlocks.parsePacked_value,h]

private theorem read_work (w : Word) : (readSource w).work≤35*(w.length+1)^3+3*w.length+3 := by
  have bounds := ClauseLocalBlocks.parsePacked_work w
  cases h : SpectralRawFormula.parse w with
  | none=>simp only [readSource,ClauseLocalBlocks.parsePacked_value,h]; omega
  | some p=>
    have size := (SpectralRawFormula.parameter_bounds w p h).2.1
    simp only [readSource,ClauseLocalBlocks.parsePacked_value,h]; omega

/-- The numeric triples actually emitted, with all construction stages charged. -/
def measure (w : Word) : Meter (Wiring ℕ) :=
  let parsed := readSource w
  let rows := tagged parsed.value.formula
  let result := emit rows.value
  ⟨result.value,parsed.work+rows.work+result.work+4⟩

theorem value (w : Word) : (measure w).value=board w := by
  simp only [measure,emit_value,tagged_value,board]
  exact congrArg (fun p : SpectralRawFormula.Packed=>dense (compile p.formula)) (read_value w)

def budget (L : ℕ) := 35*(L+1)^3+3*L+3+1200*(L+3)^3+300*(19+2*L)^2+4

theorem bound (w : Word) : (measure w).work≤budget w.length := by
  have params : (source w).names.length≤w.length+2 ∧ (source w).formula.length≤w.length+2 ∧
      literalCount (source w).formula≤w.length+2 := by
    obtain h|h := source_cases w
    · rw [h]; change 1≤_ ∧ 2≤_ ∧ 2≤_; omega
    · obtain ⟨n,l⟩ := SpectralRawFormula.parse_budget w _ h
      unfold literalCount; omega
  have front := read_work w
  have tags := tagged_work (source w).formula _ params.1 params.2.1 params.2.2
  have size : (compile (source w).formula).length≤18+2*w.length := by
    simpa only [board,dense,List.length_map] using (raw_sizes w).1
  have out_ := (emit_work (compile (source w).formula)).trans (Nat.mul_le_mul_left 300
    (Nat.pow_le_pow_left (show (compile (source w).formula).length+1≤19+2*w.length by omega) 2))
  simp only [measure,tagged_value,budget]
  rw [congrArg (fun p : SpectralRawFormula.Packed=>(tagged p.formula).work) (read_value w),
    congrArg (fun p : SpectralRawFormula.Packed=>(emit (compile p.formula)).work) (read_value w)]
  rw [show w.length+2+1=w.length+3 by omega] at tags
  omega

end PhysicalPnp.WiringSATTriples.Work
