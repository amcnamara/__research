import PhysicalPnp.ClauseMatchedPairsSyndromeCore
import PhysicalPnp.ClauseMatchedPairsRaw

/-! Building the ternary syndrome instance on actual CNFs. Each pair
has an off, left and right choice. A single free bit has zero as its right
column, so distinct choice tapes can encode the same installation. -/
namespace PhysicalPnp.ClauseMatchedPairs.Syndrome

open Std.Sat
open ClauseSyndrome (Choice Signal Cell outputs)
open LocalReferenceSpin (Formula Occ Acc literalCount)
open private sum_clause_lengths from PhysicalPnp.LocalReferenceSpin

abbrev Group (F : Formula n) := (Fin n ⊕ LocalReferenceSpin.Acc F) ⊕ Sensor F

def owner (F : Formula n) : Site F→Group F
  | .inl i => .inl (.inl i)
  | .inr (.inl a) => .inl (.inr a)
  | .inr (.inr (s,_)) => .inr s

def addresses (F : Formula n) : Group F→Address (Site F)
  | .inl (.inl i)=>⟨data F i,none⟩
  | .inl (.inr a)=>⟨acc F a.1 a.2,none⟩
  | .inr s=>⟨port F s false,some (port F s true)⟩

theorem at_owner (F : Formula n) (g : Group F) (k : Choice) (v : Site F)
    (pos : (addresses F g).pick k=some v) : owner F v=g := by
  rcases g with (i|a)|s <;> cases k <;> simp [addresses,Address.pick] at pos <;> subst v <;> rfl

def groups (F : Formula n) := ((directory F).map (owner F)).dedup

theorem listed_group (F : Formula n) (g : Group F) : g∈groups F := by
  apply List.mem_dedup.mpr
  refine List.mem_map.mpr ⟨(addresses F g).first,listed ..,?_⟩
  rcases g with (i|a)|s <;> rfl

def legalState (F : Formula n) (q : Group F→Choice) := state (owner F) (addresses F) q

private theorem safe_iff (F : Formula n) (x : Site F→Bool) :
    (∀e∈(compile F).sensors,safe (x e.1) (x e.2)) ↔
      ∀s : Sensor F,safe (x (port F s false)) (x (port F s true)) := by
  simp only [compile,List.forall_mem_flatMap,mem_occurrence,true_implies,List.forall_mem_cons,
    List.not_mem_nil,false_implies,forall_const,and_true,pair]
  constructor
  · rintro h ⟨g,k⟩; cases k; exact (h g).1; exact (h g).2.1
  · intro h g; exact ⟨h (g,false),h (g,true),fun _=>trivial⟩

theorem legal_sensors (F : Formula n) (q : Group F→Choice) :
    ∀e∈(compile F).sensors,safe (legalState F q e.1) (legalState F q e.2) := by
  apply (safe_iff ..).mpr; intro s
  cases h:q (.inr s) <;> simp [legalState,state,owner,addresses,port,Address.pick,h,safe]

private def pairChoice (a b : Bool) : Choice :=
  if a then .left else if b then .right else .off

private theorem pairChoice_bits (a b : Bool) (h : safe a b) :
    decide (pairChoice a b=.left)=a ∧ decide (pairChoice a b=.right)=b := by
  cases a <;> cases b <;> simp_all [safe,pairChoice]

private theorem left_bit (F : Formula n) (q : Group F→Choice) (s : Sensor F) :
    legalState F q (port F s false)=decide (q (.inr s)=.left) := by
  cases h:q (.inr s) <;> simp [legalState,state,owner,addresses,port,Address.pick,h]

private theorem right_bit (F : Formula n) (q : Group F→Choice) (s : Sensor F) :
    legalState F q (port F s true)=decide (q (.inr s)=.right) := by
  cases h:q (.inr s) <;> simp [legalState,state,owner,addresses,port,Address.pick,h]

def choose (F : Formula n) (x : Site F→Bool) : Group F→Choice
  | .inl (.inl i)=>if x (data F i) then .left else .off
  | .inl (.inr a)=>if x (acc F a.1 a.2) then .left else .off
  | .inr s=>pairChoice (x (port F s false)) (x (port F s true))

theorem encode_state (F : Formula n) (x : Site F→Bool)
    (legal : ∀e∈(compile F).sensors,safe (x e.1) (x e.2)) : legalState F (choose F x)=x := by
  funext v
  rcases v with i | (a|⟨s,d⟩)
  · change decide ((addresses F (.inl (.inl i))).pick (choose F x (.inl (.inl i)))=some (data F i))=x (data F i)
    cases h:x (data F i) <;> simp [choose,addresses,Address.pick,h]
  · change decide ((addresses F (.inl (.inr a))).pick (choose F x (.inl (.inr a)))=some (acc F a.1 a.2))=x (acc F a.1 a.2)
    cases h:x (acc F a.1 a.2) <;> simp [choose,addresses,Address.pick,h]
  · change legalState F (choose F x) (port F s d)=x (port F s d)
    have bits := pairChoice_bits _ _ ((safe_iff ..).mp legal s)
    cases d
    · rw [left_bit]; exact bits.1
    · rw [right_bit]; exact bits.2

def physicalTarget (F : Formula n) := target (compile F).equations

def physicalCells (F : Formula n) : List (Cell (compile F).equations.length) :=
  (groups F).map (fun g=>cell (compile F).equations (addresses F g))

theorem board_iff (F : Formula n) : physicalTarget F∈outputs (physicalCells F) ↔
    ∃x,(compile F).check x=true := by
  unfold physicalTarget physicalCells
  rw [decoded _ (owner F) (addresses F) (at_owner F) (groups F) (List.nodup_dedup _) (fun v=>listed_group ..)]
  constructor
  · rintro ⟨q,eq⟩
    exact ⟨legalState F q,(Board.check_iff ..).mpr ⟨(measured ..).mp eq,legal_sensors F q⟩⟩
  · rintro ⟨x,ok⟩
    have sat:=(Board.check_iff ..).mp ok
    refine ⟨choose F x,?_⟩
    change measure _ (legalState F (choose F x))=_
    rw [encode_state F x sat.2]; exact (measured ..).mpr sat.1

theorem target_iff (F : Formula n) : physicalTarget F∈outputs (physicalCells F) ↔ ∃x,F.eval x=true :=
  (board_iff F).trans (feasible F)

theorem cells_count (F : Formula n) : (physicalCells F).length=n+F.length+3*literalCount F := by
  have whole : (groups F).toFinset=Finset.univ := Finset.eq_univ_of_forall fun g=>List.mem_toFinset.mpr (listed_group F g)
  rw [physicalCells,List.length_map,←List.toFinset_card_of_nodup (show (groups F).Nodup from List.nodup_dedup _),whole,Finset.card_univ]
  have gs : Fintype.card (Occ F)=literalCount F := by
    simp only [Occ,Fintype.card_sigma,Fintype.card_fin,sum_clause_lengths]
  have accs : Fintype.card (LocalReferenceSpin.Acc F)=literalCount F+F.length := by
    simp [LocalReferenceSpin.Acc,Fintype.card_sigma,Finset.sum_add_distrib,literalCount]
  simp only [Group,Sensor,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,gs,accs]; omega

theorem raw_target (w : Word) : HistoryCNF.BinarySAT w ↔
    ∃p,SpectralRawFormula.parse w=some p ∧ physicalTarget p.formula∈outputs (physicalCells p.formula) := by
  simp only [SpectralRawFormula.parse_sat,target_iff]

def verdict (w : Word) : Bool := match SpectralRawFormula.parse w with
  | none=>false
  | some p=>decide (physicalTarget p.formula∈outputs (physicalCells p.formula))

theorem verdict_eq (w : Word) : verdict w=HistoryCNF.binarySATLanguage w := by
  apply Bool.eq_iff_iff.mpr; rw [HistoryCNF.binarySATLanguage_correct,raw_target]
  cases h:SpectralRawFormula.parse w <;> simp [verdict,h]

theorem native_iff : InP verdict ↔ PEqualsNP := by
  rw [show verdict=HistoryCNF.binarySATLanguage from funext verdict_eq]
  exact HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.ClauseMatchedPairs.Syndrome
