import PhysicalPnp.ClauseTwoTerminalReplicaBlind
import PhysicalPnp.ClauseTwoTerminalReplicaData

/-! An exact variable budget for collisions of a finite prime menu. Two
tautologies on an existing comparator bit become contradictory double
literals without changing any variable address, row width or file length. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Blind.Budget

open Std.Sat
open LocalReferenceSpin (Formula)
open ClauseSpectralCompleteness (modelCount)
open private directory directory_eval count_sum from PhysicalPnp.ClauseTwoTerminalReplicaBlindFormula
open private raw_count from PhysicalPnp.ClauseTwoTerminalReplicaBlind

/-- Give the comparator one forced-false coordinate when its bound is zero. -/
private def nonempty : Word→Word
  | []=>[false]
  | b::bs=>b::bs

private theorem nonempty_length (bs : Word) : (nonempty bs).length=max 1 bs.length := by
  cases bs <;> simp [nonempty]

private theorem nonempty_value (bs : Word) : value (nonempty bs)=value bs := by
  cases bs <;> rfl

def bits (menu : List ℕ) := nonempty (digits menu)

private def head (menu : List ℕ) : Fin (bits menu).length :=
  ⟨0,by simp [bits,nonempty_length]⟩

def formula (menu : List ℕ) (b : Bool) : Formula (bits menu).length :=
  let i:=head menu
  [(i,true),(i,!b)]::[(i,b),(i,false)]::(comparator (bits menu) ++ directory _)

def word (menu : List ℕ) (b : Bool) : Word := HistoryCNF.serialize (formula menu b)

theorem width (menu : List ℕ) : (bits menu).length=max 1 (menu.prod-1).size := by
  rw [bits,nonempty_length,digit_count]

private theorem eval (menu : List ℕ) (b : Bool) (x : Fin (bits menu).length → Bool) :
    (formula menu b).eval x=(b && (comparator (bits menu)).eval x) := by
  cases v : x (head menu) <;> cases b <;> simp [formula,CNF.Clause.eval,v,directory_eval]

private theorem full (menu : List ℕ) (b : Bool) : ClauseOccurrenceQuotient.Full (formula menu b) := by
  intro i
  refine ⟨[(i,true),(i,false)],?_,by simp⟩
  apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem names (menu : List ℕ) (b : Bool) :
    DataMeter.namesCount (word menu b)=max 1 (menu.prod-1).size := by
  let F:=formula menu b
  obtain ⟨e,_,_⟩:=ClauseOccurrenceQuotient.packing_names F (full menu b) Fin.valEmbedding
  simp only [DataMeter.namesCount,word,SpectralRawFormula.parse,HistoryCNF.parse_serialize,
    Option.map_some,Option.getD_some]
  change (SpectralRawFormula.pack (F.relabel (Fin.valEmbedding : Fin (bits menu).length ↪ ℕ))).names.length=_
  rw [←width]
  simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm

theorem count (menu : List ℕ) (b : Bool) (pos : 0<menu.prod) :
    models (word menu b)=if b then menu.prod else 0 := by
  rw [word,raw_count _ (full menu b),count_sum]
  simp only [eval]
  cases b
  · simp
  · simp only [Bool.true_and,if_true]
    rw [←count_sum,comparator_count,bits,nonempty_value,digits,value_digits]
    omega

theorem same_names (menu : List ℕ) :
    (formula menu true).map (List.map Prod.fst)=(formula menu false).map (List.map Prod.fst) := rfl

theorem same_widths (menu : List ℕ) :
    (formula menu true).map List.length=(formula menu false).map List.length := rfl

theorem same_length (menu : List ℕ) : (word menu true).length=(word menu false).length := by
  rw [word,word,SerializedCNFSize.exact_size,SerializedCNFSize.exact_size]
  rfl

theorem zero_readings (menu : List ℕ) (good : OddPrimes menu) (b : Bool) :
    readings menu (word menu b)=List.replicate menu.length 0 := by
  rw [readings,←List.map_const]
  apply List.map_congr_left
  intro p hp
  obtain ⟨prime,large⟩:=good p hp
  by_contra nonzero
  have forbidden:=(DataMeter.flag_iff (word menu b) p prime large).mp nonzero
  rw [count menu b (product_positive menu good)] at forbidden
  cases b
  · exact forbidden (dvd_zero _)
  · exact forbidden (List.dvd_prod hp)

theorem collision (v : ℕ) (hv : 0<v) (menu : List ℕ) (good : OddPrimes menu) (cap : menu.prod≤2^v) :
    ∃x y, DataMeter.namesCount x≤v ∧ DataMeter.namesCount y≤v ∧
      HistoryCNF.BinarySAT x ∧ ¬HistoryCNF.BinarySAT y ∧ readings menu x=readings menu y := by
  have pos:=product_positive menu good
  have fits : max 1 (menu.prod-1).size≤v := by
    exact max_le hv (Nat.size_le.mpr (by omega))
  refine ⟨word menu true,word menu false,(names ..).le.trans fits,(names ..).le.trans fits,?_,?_,?_⟩
  · apply (models_positive _).mp
    simpa [count menu true pos] using pos
  · rw [←models_positive,count menu false pos]
    simp
  · exact (zero_readings menu good true).trans (zero_readings menu good false).symm

/-- Zero names allow the empty formula and a single empty clause. The
budget forces the menu to be empty, so their residue vectors coincide. -/
theorem collision_zero (menu : List ℕ) (good : OddPrimes menu) (cap : menu.prod≤2^0) :
    ∃x y, DataMeter.namesCount x≤0 ∧ DataMeter.namesCount y≤0 ∧
      HistoryCNF.BinarySAT x ∧ ¬HistoryCNF.BinarySAT y ∧ readings menu x=readings menu y := by
  have empty : menu=[] := by
    cases menu with
    | nil=>rfl
    | cons p ps=>
      have prime:=(good p (List.mem_cons_self ..)).1.two_le
      have tail:=product_positive ps fun q h=>good q (List.mem_cons_of_mem _ h)
      simp only [List.prod_cons,pow_zero] at cap
      have low:=Nat.mul_le_mul prime tail
      omega
  subst menu
  let x:=HistoryCNF.serialize ([] : Formula 0)
  let y:=HistoryCNF.serialize ([[]] : Formula 0)
  have checked : DataMeter.namesCount x=0 ∧ DataMeter.namesCount y=0 ∧ models x=1 ∧ models y=0 := by
    decide +kernel
  refine ⟨x,y,checked.1.le,checked.2.1.le,(models_positive _).mp ?_,?_,rfl⟩
  · rw [checked.2.2.1]; decide
  · rw [←models_positive,checked.2.2.2]; decide

end PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Blind.Budget
