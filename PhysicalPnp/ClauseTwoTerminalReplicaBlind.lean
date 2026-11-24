import PhysicalPnp.ClauseTwoTerminalReplicaBlindFormula
import PhysicalPnp.ClauseTwoTerminalReplicaSource
import PhysicalPnp.ClauseSyndromeReplicaResidue

/-! A finite menu of odd primes gives the same vector of division
remainders on an explicit satisfiable file and on its contradictory mate.
Every queried replicated two-terminal file admits a common switch word. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Blind

open Std.Sat
open ClauseSyndrome
open ClauseSpectralCompleteness (modelCount)
open private Models relabelEquiv from PhysicalPnp.ParityComposition

private theorem rename (F : CNF (Fin n)) (e : Fin n ≃ Fin d) :
    modelCount (F.relabel e)=modelCount F := by
  simpa [Models,modelCount,Fintype.card_subtype] using Fintype.card_congr (relabelEquiv F e)

private theorem raw_count (F : CNF (Fin n)) (full : ClauseOccurrenceQuotient.Full F) :
    models (HistoryCNF.serialize F)=modelCount F := by
  obtain ⟨e,rows,_⟩:=ClauseOccurrenceQuotient.packing_names F full Fin.valEmbedding
  simp only [models,SpectralRawFormula.parse,HistoryCNF.parse_serialize,
    Option.map_some,Option.getD_some]
  change modelCount (SpectralRawFormula.pack (F.relabel (Fin.valEmbedding : Fin n ↪ ℕ))).formula=modelCount F
  rw [←rows,rename]

theorem model_count (menu : List ℕ) (v : Bool) (positive : 0<menu.prod) :
    models (word menu v)=if v then menu.prod else 0 :=
  (raw_count _ (registered _ _)).trans (typed_count menu v positive)

theorem verdict (menu : List ℕ) (v : Bool) (positive : 0<menu.prod) :
    HistoryCNF.BinarySAT (word menu v) ↔ v=true := by
  rw [←models_positive,model_count menu v positive]
  cases v <;> simp [positive]

def OddPrimes (menu : List ℕ) := ∀ p∈menu,Nat.Prime p ∧ 2<p

theorem product_positive (menu : List ℕ) (good : OddPrimes menu) : 0<menu.prod := by
  induction menu with
  | nil => decide
  | cons p ps ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (good p (by simp)).1.pos (ih fun q h=>good q (by simp [h]))

theorem feasible_and_zero (menu : List ℕ) (good : OddPrimes menu) (p : ℕ) (member : p∈menu) (v : Bool) :
    Pins.Shared (file (word menu v) p) ∧ 0<volume (file (word menu v) p) ∧
      volume (file (word menu v) p)%p=0 := by
  obtain ⟨prime,large⟩:=good p member
  refine ⟨file_feasible _ _ (by omega),file_positive _ _ (by omega),?_⟩
  rw [volume_file,Replica.prime_residue _ _ p prime large,source_count,
    model_count menu v (product_positive menu good),Nat.mod_eq_zero_of_dvd]
  cases v
  · simp
  · simpa using dvd_mul_of_dvd_right (List.dvd_prod member) (scale (word menu true))

/-- The complete list of residues is available to the reader, in menu order. -/
def readings (menu : List ℕ) (x : Word) : List ℕ := menu.map (fun p=>volume (file x p)%p)

theorem zero_readings (menu : List ℕ) (good : OddPrimes menu) (v : Bool) :
    readings menu (word menu v)=List.replicate menu.length 0 := by
  rw [readings,←List.map_const]
  exact List.map_congr_left fun p hp=>(feasible_and_zero menu good p hp v).2.2

theorem fixed_menu (menu : List ℕ) (good : OddPrimes menu) :
    HistoryCNF.BinarySAT (word menu true) ∧ ¬HistoryCNF.BinarySAT (word menu false) ∧
    readings menu (word menu true)=readings menu (word menu false) :=
  ⟨(verdict menu true (product_positive menu good)).mpr rfl,
    fun h=>Bool.noConfusion ((verdict menu false (product_positive menu good)).mp h),
    (zero_readings menu good true).trans (zero_readings menu good false).symm⟩

/-- Arbitrary common postprocessing of these fixed residues cannot decide
both members. Each underlying raw formula and its associated positive
replicas remain available to other input or measurement protocols. -/
theorem no_fixed_reader (menu : List ℕ) (good : OddPrimes menu) (read : List ℕ→Bool) :
    ¬ ∀ x : Word, (read (readings menu x)=true ↔ HistoryCNF.BinarySAT x) := by
  intro correct
  obtain ⟨yes,no,same⟩ := fixed_menu menu good
  have h := (correct _).mpr yes
  rw [same] at h
  exact no ((correct _).mp h)

theorem three_five :
    models (word [3,5] true)=15 ∧ models (word [3,5] false)=0 ∧
    readings [3,5] (word [3,5] true)=[0,0] ∧ readings [3,5] (word [3,5] false)=[0,0] := by
  have good : OddPrimes [3,5] := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> decide
  exact ⟨model_count _ _ (by decide),model_count _ _ (by decide),
    zero_readings _ good _,zero_readings _ good _⟩

end PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Blind
