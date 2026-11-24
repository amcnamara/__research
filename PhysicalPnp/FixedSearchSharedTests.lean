import PhysicalPnp.FixedSearchFailureRadius
import PhysicalPnp.FixedSearchDescriptionControl
import PhysicalPnp.IsolationAdvice

/-! A short common list of positive counterexamples from an explicit
lower bound on each candidate's failure frequency. Limited output
storage gives such a bound on an actual dense family of SAT files. -/
namespace PhysicalPnp.FixedSearch.ClockedDescription.SharedTests

def misses [Fintype S] (file : S→Word) (c : Word) : Finset S :=
  Finset.univ.filter fun a=>(decode c (file a)).isNone

/-- Check a stored list of examples against all descriptions of at most
m bits. Only the supplied files need be examined. -/
def verify (m N : ℕ) (files : List Word) : Bool :=
  files.all (fun x=>decide (x.length≤N) && HistoryCNF.binarySATLanguage x) &&
  (PaddedOracle.witnesses m).all (fun c=>files.any (fun x=>(decode c x).isNone))

theorem verify_iff (m N : ℕ) (files : List Word) : verify m N files=true ↔
    (∀x∈files,x.length≤N ∧ HistoryCNF.BinarySAT x) ∧
    ∀c : Word,c.length≤m → ∃x∈files,decode c x=none := by
  simp [verify,List.all_eq_true,List.any_eq_true,PaddedOracle.mem_witnesses,HistoryCNF.binarySATLanguage_correct]

theorem verified_radius {m N : ℕ} {files : List Word} (passed : verify m N files=true) :
    FailureRadius.radius m≤N := by
  obtain ⟨valid,miss⟩ := (verify_iff m N files).mp passed
  apply (FailureRadius.radius_le m N).mpr
  intro c small
  obtain ⟨x,entry,failed⟩ := miss c small
  exact ⟨x,(valid x entry).1,(valid x entry).2,failed⟩

theorem two_units {m : ℕ} (limited : m≤29) :
    verify m 6 [Units.file false,Units.file true]=true := by
  apply (verify_iff ..).mpr
  have valid (v : Bool) : (Units.file v).length≤6 ∧ HistoryCNF.BinarySAT (Units.file v) := by
    obtain ⟨size,c,_,found⟩ := Units.separate_and_common.1 v
    exact ⟨size.le,decoded_sound (c:=c) (by simp [found])⟩
  refine ⟨fun x hx=>?_,fun c small=>?_⟩
  · rcases List.mem_cons.mp hx with rfl | tail
    · exact valid false
    · obtain rfl := List.mem_singleton.mp tail
      exact valid true
  · obtain ⟨v,_,fail⟩ := Units.separate_and_common.2 c (small.trans limited)
    exact ⟨_,by cases v <;> simp,fail⟩

private theorem population (m : ℕ) : (PaddedOracle.witnesses m).length+1=2^(m+1) := by
  have twice (xs : List Word) : (xs.flatMap fun x=>[false::x,true::x]).length=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih,Nat.mul_add]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [PaddedOracle.witnesses,List.length_cons,twice,pow_succ _ (m+1),←ih]
    omega

/-- If each candidate misses at least a 1/B fraction of the population,
B(m+1) files from it can witness the failure of every candidate in the
given catalogue simultaneously. The list may repeat indices. -/
theorem small_suite [Fintype S] [Nonempty S] [DecidableEq S] (file : S→Word)
    (catalogue : Finset Word) (m B : ℕ) (positive : 0<B) (short : ∀c∈catalogue,c.length≤m)
    (frequent : ∀c∈catalogue,Fintype.card S≤B*(misses file c).card) :
    ∃suite : Fin (B*(m+1))→S,∀c∈catalogue,∃j,decode c (file (suite j))=none := by
  have sub : catalogue⊆(PaddedOracle.witnesses m).toFinset := by
    intro c hc
    exact List.mem_toFinset.mpr ((PaddedOracle.mem_witnesses m c).mpr (short c hc))
  have number := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  obtain ⟨suite,works⟩ := IsolationAdvice.common_list catalogue (misses file) positive frequent
    (show catalogue.card<2^(m+1) by have := population m; omega)
  exact ⟨suite,fun c hc=>by simpa [misses] using works c hc⟩

/-- A density bound for the whole prefix of programs yields both a
bounded storage list of counterexamples and a bound on the actual radius. -/
theorem radius_from_density [Fintype S] [Nonempty S] [DecidableEq S] (file : S→Word)
    (m B N : ℕ) (positive : 0<B) (valid : ∀a,(file a).length≤N ∧ HistoryCNF.BinarySAT (file a))
    (frequent : ∀c : Word,c.length≤m → Fintype.card S≤B*(misses file c).card) :
    ∃suite : Fin (B*(m+1))→S,(∀c : Word,c.length≤m → ∃j,decode c (file (suite j))=none) ∧
      FailureRadius.radius m≤N := by
  let C := (PaddedOracle.witnesses m).toFinset
  have mem (c : Word) : c∈C ↔ c.length≤m := by simp [C,PaddedOracle.mem_witnesses]
  obtain ⟨suite,all⟩ := small_suite file C m B positive (fun c hc=>(mem c).mp hc)
    (fun c hc=>frequent c ((mem c).mp hc))
  refine ⟨suite,fun c h=>all c ((mem c).mpr h),(FailureRadius.radius_le m N).mpr ?_⟩
  intro c small
  obtain ⟨j,miss⟩ := all c ((mem c).mpr small)
  exact ⟨_,(valid (suite j)).1,(valid (suite j)).2,miss⟩

theorem list_certificate [Fintype S] [Nonempty S] [DecidableEq S] (file : S→Word)
    (m B N : ℕ) (positive : 0<B) (valid : ∀a,(file a).length≤N ∧ HistoryCNF.BinarySAT (file a))
    (frequent : ∀c : Word,c.length≤m → Fintype.card S≤B*(misses file c).card) :
    ∃files : List Word,files.length=B*(m+1) ∧ verify m N files=true := by
  obtain ⟨suite,all,_⟩ := radius_from_density file m B N positive valid frequent
  refine ⟨List.ofFn (fun j=>file (suite j)),by simp,(verify_iff ..).mpr ⟨?_,?_⟩⟩
  · intro x member
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
    exact valid _
  · intro c small
    obtain ⟨j,found⟩ := all c small
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,found⟩

/-- Encode h+1 independent signs as unit clauses. -/
def units (h : ℕ) (v : Fin (h+1)→Bool) := Padded.file 0 0 v

theorem units_valid (h : ℕ) (v : Fin (h+1)→Bool) :
    (units h v).length≤1+(2*(h+1).size+3)*(2*(h+1)) ∧ HistoryCNF.BinarySAT (units h v) := by
  refine ⟨by simpa [units] using (Padded.file_length 0 (0 : Fin (h+1)) rfl v).2,?_⟩
  apply (HistoryCNF.serialize_sat_iff _).mpr
  exact ⟨v,(Padded.forced 0 0 v v).mpr rfl⟩

/-- On every success, the reported witness is recoverable from h
retained bits. Encoding and readout may be different for every candidate. -/
def Limited (h : ℕ) (c : Word) : Prop :=
  ∃ (encode : (Fin (h+1)→Bool)→Fin (2^h)) (read : Fin (2^h)→Word),
    ∀v w,decode c (units h v)=some w → read (encode v)=w

theorem half (h : ℕ) (c : Word) (limited : Limited h c) :
    Fintype.card (Fin (h+1)→Bool)≤2*(misses (units h) c).card := by
  classical
  obtain ⟨encode,read,recovers⟩ := limited
  let bad := misses (units h) c
  let good := Finset.univ \ bad
  have recovered (v : good) : read (encode v.val)=List.ofFn v.val := by
    have keep := (Finset.mem_sdiff.mp v.property).2
    have hit : (decode c (units h v.val)).isSome=true := by
      simpa [bad,misses,Option.isSome_iff_ne_none] using keep
    obtain ⟨w,out⟩ := Option.isSome_iff_exists.mp hit
    exact (recovers v.val w out).trans (padded_output 0 0 v.val out)
  have inj : Function.Injective (fun v : good=>encode v.val) := by
    intro v z same
    exact Subtype.ext (List.ofFn_injective ((recovered v).symm.trans ((congrArg read same).trans (recovered z))))
  have bound : good.card≤2^h := by simpa using Fintype.card_le_of_injective _ inj
  have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  change good.card+bad.card=Finset.univ.card at total
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_succ] at total ⊢
  change _≤2*bad.card
  omega

/-- One small collection of actual satisfiable formulas defeats an entire
finite catalogue subject to the one-bit output-storage deficit. -/
theorem limited_suite (h m : ℕ) (catalogue : Finset Word) (short : ∀c∈catalogue,c.length≤m)
    (limited : ∀c∈catalogue,Limited h c) :
    ∃suite : Fin (2*(m+1))→(Fin (h+1)→Bool),∀c∈catalogue,∃j,decode c (units h (suite j))=none :=
  small_suite _ catalogue m 2 (by decide) short (fun c hc=>half h c (limited c hc))

/-- The storage restriction excludes actual clocked descriptions, even
on this same family of positive files. -/
theorem escape (h : ℕ) : ∃c : Word,(∀v,decode c (units h v)=some (List.ofFn v)) ∧ ¬Limited h c := by
  obtain ⟨c,works⟩ := common_at_cutoff (1+(2*(h+1).size+3)*(2*(h+1)))
  have all (v : Fin (h+1)→Bool) : decode c (units h v)=some (List.ofFn v) := by
    obtain ⟨short,yes⟩ := units_valid h v
    obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp ((works _ short).mpr yes)
    exact found.trans (congrArg some (padded_output 0 0 v found))
  refine ⟨c,all,fun storage=>?_⟩
  have bound := half h c storage
  have empty : misses (units h) c=∅ := by ext v; simp [misses,all v]
  simp [empty,Fintype.card_fun] at bound

end PhysicalPnp.FixedSearch.ClockedDescription.SharedTests
