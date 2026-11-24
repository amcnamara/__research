import PhysicalPnp.DetectorPlacement
import PhysicalPnp.UniqueProbeTranscriptCore

/-! A classical reader can choose its next site after every noiseless Boolean
read on one fixed configuration. Each pattern is counted with its supplied
list multiplicity. The reference transcript gives an ordinary fixed sensor
set that matches or improves the number of distinguished patterns. -/
namespace PhysicalPnp.DetectorPlacementAdaptive

open UniqueProbeTranscript (Tree)
open DetectorPlacement (Hits)
open scoped BigOperators

abbrev Reader (I : Type*) := Tree I Bool

variable {I : Type*} [DecidableEq I]

def zero : I → Bool := fun _=>false
def lit (p : Finset I) : I → Bool := fun i=>decide (i∈p)

/-- Distinct sites visited on the all-zero run. Repeated visits still count
separately in `Tree.cost`. -/
def sites (T : Reader I) : Finset I := ((T.trace zero).map Prod.fst).toFinset

theorem sites_card (T : Reader I) : (sites T).card≤T.cost zero := by
  exact (List.toFinset_card_le _).trans_eq (List.length_map ..)

theorem replay_disjoint (T : Reader I) (p : Finset I) (apart : Disjoint p (sites T)) :
    T.trace (lit p)=T.trace zero ∧ T.run (lit p)=T.run zero := by
  apply T.replay
  intro i b member
  have seen : i∈sites T := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i,b),member,rfl⟩)
  have off : i∉p := fun h=>Finset.disjoint_left.mp apart h seen
  simp [lit,zero,off]

omit [DecidableEq I] in
private theorem recorded (T : Reader I) (x : I→Bool) {i b} (mem : (i,b)∈T.trace x) : x i=b := by
  induction T with
  | leaf ans=>simp [Tree.trace] at mem
  | ask j next ih=>
    rcases List.mem_cons.mp mem with eq|later
    · exact (congrArg x (Prod.mk.inj eq).1).trans (Prod.mk.inj eq).2.symm
    · exact ih _ later

/-- Intersecting the reference path is equivalent to changing the physical
transcript; an arbitrary final decision can discard this distinction. -/
theorem transcript_iff (T : Reader I) (p : Finset I) :
    T.trace (lit p)=T.trace zero ↔ Disjoint p (sites T) := by
  refine ⟨?_,fun h=>(replay_disjoint T p h).1⟩
  intro eq
  apply Finset.disjoint_left.mpr
  intro i on_ seen
  obtain ⟨⟨j,b⟩,mem,same⟩:=List.mem_map.mp (List.mem_toFinset.mp seen)
  change j=i at same
  subst j
  have a:=recorded T zero mem
  have b':=recorded T (lit p) (eq ▸ mem)
  simp [lit,zero,on_] at a b'
  simp_all

def distinguished (ps : List (Finset I)) (T : Reader I) : ℕ :=
  ps.countP (fun p=>T.run (lit p) != T.run zero)

def hitCount (ps : List (Finset I)) (S : Finset I) : ℕ :=
  ps.countP (fun p=>decide ((p ∩ S).Nonempty))

private theorem hit_iff (p S : Finset I) : (p∩S).Nonempty ↔ ¬Disjoint p S := by
  rw [Finset.nonempty_iff_ne_empty,Finset.disjoint_iff_inter_eq_empty]

/-- Counting changes to the whole transcript attains the geometric bound
exactly, including multiple occurrences of the same source pattern. -/
theorem transcript_count (ps : List (Finset I)) (T : Reader I) :
    ps.countP (fun p=>decide (T.trace (lit p)≠T.trace zero))=hitCount ps (sites T) := by
  apply List.countP_congr
  intro p _
  simp [transcript_iff,hit_iff]

theorem separation_bound (ps : List (Finset I)) (T : Reader I) :
    distinguished ps T ≤ hitCount ps (sites T) := by
  apply List.countP_mono_left
  intro p _ different
  apply decide_eq_true
  apply (hit_iff ..).mpr
  intro apart
  simp [(replay_disjoint T p apart).2] at different

/-- Every branch visits exactly the public list in the same order. The
accumulator records whether any visited bit was lit. -/
def scanFrom (seen : Bool) : List I → Reader I
  | [] => .leaf seen
  | i::is => .ask i (fun b=>scanFrom (seen || b) is)

def scan : List I → Reader I := scanFrom false

omit [DecidableEq I] in
theorem scan_transcript (is : List I) (seen : Bool) (x : I→Bool) :
    (scanFrom seen is).trace x=is.map (fun i=>(i,x i)) := by
  induction is generalizing seen with
  | nil=>rfl
  | cons i is ih=>simp [scanFrom,Tree.trace,ih]

omit [DecidableEq I] in
theorem scan_answer (is : List I) (seen : Bool) (x : I→Bool) :
    (scanFrom seen is).run x=(seen || is.any x) := by
  induction is generalizing seen with
  | nil=>simp [scanFrom,Tree.run]
  | cons i is ih=>simp [scanFrom,Tree.run,ih,Bool.or_assoc]

omit [DecidableEq I] in
@[simp] theorem scan_cost (is : List I) (x : I→Bool) : (scan is).cost x=is.length := by
  simp [scan,Tree.cost,scan_transcript]

omit [DecidableEq I] in
@[simp] theorem scan_zero (is : List I) : (scan is).run zero=false := by
  simp [scan,scan_answer,zero]

@[simp] theorem scan_lit (is : List I) (p : Finset I) :
    (scan is).run (lit p)=true ↔ (p∩is.toFinset).Nonempty := by
  simp [scan,scan_answer,lit,List.any_eq_true,Finset.Nonempty,Finset.mem_inter,and_comm]

theorem scan_distinguished (ps : List (Finset I)) (is : List I) :
    distinguished ps (scan is)=hitCount ps is.toFinset := by
  apply List.countP_congr
  intro p _
  simp [scan_lit]

def Bounded (T : Reader I) (k : ℕ) := ∀x : I→Bool,T.cost x≤k

def Exact (ps : List (Finset I)) (T : Reader I) :=
  T.run zero=false ∧ ∀p∈ps,T.run (lit p)=true

/-- Computable fixed schedule extracted by running the tree once on zeros
and removing duplicate addresses. -/
def schedule (T : Reader I) : List I := ((T.trace zero).map Prod.fst).dedup

@[simp] theorem schedule_sites (T : Reader I) : (schedule T).toFinset=sites T := by
  ext i; simp [schedule,sites]

theorem schedule_nodup (T : Reader I) : (schedule T).Nodup := List.nodup_dedup _

@[simp] theorem schedule_length (T : Reader I) : (schedule T).length=(sites T).card := by
  rw [←List.toFinset_card_of_nodup (schedule_nodup T),schedule_sites]

/-- Every adaptive reader is dominated by a fixed schedule of the distinct
reference sites. This schedule uses at most the reference read count on
every possible configuration. -/
theorem fixed_schedule (ps : List (Finset I)) (T : Reader I) :
    Bounded (scan (schedule T)) (T.cost zero) ∧
      distinguished ps T≤distinguished ps (scan (schedule T)) := by
  refine ⟨fun x=>by simpa using sites_card T,?_⟩
  simpa [scan_distinguished] using separation_bound ps T

/-- Partial detection has the same feasible cardinal thresholds for
worst-case bounded adaptive readers and prechosen fixed sensor sets. -/
theorem threshold_iff (ps : List (Finset I)) (k h : ℕ) :
    (∃T : Reader I,Bounded T k ∧ h≤distinguished ps T) ↔
    ∃S : Finset I,S.card≤k ∧ h≤hitCount ps S := by
  constructor
  · rintro ⟨T,cost,works⟩
    exact ⟨sites T,(sites_card T).trans (cost zero),works.trans (separation_bound ps T)⟩
  · rintro ⟨S,cost,works⟩
    exact ⟨scan S.toList,fun x=>by simpa using cost,by simpa [scan_distinguished] using works⟩

/-- Exact classification uses no more than k reads on any branch iff k
installed sites can hit every listed pattern. Empty and duplicate patterns
are admitted, as is an empty list. -/
theorem exact_iff (ps : List (Finset I)) (k : ℕ) :
    (∃T : Reader I,Bounded T k ∧ Exact ps T) ↔ ∃S : Finset I,S.card≤k ∧ Hits ps S := by
  constructor
  · rintro ⟨T,cost,off,on_⟩
    refine ⟨sites T,(sites_card T).trans (cost zero),?_⟩
    intro p hp
    apply (hit_iff ..).mpr
    intro apart
    have eq:=(replay_disjoint T p apart).2
    rw [off,on_ p hp] at eq
    contradiction
  · rintro ⟨S,cost,cover⟩
    refine ⟨scan S.toList,fun x=>by simpa using cost,scan_zero _,?_⟩
    intro p hp
    simpa using cover p hp

/-- With the random seed known to the decoder, the expected number of
distinguished list entries is bounded by the best static count. Each seed
is subject to the same worst-case read budget. -/
theorem mixture_bound {R : Type*} [Fintype R] (ps : List (Finset I)) (k H : ℕ)
    (w : R→ℝ) (positive : ∀r,0≤w r) (normalized : ∑r,w r=1) (T : R→Reader I)
    (cost : ∀r,Bounded (T r) k) (cap : ∀S : Finset I,S.card≤k→hitCount ps S≤H) :
    ∑r,w r*(distinguished ps (T r) : ℝ) ≤ H := by
  calc
    _ ≤ ∑r,w r*(H : ℝ) := by
      apply Finset.sum_le_sum; intro r _
      apply mul_le_mul_of_nonneg_left _ (positive r)
      exact_mod_cast (separation_bound ps (T r)).trans
        (cap _ ((sites_card (T r)).trans (cost r zero)))
    _ = _ := by rw [←Finset.sum_mul,normalized,one_mul]

end PhysicalPnp.DetectorPlacementAdaptive
