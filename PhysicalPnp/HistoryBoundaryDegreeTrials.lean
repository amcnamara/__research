import PhysicalPnp.HistoryBoundaryDegreeSets
import PhysicalPnp.HistoryWriterLogicalCorrect

/-! Run the low-weight hitting inputs at the actual source of a finite
radius-one verifier. Every trial carries its own exact certificate length.
The quantitative result counts local rule calls in explicitly contracted cones. -/
namespace PhysicalPnp.HistoryBoundaryDegree

def word (s : Support n) : Word := List.ofFn (vector s)

@[simp] theorem word_length (s : Support n) : (word s).length=n := by simp [word]

def words (n k : ℕ) : List Word := (candidates n k).map word

def trials (w k : ℕ) : List Word := (List.range (w+1)).flatMap (fun n => words n k)

theorem word_injective (n : ℕ) : Function.Injective (@word n) := by
  intro s t eq
  have vectors : vector s=vector t := List.ofFn_injective eq
  simpa only [support_vector] using congrArg support vectors

theorem unique_trials (w k : ℕ) : (trials w k).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun n _ => (nodup n k).map (word_injective n),?_⟩
  refine (List.nodup_range (n := w+1)).imp (fun {a b} distinct => ?_)
  intro z first second
  obtain ⟨s,_,hs⟩ := List.mem_map.mp first
  obtain ⟨t,_,ht⟩ := List.mem_map.mp second
  exact distinct ((word_length s).symm.trans
    ((congrArg List.length (hs.trans ht.symm)).trans (word_length t)))

def total (w k : ℕ) := ∑ n ∈ Finset.range (w+1), count n k

theorem mem_trials (z : Word) (w k : ℕ) : z ∈ trials w k ↔
    ∃ n ≤ w, ∃ s : Support n, s.card≤k ∧ word s=z := by
  simp only [trials,words,List.mem_flatMap,List.mem_range,Nat.lt_succ_iff,List.mem_map,mem_candidates]

theorem total_trials (w k : ℕ) : (trials w k).length = total w k := by
  have general (t : ℕ) : ((List.range t).flatMap (fun n => words n k)).length =
      ∑ n ∈ Finset.range t, count n k := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih,Finset.sum_range_succ]
      simp [words,trials_count]
  exact general (w+1)

theorem total_bound (w k : ℕ) : total w k ≤ (w+1)*((k+1)*(w+1)^k) := by
  calc
    total w k ≤ ∑ _n ∈ Finset.range (w+1), (k+1)*(w+1)^k := by
      apply Finset.sum_le_sum
      intro n hn
      apply (count_bound n k).trans
      have lt := Finset.mem_range.mp hn
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by simp

/-- The loader inserts the delimiter and leaves all cells after the actual
word blank, in accordance with the device's original verifier semantics. -/
def result (D : LocalDevice) (x z : Word) (d : ℕ) : Bool :=
  D.read (evolve D.tick (Verification.loadPair D x z) d 0)

def response (D : LocalDevice) (x : Word) (d n : ℕ) (bits : Bits n) : Bool :=
  result D x (List.ofFn bits) d

def Promise (D : LocalDevice) (x : Word) (w d k : ℕ) : Prop :=
  ∀ n ≤ w, DegreeAtMost (response D x d n) k

/-- Materialize the initial window, compute the successive smaller rows,
and read the single remaining site. -/
def trajectory (D : LocalDevice) (x z : Word) (d : ℕ) : Bool × ℕ :=
  let run := contract D.tick d (segment (Verification.loadPair D x z) (0-(d:ℤ)) (2*d+1))
  ((run.1.head?.map D.read).getD false,run.2)

theorem trajectory_eq (D : LocalDevice) (x z : Word) (d : ℕ) :
    trajectory D x z d = (result D x z d,d^2) := by
  rw [trajectory,contract_cone]
  rfl

theorem search_iff (D : LocalDevice) (x : Word) (w d k : ℕ) (degree : Promise D x w d k) :
    (trials w k).any (fun z => result D x z d) = true ↔
      ∃ z : Word, z.length ≤ w ∧ result D x z d=true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z,chosen,hit⟩
    obtain ⟨n,short,s,_,rfl⟩ := (mem_trials z w k).mp chosen
    exact ⟨word s,by simpa using short,hit⟩
  · rintro ⟨z,short,yes⟩
    have accepted : response D x d z.length z.get = true := by simpa [response] using yes
    obtain ⟨s,_,small,found⟩ := low_weight _ k (degree z.length short) _ accepted
    exact ⟨word s,(mem_trials _ w k).mpr ⟨z.length,short,s,small,rfl⟩,found⟩

/-- The promise is only needed for completeness; the returned concrete
witness can be checked by the original trajectory. -/
def findWord (D : LocalDevice) (x : Word) (w d k : ℕ) : Option Word :=
  (trials w k).find? (fun z => (trajectory D x z d).1)

theorem found_word (D : LocalDevice) (x z : Word) (w d k : ℕ) (found : findWord D x w d k=some z) :
    z.length≤w ∧ result D x z d=true := by
  obtain ⟨n,short,s,_,eq⟩ := (mem_trials z w k).mp (List.mem_of_find?_eq_some found)
  have hit := List.find?_some (p:=fun v => (trajectory D x v d).1) found
  exact ⟨by simpa [←eq] using short,by simpa [trajectory_eq] using hit⟩

theorem findWord_complete (D : LocalDevice) (x : Word) (w d k : ℕ) (degree : Promise D x w d k) :
    (findWord D x w d k).isSome=true ↔ ∃ z : Word, z.length≤w ∧ result D x z d=true := by
  rw [findWord,List.find?_isSome]
  simpa only [List.any_eq_true,trajectory_eq] using search_iff D x w d k degree

def evaluate (D : LocalDevice) (x : Word) (w d k : ℕ) : Bool × ℕ :=
  let runs := (trials w k).map (fun z => trajectory D x z d)
  (runs.any Prod.fst,(runs.map Prod.snd).sum)

theorem evaluates_file (D : LocalDevice) (e : D.State ≃ Fin h) (x : Word) (w d z k : ℕ)
    (width : d=x.length+w+z) (degree : Promise D x w d k) :
    evaluate D x w d k =
      (HistoryCNF.binarySATLanguage (HistoryWriter.Logical.file D e x w d z),total w k*d^2) := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [evaluate,List.any_map,Function.comp_def,trajectory_eq,
      HistoryCNF.binarySATLanguage_correct,HistoryWriter.Logical.sat_iff D e x w d z width,
      HistoryCNF.encode_sat_iff]
    exact search_iff D x w d k degree
  · simp [evaluate,trajectory_eq,List.map_map,Function.comp_def,total_trials,Nat.mul_comm]

/-- A right-copying cell sees a false certificate bit one site beyond the
empty input delimiter. At length zero that site holds a blank instead. Both
fixed-length responses in this example have degree zero. -/
def lengthControl : LocalDevice where
  State := Bool
  load := fun _ m => match m with | .bit _ => true | _ => false
  tick := fun _ _ right => right
  read := id
  quiescent := rfl

theorem blank_vs_false :
    result lengthControl [] [] 1=false ∧ result lengthControl [] [false] 1=true := by decide

theorem ten_bits_quadratic : count 10 2 = 56 ∧ total 10 2 = 231 := by decide

theorem control_response (n : ℕ) (x : Bits n) :
    response lengthControl [] 1 n x = decide (0<n) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp [response,result,evolve,tickLine,Verification.loadPair,lengthControl,layout,List.ofFn_succ]

theorem control_degree (w : ℕ) : Promise lengthControl [] w 1 0 := by
  intro n _
  cases n with
  | zero =>
    exact ⟨∅,by simp [Bounded],fun x => by simp [control_response,value]⟩
  | succ n =>
    exact ⟨{∅},by simp [Bounded],fun x => by simp [control_response]⟩

end PhysicalPnp.HistoryBoundaryDegree
