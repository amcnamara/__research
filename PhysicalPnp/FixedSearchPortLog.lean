import PhysicalPnp.FixedSearchPortBudget
import PhysicalPnp.FixedSearchNameCost

/-! Materialize the ordered port contents counted by the search. A fixed
experiment on L-bit files can generate at most 2^L distinct records,
irrespective of how many slots it writes. Replay from the original input
has no promised time bound. -/
namespace PhysicalPnp.FixedSearch.PhysicalRace

open HistoryBoundaryCodeCapacity (Cells)
open private length_segment from PhysicalPnp.Verification

abbrev Banks := List (Cells 956)
abbrev Report := Option Word × Banks

/-- Each row is written left to right; adjacent rows are in time order. -/
def cone (obs : Board) : ℕ→Banks
  | 0 => [obs 0 0]
  | u+1 => segment (obs 0) (-(u+1:ℕ):ℤ) (2*(u+1)+1) ++ cone (fun t=>obs (t+1)) u

theorem cone_size (obs : Board) (t : ℕ) : (cone obs t).length=historySlots t := by
  induction t generalizing obs with
  | zero => simp [cone,historySlots]
  | succ t ih =>
    simp only [cone,List.length_append,length_segment,ih,history_square]
    ring

theorem cone_last (obs : Board) (t : ℕ) : (cone obs t).getLast?=some (obs t 0) := by
  induction t generalizing obs with
  | zero => rfl
  | succ t ih => simp only [cone,List.getLast?_append,ih,Option.some_or]

/-- Starting index in the flat record of the row at a given tick. -/
def rowStart : ℕ→ℕ→ℕ
  | _,0 => 0
  | 0,_+1 => 1
  | T+1,t+1 => 2*(T+1)+1+rowStart T t

theorem rowStart_size (T t : ℕ) (time : t≤T) :
    rowStart T t+(T-t+1)^2=(T+1)^2 := by
  induction T generalizing t with
  | zero =>
    have eq : t=0 := by omega
    simp [eq,rowStart]
  | succ T ih =>
    cases t with
    | zero => simp [rowStart]
    | succ t =>
      rw [rowStart,Nat.succ_sub_succ_eq_sub,Nat.add_assoc,ih t (by omega)]
      ring

private theorem segment_at {A : Type} (f : ℤ→A) (left : ℤ) (n j : ℕ) (hit : j<n) :
    (segment f left n)[j]?=some (f (left+j)) := by
  induction n generalizing left j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [segment]
    | succ j =>
      change (segment f (left+1) n)[j]?=_
      rw [ih (left+1) j (by omega)]
      congr 2
      omega

/-- Locate the actual observed state at every spacetime coordinate in the
finite record, measured from the left edge of the row at that tick. -/
theorem cone_at (obs : Board) (T t j : ℕ) (time : t≤T) (inside : j<2*(T-t)+1) :
    (cone obs T)[rowStart T t+j]?=some (obs t ((j:ℤ)-(T-t:ℕ))) := by
  induction T generalizing t obs with
  | zero =>
    have ht : t=0 := by omega
    have hj : j=0 := by omega
    subst t j
    rfl
  | succ T ih =>
    cases t with
    | zero =>
      have along : j<2*(T+1)+1 := by omega
      have room : j<(segment (obs 0) (-(T+1:ℕ):ℤ) (2*(T+1)+1)).length := by
        rw [length_segment]; exact along
      rw [cone,rowStart,Nat.zero_add,List.getElem?_append_left room,segment_at _ _ _ _ along]
      congr 2
    | succ t =>
      have back : t≤T := by omega
      have index : (segment (obs 0) (-(T+1:ℕ):ℤ) (2*(T+1)+1)).length ≤ 2*(T+1)+1+rowStart T t+j := by
        rw [length_segment]; omega
      rw [cone,rowStart,List.getElem?_append_right index,length_segment,
        show 2*(T+1)+1+rowStart T t+j-(2*(T+1)+1)=rowStart T t+j by omega,Nat.succ_sub_succ_eq_sub]
      exact ih (fun k=>obs (k+1)) t back (by omega)

def callLog (b : Bench e s) (i u : ℕ) (q : Word) : Banks :=
  segment (loaded i u q) 0 (span i u) ++ cone (b.history i u q) (ticks i u)

theorem call_size (b : Bench e s) (i u : ℕ) (q : Word) : 956*(callLog b i u q).length=portCost i u := by
  simp only [callLog,List.length_append,length_segment,cone_size,portCost]

theorem call_read (b : Bench e s) (i u : ℕ) (q : Word) :
    (callLog b i u q).getLast?.map (FixedProcessorExact.read s)=some (ask b i u q) := by
  simp only [callLog,List.getLast?_append,cone_last,Option.some_or,Option.map_some,ask]
  rfl

private theorem all_calls (b : Bench e s) (i u : ℕ) (qs : List Word) :
    956*(qs.flatMap (callLog b i u)).length=qs.length*portCost i u := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,call_size b i u q,ih,Nat.succ_mul]
    exact Nat.add_comm _ _

def attemptLog (b : Bench e s) (i u : ℕ) (x : Word) : Report :=
  match SpectralRawFormula.parse x with
  | none => (none,[])
  | some p =>
    let path := choose (ask b i u) p.formula (List.finRange p.names.length)
    let hit := if p.formula.eval (assignment path.bits) then some path.bits else none
    (hit,path.queries.flatMap (callLog b i u))

def summary (r : Report) := (r.1,956*r.2.length)

private theorem attempt_summary (b : Bench e s) (i u : ℕ) (x : Word) :
    summary (attemptLog b i u x) = attemptAt portCost b i u x := by
  cases h : SpectralRawFormula.parse x with
  | none => simp [summary,attemptLog,attemptAt,trial,h]
  | some p => simp only [summary,attemptLog,attemptAt,trial,h,Option.bind,all_calls,(counts ..).2,List.length_finRange]

def collect (f : α→Report) : List α→Report
  | [] => (none,[])
  | a::rest =>
    let head := f a
    match head.1 with
    | some w => (some w,head.2)
    | none =>
      let tail := collect f rest
      (tail.1,head.2++tail.2)

private theorem collect_summary (f : α→Report) (items : List α) :
    summary (collect f items)=Work.seek (fun a=>summary (f a)) items := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    cases h : (f a).1 with
    | some w => simp [summary,collect,Work.seek,h]
    | none =>
      simp only [collect,Work.seek,summary,h,List.length_append,Nat.mul_add]
      simp only [summary] at ih
      rw [←ih]

def log (b : Bench e s) (t : ℕ) (x : Word) : Report :=
  collect (fun u=>collect (fun i=>attemptLog b i u x) (List.range (u+1))) (List.range (t+1))

theorem log_summary (b : Bench e s) (t : ℕ) (x : Word) : summary (log b t x)=record b t x := by
  simp only [log,collect_summary,attempt_summary,record,measure]

def bankBits (bank : Cells 956) : Word := List.ofFn fun j=>decide (j∈bank)

set_option maxRecDepth 4096 in
theorem bank_at (bank : Cells 956) (j : Fin 956) :
    (bankBits bank)[j.val]?=some (decide (j∈bank)) := by
  simp only [bankBits,List.getElem?_ofFn,dif_pos j.isLt]

def contents : Banks→Word
  | [] => []
  | bank::rest => bankBits bank++contents rest

theorem contents_length (r : Banks) : (contents r).length=956*r.length := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [contents,List.length_append,bankBits,List.length_ofFn,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem log_bits (b : Bench e s) (t : ℕ) (x : Word) :
    (contents (log b t x).2).length=(record b t x).2 :=
  (contents_length _).trans (congrArg Prod.snd (log_summary b t x))

/-- Fix the protocol, fault policy and horizon. Count genuinely different
ordered records, including every cell at every measured tick. -/
def possible (b : Bench e s) (t L : ℕ) : Finset Banks :=
  (Finset.univ : Finset (Fin L→Bool)).image (fun a=>(log b t (List.ofFn a)).2)

theorem record_types (b : Bench e s) (t L : ℕ) : (possible b t L).card≤2^L := by
  unfold possible
  exact Finset.card_image_le.trans (by simp [Fintype.card_fun])

theorem independent_bits (b : Bench e s) (t L k : ℕ) (room : 2^k ≤ (possible b t L).card) :
    k≤L := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (room.trans (record_types b t L))

/-- The original L bits give a lossless description with this decoder.
The cost of generating a full log can still depend on its entire length. -/
theorem replay (b : Bench e s) (t : ℕ) (x : Word) :
    ∃a : Fin x.length→Bool, (log b t (List.ofFn a)).2=(log b t x).2 := by
  exact ⟨x.get,by simp⟩

/-- After the raw name comparison, every prepared bit and every observed
bank depends on just one fact for an opposite-unit file. This holds
simultaneously across unrestricted binary name lengths and aliases. -/
theorem pair_report (bch : Bench e s) (t : ℕ) (a z : Word) :
    log bch t (NameCost.pairFile a z) =
      log bch t (if NameCost.name a=NameCost.name z then NameCost.equal else NameCost.separate) := by
  unfold log
  congr 1
  funext u
  congr 1
  funext i
  have yes : NameCost.name []=NameCost.name [] := rfl
  have no : NameCost.name []≠NameCost.name [true] := by decide
  by_cases same : NameCost.name a=NameCost.name z
  · simp only [if_pos same,NameCost.equal,attemptLog,trial,NameCost.parse_pair,if_pos yes,if_true]
    rfl
  · simp only [if_neg same,NameCost.separate,attemptLog,trial,NameCost.parse_pair,if_neg no,if_false]
    rfl

theorem log_answer (ok : e+s≤239) (b : Bench e s) (t : ℕ) (x : Word) : (log b t x).1=search t x :=
  (congrArg Prod.fst (log_summary b t x)).trans (measure_agrees portCost ok b t x)

/-- The two reports (including the independent witness check) really are
distinct at a fixed horizon working on the entire opposite-unit family. -/
theorem two_reports (ok : e+s≤239) : ∃t : ℕ, ∀b : Bench e s,
    log b t NameCost.equal≠log b t NameCost.separate ∧ ∀a z : Word,
      log b t (NameCost.pairFile a z)=log b t NameCost.equal ∨
      log b t (NameCost.pairFile a z)=log b t NameCost.separate := by
  obtain ⟨t,_,all⟩ := NameCost.constant_cost
  refine ⟨t,fun b=>⟨?_,?_⟩⟩
  · intro eq
    have same := (log_answer ok b t NameCost.equal).symm.trans
      ((congrArg Prod.fst eq).trans (log_answer ok b t NameCost.separate))
    have good := (all [] [true]).1.mpr (by decide)
    exact (all [] []).1.mp ((congrArg Option.isSome same).trans good) rfl
  · intro a z
    have eq := pair_report b t a z
    split at eq
    · exact Or.inl eq
    · exact Or.inr eq

private theorem collect_empty (f : ℕ→Report) (items : List ℕ) (out : Option Word)
    (all : ∀i,f i=(out,[])) (present : items≠[]) : collect f items=(out,[]) := by
  cases out with
  | some w =>
    cases items with
    | nil => contradiction
    | cons i rest => simp [collect,all]
  | none =>
    have empty (xs : List ℕ) : collect f xs=(none,[]) := by
      induction xs with
      | nil => rfl
      | cons i xs ih => simp [collect,all,ih]
    exact empty items

/-- Both files are well formed. The empty conjunction accepts, one empty
clause rejects, and neither case sends a single physical guest query. -/
theorem zero_variable_reports (b : Bench e s) (t : ℕ) :
    log b t (BinarySATRaw.code [])=(some [],[]) ∧
    log b t (BinarySATRaw.code [[]])=(none,[]) := by
  constructor <;>
    apply collect_empty _ _ _ _ (by simp) <;>
    intro u <;> apply collect_empty _ _ _ _ (by simp) <;> intro i <;> rfl

theorem no_port_only_decoder (b : Bench e s) (t : ℕ) :
    ¬ ∃D : Word→Bool, ∀x, D (contents (log b t x).2)=HistoryCNF.binarySATLanguage x := by
  rintro ⟨D,valid⟩
  obtain ⟨a,c⟩ := zero_variable_reports b t
  have yes := valid (BinarySATRaw.code [])
  have no := valid (BinarySATRaw.code [[]])
  rw [a] at yes
  rw [c] at no
  exact Bool.false_ne_true ((show D []=false from no).symm.trans (show D []=true from yes))

end PhysicalPnp.FixedSearch.PhysicalRace
