import PhysicalPnp.OracleDirectory

/-! Construction cost for an oracle-independent adaptive directory builder.
On empty memory each possible singleton mark has to be excluded. Addresses
outside the requested slice are legal queries throughout. -/

namespace PhysicalPnp.OracleDirectory

open OraclePhysical (Oracle Reader Sparse slice words)

def empty : Oracle := fun _=>false
def singleton (u : Word) : Oracle := fun w=>decide (w=u)

theorem sparse_empty : Sparse empty := by simp [OraclePhysical.Sparse,empty]

theorem sparse_singleton (u : Word) : Sparse (singleton u) := by
  rintro v w _ a b
  exact (of_decide_eq_true a).trans (of_decide_eq_true b).symm

theorem empty_slice (n : ℕ) : slice empty n=false := by
  apply Bool.eq_false_of_not_eq_true
  simp [OraclePhysical.slice_iff,empty]

theorem singleton_on (u : Word) : slice (singleton u) u.length=true :=
  (OraclePhysical.slice_iff ..).mpr ⟨u,rfl,by simp [singleton]⟩

private theorem must_read (r : Reader) (u : Word) (different : r.run empty≠r.run (singleton u)) :
    u∈(r.trace empty).map Prod.fst := by
  by_contra missing
  apply different
  exact (r.replay empty (singleton u) (fun q b h=>by
    have ne : q≠u := fun eq=>missing (eq ▸ List.mem_map_of_mem (f:=Prod.fst) h)
    simp [empty,singleton,ne])).2.symm

/-- The empty-oracle path contains every address in this slice. The
correctness premise only needs the empty and singleton oracles. -/
theorem slice_visited (r : Reader) (n : ℕ) (correct : ∀A : Oracle,Sparse A → r.run A=slice A n)
    (w : Word) (size : w.length=n) : w∈(r.trace empty).map Prod.fst := by
  apply must_read
  rw [correct _ sparse_empty,correct _ (sparse_singleton w),empty_slice,←size,singleton_on]
  decide

theorem slice_cost (r : Reader) (n : ℕ) (correct : ∀A : Oracle,Sparse A → r.run A=slice A n) :
    2^n≤r.cost empty := by
  have sub : words n⊆((r.trace empty).map Prod.fst).toFinset :=
    fun w hw=>List.mem_toFinset.mpr (slice_visited r n correct w ((OraclePhysical.mem_words n w).mp hw))
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  simpa only [OraclePhysical.words_card,List.length_map,UniqueProbeTranscript.Tree.cost] using h

/-- An ordinary short-circuit membership scan attains the empty-memory cost. -/
def examine : List Word→Reader
  | []=>.leaf false
  | w::ws=>.ask w (fun b=>if b then .leaf true else examine ws)

theorem examine_answers (A : Oracle) (ws : List Word) :
    (examine ws).run A = ws.any A := by
  induction ws with
  | nil=>rfl
  | cons w ws ih=>cases b : A w <;> simp [examine,UniqueProbeTranscript.Tree.run,b,ih]

theorem examine_empty (ws : List Word) : (examine ws).cost empty=ws.length := by
  induction ws with
  | nil=>rfl
  | cons w ws ih=>
    simpa [examine,UniqueProbeTranscript.Tree.cost,UniqueProbeTranscript.Tree.trace,empty] using congrArg Nat.succ ih

theorem slice_attained (n : ℕ) :
    (examine (addresses n)).cost empty=2^n ∧ ∀A,(examine (addresses n)).run A=slice A n := by
  refine ⟨(examine_empty _).trans (addresses_length _),fun A=>?_⟩
  apply Bool.eq_iff_iff.mpr
  simp [examine_answers,List.any_eq_true,mem_addresses,OraclePhysical.slice_iff]

/-- The leaves expose an arbitrary finite output file. All external queries
occur in the common decision tree before the leaf is reached. -/
inductive Builder where
  | output (data : Word)
  | ask (address : Word) (next : Bool→Builder)

def Builder.data : Builder→Oracle→Word
  | .output w,_=>w
  | .ask q k,A=>(k (A q)).data A

def Builder.visits : Builder→Oracle→List Word
  | .output _,_=>[]
  | .ask q k,A=>q::(k (A q)).visits A

def Builder.observe (f : Word→Bool) : Builder→Reader
  | .output w=>.leaf (f w)
  | .ask q k=>.ask q (fun b=>Builder.observe f (k b))

theorem Builder.observation (B : Builder) (f : Word→Bool) (A : Oracle) :
    (B.observe f).run A=f (B.data A) ∧ ((B.observe f).trace A).map Prod.fst=B.visits A := by
  induction B with
  | output=>exact ⟨rfl,rfl⟩
  | ask q k ih=>
    simpa only [Builder.observe,Builder.data,Builder.visits,UniqueProbeTranscript.Tree.run,
      UniqueProbeTranscript.Tree.trace,List.map_cons,List.cons.injEq,true_and] using ih (A q)

def allThrough : ℕ→Finset Word
  | 0=>words 0
  | n+1=>allThrough n ∪ words (n+1)

theorem mem_allThrough (n : ℕ) (w : Word) : w∈allThrough n ↔ w.length≤n := by
  induction n with
  | zero=>simp [allThrough,OraclePhysical.mem_words]
  | succ n ih=>simp only [allThrough,Finset.mem_union,ih,OraclePhysical.mem_words]; omega

theorem allThrough_card (n : ℕ) : (allThrough n).card+1=2^(n+1) := by
  induction n with
  | zero=>simp [allThrough,OraclePhysical.words_card]
  | succ n ih=>
    have apart : Disjoint (allThrough n) (words (n+1)) := Finset.disjoint_left.mpr (fun w h t=>by
      have := (mem_allThrough n w).mp h
      have := (OraclePhysical.mem_words _ w).mp t
      omega)
    rw [allThrough,Finset.card_union_of_disjoint apart,OraclePhysical.words_card,pow_succ 2 (n+1)]
    omega

/-- Even a builder that outputs only the right vector of presence flags,
in the agreed positions, must inspect every word through N on empty memory. -/
theorem construction_cost (B : Builder) (N : ℕ)
    (flags : ∀A : Oracle,Sparse A → ∀n≤N,(B.data A)[offset n]?=some (slice A n)) :
    2^(N+1)-1≤(B.visits empty).length := by
  have sub : allThrough N ⊆ (B.visits empty).toFinset := by
    intro w hw
    have size := (mem_allThrough N w).mp hw
    let f (ys : Word) := ys[offset w.length]?.getD false
    have read := slice_visited (B.observe f) w.length (fun A h=>by
      rw [(B.observation f A).1]
      simp [f,flags A h _ size]) w rfl
    rw [(B.observation f empty).2] at read
    exact List.mem_toFinset.mpr read
  have lower := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  have eq := allThrough_card N
  omega

end PhysicalPnp.OracleDirectory
