import PhysicalPnp.EqualityChainCutNames

/-! A full materialized logical cut, in publicly specified clause/variable
addresses. Four padded integer coordinates cover every selector source spin.
The writer enumerates their Cartesian product directly; it does not need
to sort or invert the compiler's numerical spin permutations. -/

namespace PhysicalPnp.EqualityChainCut
open LocalReferenceSpin (Formula Spin Factor)
open WarmEqualityChain (formula)
open private chain_short Short from PhysicalPnp.EqualityChainCutNames
open private occurrences_length from PhysicalPnp.LocalReferenceSpin
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

structure Address where
  tag : Fin 10
  x : ℕ
  y : ℕ
  z : ℕ
  port : ℕ

/-- Independent tag values distinguish gauge, three horizontal spin roles
and six vertical gate roles. Zero pads unused coordinates. -/
def address (F : Formula d) : Name F → Address
  | .gauge r c => ⟨0,r,c,0,0⟩
  | .horizontal (.inl s) col => ⟨1,s,col,0,0⟩
  | .horizontal (.inr (.inl ⟨i,k⟩)) col => ⟨2,i,k,col,0⟩
  | .horizontal (.inr (.inr ⟨c,k⟩)) col => ⟨3,c,k,col,0⟩
  | .vertical r (.switchBond i) p => ⟨4,r,i,0,p⟩
  | .vertical r (.wireBond i k) p => ⟨5,r,i,k,p⟩
  | .vertical r (.lock i) p => ⟨6,r,i,0,p⟩
  | .vertical r (.seed c) p => ⟨7,r,c,0,p⟩
  | .vertical r (.gate ⟨c,k⟩) p => ⟨8,r,c,k,p⟩
  | .vertical r (.guard c) p => ⟨9,r,c,0,p⟩

def mark (a : Address) : Bool :=
  if a.tag=0 then false else if a.tag.val≤2 then true else
  if a.tag=3 then a.y==1 else if a.tag.val≤6 then decide (a.port<2) else
  if a.tag=7 then false else if a.tag=8 then
    (if a.port=0 then a.z==1 else if a.port=1 then true else a.z==0)
  else (a.port==0) || ((a.port==1) && decide (a.y<2))

theorem mark_eq (F : Formula d) (u : Name F) : mark (address F u)=named F u := by
  cases u with
  | gauge r c => rfl
  | horizontal s col => rcases s with i | (⟨i,k⟩ | ⟨c,k⟩) <;> rfl
  | vertical r f p =>
    cases f with
    | switchBond i | wireBond i k | lock i | seed c | guard c => fin_cases p <;> rfl
    | gate o => rcases o with ⟨c,k⟩; fin_cases p <;> rfl

def span (n : ℕ) := 32*(n+2)
def Fits (B : ℕ) (a : Address) := a.x<B ∧ a.y<B ∧ a.z<B ∧ a.port<B

theorem fits (n : ℕ) (b : Bool) (u : Name (formula n b)) : Fits (span n) (address _ u) := by
  let F := formula n b
  have len : F.length=2*n+2 := WarmEqualityChain.clauses n b
  have lit : LocalReferenceSpin.literalCount F=4*n+2 := WarmEqualityChain.literals n b
  have rows : PlanarVerifierReadout.rows F=14*n+12 := by rw [PlanarVerifierReadout.rows,LocalReferenceSpin.spin_count,len,lit]; omega
  have cols : PlanarVerifierReadout.columns F=16*n+13 := by rw [PlanarVerifierReadout.columns,LocalReferenceSpin.factor_count,len,lit]; omega
  have uses (i : Fin (n+1)) : (LocalReferenceSpin.uses F i).length≤4*n+2 :=
    (List.length_filter_le ..).trans_eq ((occurrences_length F).trans lit)
  have size (c : LocalReferenceSpin.ClauseId F) : F[c].length≤2 := by
    rcases chain_short n b c with ⟨x,h⟩ | ⟨i,j,s,h⟩
    · change (formula n b)[c].length≤2
      rw [h]; simp
    · change (formula n b)[c].length≤2
      rw [h]; simp
  change Name F at u
  change Fits (span n) (address F u)
  cases u with
  | gauge r c =>
    have hr := r.isLt; have hc := c.isLt
    dsimp [Fits,address,span]; omega
  | horizontal s col =>
    have hc := col.isLt
    rcases s with j | (⟨i,k⟩ | ⟨c,k⟩)
    · have hj := j.isLt
      dsimp [Fits,address,span]; omega
    · have hi := i.isLt; have hk := k.isLt; have hu := uses i
      dsimp [Fits,address,span]; omega
    · have hi := c.isLt; have hk := k.isLt; have hu := size c
      dsimp [Fits,address,span]; omega
  | vertical r f p =>
    have hr := r.isLt; have hp := p.isLt
    cases f with
    | switchBond i | lock i | seed i | guard i =>
      have hi := i.isLt
      dsimp [Fits,address,span]; omega
    | wireBond i k =>
      have hi := i.isLt; have hk := k.isLt; have hu := uses i
      dsimp [Fits,address,span]; omega
    | gate o =>
      obtain ⟨c,k⟩ := o
      have hi := c.isLt; have hk := k.isLt; have hu := size c
      dsimp [Fits,address,span]; omega

structure Filled (α : Type*) where
  data : α
  work : ℕ

/-- Materialize each child once. The fixed list/vector scan allowance includes
traversing the returned records, collecting their data, and adding their costs. -/
def batch (n : ℕ) (f : Fin n → Filled A) : Filled (Vector A n) :=
  let results := Vector.ofFn f
  ⟨results.map Filled.data,1+5*n+(results.toList.map Filled.work).sum⟩

theorem batch_get (n : ℕ) (f : Fin n → Filled A) (i : Fin n) :
    (batch n f).data[i] = (f i).data := by simp [batch]

theorem batch_getNat (n : ℕ) (f : Fin n → Filled A) (i : ℕ) (hi : i<n) :
    (batch n f).data[i] = (f ⟨i,hi⟩).data := batch_get n f ⟨i,hi⟩

def batchCharge (n c : ℕ) := 1+n*(5+c)

theorem batch_work (n : ℕ) (f : Fin n → Filled A) (k : ℕ) (h : ∀i,(f i).work=k) :
    (batch n f).work=batchCharge n k := by
  simp [batch,batchCharge,List.map_ofFn,Function.comp_def,h,Nat.mul_add,Nat.mul_comm,Nat.add_assoc]

abbrev Sheet (B : ℕ) := Vector (Vector (Vector (Vector (Vector Bool B) B) B) B) 10

def table (B : ℕ) : Filled (Sheet B) :=
  batch 10 fun tag => batch B fun x => batch B fun y => batch B fun z => batch B fun p =>
    ⟨mark ⟨tag,x,y,z,p⟩,16⟩

def read (t : Sheet B) (a : Address) (h : Fits B a) : Bool :=
  let tags := t[a.tag]
  let xs := tags[a.x]'h.1
  let ys := xs[a.y]'h.2.1
  let zs := ys[a.z]'h.2.2.1
  zs[a.port]'h.2.2.2

theorem table_read (B : ℕ) (a : Address) (h : Fits B a) : read (table B).data a h = mark a := by
  obtain ⟨tag,x,y,z,p⟩ := a
  obtain ⟨hx,hy,hz,hp⟩ := h
  simp only [table,read,batch_get,batch_getNat]

theorem table_exact (n : ℕ) (b : Bool) (u : Name (formula n b)) : let F := formula n b
    read (table (span n)).data (address F u) (fits n b u) =
      sourceCandidate F (fun _ => true) (IsingSelectorRecords.vertex F (location F u)) := by
  dsimp only
  rw [named_correct,table_read,mark_eq]

/-- The writer fills 10 B⁴ bits. The charged records include the four
nested coordinate loops as well as the Boolean predicate at each address. -/
theorem table_work (B : ℕ) : (table B).work =
    batchCharge 10 (batchCharge B (batchCharge B (batchCharge B (batchCharge B 16)))) := by
  apply batch_work
  intro _
  apply batch_work
  intro _
  apply batch_work
  intro _
  apply batch_work
  intro _
  exact batch_work _ _ _ (fun _=>rfl)

theorem work_bound (B : ℕ) : (table B).work≤ 300*(B+1)^4 := by
  rw [table_work]
  unfold batchCharge
  ring_nf
  omega

private theorem clauses_fit (F : Formula d) : F.length < (HistoryCNF.serialize F).length := by
  have frames {α : Type} (emit : α→Word) (L : List α) : L.length < (frame emit L).length := by
    induction L with
    | nil => simp [frame]
    | cons a l ih => simp only [frame,List.length_cons,List.length_append]; omega
  simpa only [HistoryCNF.serialize,emitFormula,Std.Sat.CNF.relabel,List.length_map] using
    frames (frame emitLiteral) (F.relabel Fin.val)

theorem raw_work (n : ℕ) (b : Bool) : (table (span n)).work ≤ 300*(32*((raw n b).length+2)+1)^4 := by
  have c := clauses_fit (formula n b)
  rw [WarmEqualityChain.clauses] at c
  have bound : n≤(raw n b).length := by change n≤(HistoryCNF.serialize (formula n b)).length; omega
  exact (work_bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [span]; omega) 4))

/-- Interpret the clause-addressed bits on the actual routed verifier.
The output table itself is in the logical source address space. -/
def unpack (n : ℕ) (b : Bool) (t : Sheet (span n)) : IsingTwoTrackVerifier.State (formula n b) :=
  let F := formula n b
  IsingListPatch.lift (IsingTwoTrackVerifier.source F) fun v =>
    let u := (location F).symm ((IsingSelectorRecords.vertex F).symm v)
    read t (address F u) (fits n b u)

theorem unpack_table (n : ℕ) (b : Bool) :
    unpack n b (table (span n)).data = candidate (formula n b) (fun _ => true) := by
  rw [← source_lift]
  unfold unpack
  apply congrArg (IsingListPatch.lift _)
  funext i
  have h := table_exact n b ((location _).symm ((IsingSelectorRecords.vertex _).symm i))
  simpa only [Equiv.apply_symm_apply] using h

theorem table_score (n : ℕ) (b : Bool) :
    IsingImprovement.weight (formula n b) (unpack n b (table (span n)).data) =
      if b then -2 else 2 := by
  rw [unpack_table,candidate_weight,chain_violations]
  cases b <;> decide

/-- Read the endpoint and index from the raw word, then materialize the
source mask on acceptance. The counter charges input bit probes plus the
word/vector operations of the writer. -/
def materialize (w : Word) : Filled (Option ((n : ℕ) × Sheet (span n))) :=
  let req := request w
  match req.1 with
  | none => ⟨none,req.2⟩
  | some n =>
    let t := table (span n)
    ⟨some ⟨n,t.data⟩,req.2+t.work⟩

theorem materialize_yes (n : ℕ) : (materialize (raw n true)).data = some ⟨n,(table (span n)).data⟩ := by
  rw [materialize,request_raw]; rfl

theorem materialize_no (n : ℕ) : materialize (raw n false) = ⟨none,8⟩ := by
  rw [materialize,request_raw]; rfl

theorem materialize_work (n : ℕ) (b : Bool) : let L := (raw n b).length
    (materialize (raw n b)).work ≤ L+300*(32*(L+2)+1)^4 := by
  have req := request_reads n b
  have write := raw_work n b
  rw [request_raw] at req
  dsimp only
  cases b
  · rw [materialize_no]; exact req.trans (Nat.le_add_right ..)
  · rw [materialize,request_raw]; exact Nat.add_le_add req write

end PhysicalPnp.EqualityChainCut
