import PhysicalPnp.OraclePhysical
import PhysicalPnp.IsingLocalHierarchy
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finsupp.Encodable

/-! Diagonalize with one sparse memory for all lengths and clocks.
The truncation lemma also covers cost promises that hold on the final
oracle alone. No reader may receive a fresh advice word at each input
length unless that entire strategy was included in the enumerated family. -/
namespace PhysicalPnp.OraclePhysical

open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

private noncomputable def next (p : Prefix) (r : ℕ→Reader) (small : Short r) :=
  Classical.choose (extend_stage p r small)

private noncomputable def stages (seed : Prefix) (r : ℕ→ℕ→Reader) (small : ∀i,Short (r i)) : ℕ→Prefix
  | 0=>seed
  | j+1=>next (stages seed r small j) (r (Nat.unpair j).1) (small _)

private theorem step_spec (seed : Prefix) (r : ℕ→ℕ→Reader) (small : ∀i,Short (r i)) (j : ℕ) :
    let p:=stages seed r small j
    let t:=stages seed r small (j+1)
    let machine:=r (Nat.unpair j).1
    p.limit<t.limit ∧ Extends p t.read ∧
    ∃n>p.limit,n≤t.limit ∧ ∀a : Oracle,Extends t a →
      (machine n).trace a=(machine n).trace p.read ∧ (machine n).run a≠slice a n :=
  Classical.choose_spec (extend_stage (stages seed r small j) (r (Nat.unpair j).1) (small _))

/-- After as many strict prefix extensions as an address has bits, that
address is fixed. This evaluator uses only the supplied finite stages. -/
def limitRead (s : ℕ→Prefix) (w : Word) := (s w.length).read w

theorem stage_number_le (s : ℕ→Prefix) (grow : ∀j,(s j).limit<(s (j+1)).limit) (j : ℕ) :
    j≤(s j).limit := by
  induction j with
  | zero=>exact Nat.zero_le _
  | succ j ih=>exact Nat.succ_le_of_lt (ih.trans_lt (grow j))

theorem limit_frozen (s : ℕ→Prefix) (grow : ∀j,(s j).limit<(s (j+1)).limit)
    (preserve : ∀j,Extends (s j) (s (j+1)).read) (j : ℕ) : Extends (s j) (limitRead s) := by
  have strict : StrictMono (fun i=>(s i).limit) := strictMono_nat_of_lt_succ grow
  have later (i m : ℕ) (h : i≤m) : Extends (s i) (s m).read := by
    induction m,h using Nat.le_induction with
    | base=>intro w hw; rfl
    | succ m h ih=>
      intro w hw
      exact (preserve m w (hw.trans (strict.monotone h))).trans (ih w hw)
  intro w hw
  rcases le_total j w.length with h|h
  · exact later j w.length h w hw
  · exact (later w.length j h w (stage_number_le s grow _)).symm

theorem limit_sparse (s : ℕ→Prefix) : Sparse (limitRead s) := by
  intro u v eq hu hv
  change (s u.length).read u=true at hu
  change (s v.length).read v=true at hv
  rw [eq] at hu
  exact (s v.length).sparse u v eq hu hv

theorem fixed_extension (seed : Prefix) (r : ℕ→ℕ→Reader) (small : ∀i,Short (r i)) :
    ∃a : Oracle,Sparse a ∧ Extends seed a ∧
      ∀i lower : ℕ,∃n>lower,(r i n).run a≠language a (unary n) := by
  let s:=stages seed r small
  have grow (j : ℕ) : (s j).limit<(s (j+1)).limit := (step_spec seed r small j).1
  have frozen:=limit_frozen s grow (fun j=>(step_spec seed r small j).2.1)
  refine ⟨limitRead s,limit_sparse s,frozen 0,?_⟩
  intro i lower
  let j:=Nat.pair i lower
  obtain ⟨n,hn,_,preserve⟩ := (step_spec seed r small j).2.2
  have hit:=(preserve _ (frozen (j+1))).2
  refine ⟨n,((Nat.right_le_pair i lower).trans (stage_number_le s grow j)).trans_lt hn,?_⟩
  simpa [j] using hit

/-- Fuel is spent only on addressed reads. A leaf at exactly the budget
is still returned normally. -/
def clip : ℕ→Reader→Reader
  | _,.leaf answer=>.leaf answer
  | 0,.ask _ _=>.leaf false
  | k+1,.ask q children=>.ask q (fun b=>clip k (children b))

theorem clip_cost (k : ℕ) (r : Reader) (a : Oracle) : (clip k r).cost a≤k := by
  induction k generalizing r with
  | zero=>cases r <;> rfl
  | succ k ih=>
    cases r with
    | leaf ans=>exact Nat.zero_le _
    | ask q child=>
      simpa [clip,UniqueProbeTranscript.Tree.cost,UniqueProbeTranscript.Tree.trace] using
        Nat.succ_le_succ (ih (child (a q)))

theorem clip_run (k : ℕ) (r : Reader) (a : Oracle) (fits : r.cost a≤k) : (clip k r).run a=r.run a := by
  induction k generalizing r with
  | zero=>
    cases r with
    | leaf ans=>rfl
    | ask q child=>simp [UniqueProbeTranscript.Tree.cost,UniqueProbeTranscript.Tree.trace] at fits
  | succ k ih=>
    cases r with
    | leaf ans=>rfl
    | ask q child=>
      exact ih (child (a q)) (Nat.le_of_succ_le_succ fits)

theorem fresh_length (p : Polynomial ℕ) (lower : ℕ) : ∃n>lower,p.eval n<2^n := by
  have growth : ∃C d : ℕ,∀n : ℕ,1≤n → p.eval n≤C*n^d := by
    induction p using Polynomial.induction_on' with
    | monomial k c=>exact ⟨c,k,fun n _=>by simp⟩
    | add p q hp hq=>
      obtain ⟨C,d,bp⟩:=hp
      obtain ⟨D,e,bq⟩:=hq
      refine ⟨C+D,max d e,fun n hn=>?_⟩
      rw [Polynomial.eval_add,Nat.add_mul]
      exact Nat.add_le_add ((bp n hn).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hn (le_max_left ..))))
        ((bq n hn).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right hn (le_max_right ..))))
  obtain ⟨C,d,cap⟩:=growth
  obtain ⟨N,big⟩:=Filter.eventually_atTop.mp (pow_dominates C d)
  let n:=max lower N+1
  have previous : lower<n := (le_max_left ..).trans_lt (Nat.lt_succ_self _)
  have grown : N≤n := (le_max_right ..).trans (Nat.le_succ _)
  exact ⟨n,previous,(cap n (Nat.succ_pos _)).trans_lt (big n grown)⟩

theorem polynomial_short (r : ℕ→Reader) (p : Polynomial ℕ) : Short (fun n=>clip (p.eval n) (r n)) := by
  intro lower
  obtain ⟨n,fresh,larger⟩:=fresh_length p lower
  exact ⟨n,fresh,fun a=>(clip_cost _ _ a).trans_lt larger⟩

/-- Codes may perform arbitrary computation between reads. The price here
is the number of one-word queries. A correct reader for this memory must
exceed each fixed polynomial at arbitrarily large unary lengths. -/
theorem defeats_with_prefix (seed : Prefix) (reader : ℕ→ℕ→Reader) :
    ∃a : Oracle,Sparse a ∧ Extends seed a ∧ ∀i (p : Polynomial ℕ) (lower : ℕ),∃n>lower,
      (reader i n).run a≠language a (unary n) ∨ p.eval n<(reader i n).cost a := by
  classical
  letI : Countable (Polynomial ℕ) := by
    letI : Countable (AddMonoidAlgebra ℕ ℕ) := (inferInstance : Countable (ℕ→₀ℕ))
    exact (Polynomial.toFinsupp_injective (R:=ℕ)).countable
  obtain ⟨clocks,allClocks⟩:=exists_surjective_nat (Polynomial ℕ)
  let timed (j n : ℕ) := clip ((clocks (Nat.unpair j).2).eval n) (reader (Nat.unpair j).1 n)
  obtain ⟨a,sparse,frozen,against⟩:=fixed_extension seed timed
    (fun j=>polynomial_short _ (clocks (Nat.unpair j).2))
  refine ⟨a,sparse,frozen,?_⟩
  intro i p lower
  obtain ⟨c,hc⟩:=allClocks p
  obtain ⟨n,hn,mistake⟩:=against (Nat.pair i c) lower
  simp only [timed,Nat.unpair_pair,hc] at mistake
  refine ⟨n,hn,?_⟩
  by_cases small : (reader i n).cost a≤p.eval n
  · exact Or.inl (clip_run _ _ _ small ▸ mistake)
  · exact Or.inr (Nat.lt_of_not_ge small)

theorem defeats_enumeration (reader : ℕ→ℕ→Reader) :
    ∃a : Oracle,Sparse a ∧ ∀i (p : Polynomial ℕ) (lower : ℕ),∃n>lower,
      (reader i n).run a≠language a (unary n) ∨ p.eval n<(reader i n).cost a := by
  obtain ⟨a,sparse,_,hard⟩:=defeats_with_prefix ⟨0,fun _=>none⟩ reader
  exact ⟨a,sparse,hard⟩

end PhysicalPnp.OraclePhysical
