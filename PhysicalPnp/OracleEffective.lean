import PhysicalPnp.OracleEffectiveStage

/-! One executable sparse tail for all finite polynomial-clocked oracle
machines. Evaluation stops as soon as the requested length is frozen.
The cost of constructing this memory is not bounded by the reader's
clock. Short observed marks are supplied as an ordinary finite list. -/
namespace PhysicalPnp.OracleEffective

open OraclePhysical

def stages (B : ℕ) (marks : List Word) : ℕ→Prefix
  | 0=>⟨B,fun _=>none⟩
  | i+1=>stage B marks (Nat.unpair i).1 (stages B marks i)

theorem grows (B : ℕ) (marks : List Word) (i : ℕ) :
    (stages B marks i).limit<(stages B marks (i+1)).limit :=
  (stage_spec B marks (Nat.unpair i).1 (stages B marks i)).1.trans_le
    (stage_spec B marks (Nat.unpair i).1 (stages B marks i)).2.1

theorem frozen (B : ℕ) (marks : List Word) (i : ℕ) :
    Extends (stages B marks i) (limitRead (stages B marks)) :=
  limit_frozen _ (grows B marks) (fun j=>(stage_spec B marks (Nat.unpair j).1 (stages B marks j)).2.2.1) i

/-- At most 'fuel' further stages; a cutoff can skip many future input
lengths when a simulated reader requested a long address. -/
def stopAt (B : ℕ) (marks : List Word) (wanted : ℕ) : ℕ→ℕ→Prefix→Prefix
  | 0,_,p=>p
  | fuel+1,i,p=>if wanted≤p.limit then p
    else stopAt B marks wanted fuel (i+1) (stage B marks (Nat.unpair i).1 p)

private theorem stopped_read (B : ℕ) (marks : List Word) (w : Word) (fuel i : ℕ) (budget : w.length ≤ i + fuel) :
    (stopAt B marks w.length fuel i (stages B marks i)).read w=limitRead (stages B marks) w := by
  induction fuel generalizing i with
  | zero=>
    exact (frozen B marks i w ((by simpa using budget : w.length ≤ i).trans (stage_number_le _ (grows B marks) i))).symm
  | succ fuel ih=>
    by_cases within : w.length≤(stages B marks i).limit
    · simpa only [stopAt,if_pos within] using (frozen B marks i w within).symm
    · simp only [stopAt,if_neg within]
      exact ih (i+1) (by omega)

def tail (B : ℕ) (marks : List Word) (w : Word) :=
  (stopAt B marks w.length w.length 0 (stages B marks 0)).read w

theorem tail_eq (B : ℕ) (marks : List Word) : tail B marks=limitRead (stages B marks) := by
  funext w
  exact stopped_read B marks w w.length 0 (by omega)

def effective (B : ℕ) (marks : List Word) : Oracle :=
  overlay B (fun w=>marks.contains w) (tail B marks)

theorem prefix_read (B : ℕ) (marks : List Word) (w : Word) (short : w.length≤B) :
    effective B marks w=marks.contains w := if_pos short

theorem sparseAbove (B : ℕ) (marks : List Word) : SparseAbove B (effective B marks) := by
  intro u v long eq hu hv
  apply limit_sparse (stages B marks) u v eq
  · simpa only [effective,overlay,if_neg (Nat.not_le.mpr long),tail_eq] using hu
  · simpa only [effective,overlay,if_neg (Nat.not_le.mpr (eq ▸ long)),tail_eq] using hv

theorem sparse_empty (B : ℕ) : Sparse (effective B []) := by
  intro u v eq hu hv
  by_cases long : B<u.length
  · exact sparseAbove B [] u v long eq hu hv
  · rw [prefix_read B [] u (by omega)] at hu
    contradiction

theorem stage_error (B : ℕ) (marks : List Word) (j : ℕ) :
    let i:=(Nat.unpair j).1
    let n:=inputLength i (stages B marks j)
    (reader i n).run (effective B marks)≠language (effective B marks) (unary n) := by
  let s:=stages B marks
  let i:=(Nat.unpair j).1
  let n:=inputLength i (s j)
  have proof:=stage_spec B marks i (s j)
  have limit : B≤(s j).limit :=
    (strictMono_nat_of_lt_succ (grows B marks)).monotone (Nat.zero_le j)
  have long : B<n := limit.trans_lt proof.1
  have stays : Extends (stage B marks i (s j)) (tail B marks) := by
    rw [tail_eq]
    exact frozen B marks (j+1)
  have wrong:=(proof.2.2.2 (tail B marks) stays).2
  change (reader i n).run (effective B marks)≠language (effective B marks) (unary n)
  simpa only [trial,supply_run,effective,unary_language,overlay_slice B _ _ n long] using wrong

/-- The same explicit memory produces mistakes at arbitrarily large
lengths for every fixed finite table and every ordinary polynomial clock. -/
theorem cofinal_error (B : ℕ) (marks : List Word) (i lower : ℕ) :
    ∃n>lower,(reader i n).run (effective B marks)≠language (effective B marks) (unary n) := by
  let j:=Nat.pair i lower
  have fresh:=(stage_spec B marks i (stages B marks j)).1
  refine ⟨_,((Nat.right_le_pair i lower).trans (stage_number_le _ (grows B marks) j)).trans_lt fresh,?_⟩
  simpa only [j,Nat.unpair_pair] using stage_error B marks j

theorem all_clocks (B : ℕ) (marks : List Word) (M : Native.Code) (p : Polynomial ℕ) (lower : ℕ) :
    ∃n>lower,(Native.tree M (p.eval n) (unary n) []).run (effective B marks)≠
      language (effective B marks) (unary n) := by
  obtain ⟨i,hi⟩:=Catalog.semantic_onto (M,0,p)
  have machine : (Catalog.entry i).1=M := congrArg Prod.fst hi
  have clock : Catalog.poly (Catalog.entry i).2.2=p := congrArg (fun v=>v.2.2) hi
  obtain ⟨n,large,error⟩:=cofinal_error B marks i lower
  exact ⟨n,large,by simpa only [reader,←Catalog.eval_poly,clock,machine] using error⟩

theorem separates (B : ℕ) (marks : List Word) :
    Native.InNP (effective B marks) (language (effective B marks)) ∧
    ¬Native.InP (effective B marks) (language (effective B marks)) := by
  refine ⟨Native.native_verifier _,?_⟩
  rintro ⟨M,p,correct⟩
  obtain ⟨n,_,error⟩:=all_clocks B marks M p 0
  exact error (by simpa only [unary,List.length_replicate] using correct (unary n))

end PhysicalPnp.OracleEffective
