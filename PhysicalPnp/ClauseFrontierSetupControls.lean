import PhysicalPnp.ClauseFrontierSetupRaw
import PhysicalPnp.ClauseFrontierDefaultOrderGrowth
import PhysicalPnp.ClauseFrontierAffineCliqueRaw

/-! The same literal binary inputs support two directly compared searches.
The affine reader's polynomial includes parsing, scope discovery, Gaussian
work, and verification of the dense witness on the complete input CNF. -/
namespace PhysicalPnp.ClauseFrontierSetup

open Std.Sat (CNF)
open ClauseLocalAffine (affineTest)
open ClauseLocalBlocks (Narrow ByScopeAffine fiber scope)
open ClauseFrontierAffine (known exposed residual)
open LocalReferenceSpin (Formula)

/-- At most four exposed coordinates give a single polynomial in the
original bit length, including preprocessing and all Gaussian calls. -/
theorem four_cost (L : ℕ) : totalCost L 4≤1000000*(L+1)^4 := by
  unfold totalCost publicCost ClauseFrontierAffine.Work.budget
    ClauseLocalAffineWork.gaussianBound ClauseLocalAffineWork.pivotBound
  ring_nf
  omega

theorem four_raw (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (four : (exposed p.formula).length≤4) : (raw w).work≤1000000*(w.length+1)^4 := by
  apply (raw_work w p parsed).trans
  apply le_trans _ (four_cost _)
  exact Nat.add_le_add_left (ClauseFrontierAffine.Work.budget_mono _ le_rfl four le_rfl) _

theorem mixed_quartic (n : ℕ) (ans : Bool) (f : Fin (ClauseFrontierAffine.Mixed.width n) ↪ ℕ) (w : Word)
    (parsed : HistoryCNF.parse w=some ((ClauseFrontierAffine.Mixed.formula n ans).relabel f)) :
    (raw w).work≤1000000*(w.length+1)^4 := by
  let F := ClauseFrontierAffine.Mixed.formula n ans
  let p := SpectralRawFormula.pack (F.relabel f)
  obtain ⟨e,rename,_⟩ := ClauseOccurrenceQuotient.packing_names F (ClauseFrontierAffine.Mixed.full n ans) f
  exact four_raw w p (by simp [SpectralRawFormula.parse,parsed,p,F])
    (rename ▸ ClauseFrontierAffine.Mixed.renamed_exposed n ans e.toEmbedding)

theorem clique_quartic (m : ℕ) (ans : Bool) (f : Fin (ClauseFrontierAffine.Clique.sites m) ↪ ℕ) (w : Word)
    (parsed : HistoryCNF.parse w=some ((ClauseFrontierAffine.Clique.formula m ans).relabel f)) :
    (raw w).work≤1000000*(w.length+1)^4 := by
  let F := ClauseFrontierAffine.Clique.formula m ans
  let p := SpectralRawFormula.pack (F.relabel f)
  obtain ⟨e,rename,_⟩ := ClauseOccurrenceQuotient.packing_names F (ClauseFrontierAffine.Clique.full m ans) f
  exact four_raw w p (by simp [SpectralRawFormula.parse,parsed,p,F])
    (rename ▸ ClauseFrontierAffine.Clique.exposed_count m ans e.toEmbedding)

theorem none_exposed (F : Formula n) (small : Narrow F) (aff : ByScopeAffine F) :
    exposed F=[] := by
  have all (c) (hc : c∈F) : known F (scope c)=true := by
    let s := scope c
    let h := small c hc
    have mounted := (ClauseLocalBlocks.group_mem F _).mpr
      ⟨s,(ClauseLocalBlocks.key_mem F s).mpr ⟨c,hc,rfl⟩,h,rfl⟩
    rw [known,dif_pos h,ClauseLocalAffine.affineTest_iff]
    exact ClauseLocalBlocks.groups_affine F aff _ mounted
  have empty : residual F=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c mem
    obtain ⟨hc,unknown⟩ := (ClauseFrontierAffine.residual_mem F c).mp mem
    rw [all c hc] at unknown
    contradiction
  simp [exposed,empty]

private theorem with_directory (F : Formula n) (small : Narrow F) (aff : ByScopeAffine F) :
    Narrow (F++FixedSearch.Positive.pad n) ∧ ByScopeAffine (F++FixedSearch.Positive.pad n) := by
  constructor
  · have tiny : Narrow (FixedSearch.Positive.pad n) := ClauseLocalBlocks.width_three _ (by
      simp [FixedSearch.Positive.pad,FixedSearch.Positive.taut,List.mem_ofFn])
    intro c present
    exact (List.mem_append.mp present).elim (small c) (tiny c)
  · intro s
    have eq (x : Fin n→Bool) : (fiber (F++FixedSearch.Positive.pad n) s).eval x=(fiber F s).eval x := by
      have taut : (fiber (FixedSearch.Positive.pad n) s).eval x=true := by
        exact List.all_eq_true.mpr (fun c hc=>(List.all_eq_true.mp (FixedSearch.Positive.pad_accepted x))
          c (List.mem_filter.mp hc).1)
      change CNF.eval x (List.filter _ (F++FixedSearch.Positive.pad n))=_
      rw [List.filter_append]
      rw [show CNF.eval x (_++_)=(_ && _) from List.all_append]
      change ((fiber F s).eval x && (fiber (FixedSearch.Positive.pad n) s).eval x)=_
      rw [taut,Bool.and_true]
    intro x y z hx hy hz
    dsimp only at hx hy hz ⊢
    rw [eq] at hx hy hz ⊢
    exact aff _ _ _ _ hx hy hz

theorem default_exposed (n : ℕ) : exposed (ClauseFrontier.DefaultOrder.prepared n).formula=[] := by
  let old := ClauseFrontier.ProjectionRun.source n
  let name := (ClauseFrontier.DefaultOrder.numbering n).toEmbedding
  have thin : Narrow old := ClauseOverlapLadder.narrow _ _
  have closed : ByScopeAffine old := ClauseOverlapLadder.by_scope_affine _ _
  obtain ⟨sc,ac⟩ := with_directory (old.relabel name)
    ((ClauseLocalBlocks.small_rename name old).mpr thin)
    ((ClauseLocalBlocks.affine_rename name old).mpr closed)
  let co : Fin (ClauseFrontier.DefaultOrder.size n) ↪ Fin (ClauseFrontier.DefaultOrder.prepared n).names.length :=
    ⟨FixedSearch.Padded.coordinate,fun _ _ h=>Fin.ext
      (congrArg (fun j : Fin (ClauseFrontier.DefaultOrder.prepared n).names.length=>j.val) h)⟩
  let F := ClauseFrontier.DefaultOrder.formula n
  exact none_exposed _ ((ClauseLocalBlocks.small_rename co F).mpr sc)
    ((ClauseLocalBlocks.affine_rename co F).mpr ac)

theorem default_upper (n : ℕ) :
    (raw (ClauseFrontier.DefaultOrder.file n)).work≤1000000*((ClauseFrontier.DefaultOrder.file n).length+1)^4 ∧
      (ClauseFrontierAffine.projected (ClauseFrontier.DefaultOrder.prepared n).formula).tested≤1 := by
  have empty := default_exposed n
  exact ⟨four_raw _ _ (ClauseFrontier.DefaultOrder.parsed n) (by simp [empty]),
    (ClauseFrontierAffine.exposed_budget _).trans_eq (by simp [empty])⟩

/-- Both bounds apply to the very same binary word, for every CNF merge cap. -/
theorem default_comparison (C d : ℕ) :
    ∃k>0,∃start : ℕ,∀m≥start,let n := ClauseFrontier.arity k m
      (∀cap : Option ℕ,C*((ClauseFrontier.DefaultOrder.file n).length+1)^d <
        ClauseFrontier.headers (ClauseFrontier.DefaultOrder.actual cap n)) ∧
      (raw (ClauseFrontier.DefaultOrder.file n)).work≤1000000*((ClauseFrontier.DefaultOrder.file n).length+1)^4 ∧
      (ClauseFrontierAffine.projected (ClauseFrontier.DefaultOrder.prepared n).formula).tested≤1 := by
  obtain ⟨k,hk,N,large⟩ := ClauseFrontier.DefaultOrder.executed_growth C d
  exact ⟨k,hk,N,fun m hm=>⟨large m hm,default_upper _⟩⟩

end PhysicalPnp.ClauseFrontierSetup
