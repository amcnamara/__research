import PhysicalPnp.AnchoredWordCNFWork
import PhysicalPnp.AnchoredWordRaw
import PhysicalPnp.ClauseSparseEliminateRaw

/-! Apply a public Davis–Putnam sweep before constructing the anchored
mesh. The remaining word represents an extendible residual assignment.
The saved elimination frames recover a model on the original names. -/
namespace PhysicalPnp.AnchoredWordProjection

open AnchoredWord (Ban Valid)
open AnchoredWordCNF (Loaded collect)
open AnchoredWordCNF.Work (rows)
open ClauseEnergyPolynomial (Meter)
open ClauseSparseEliminate (Reduced)
open Set

/-- The two metered stages share the parsed data and the computed residual. -/
def report (h : ℕ) (w : Word) : Meter (Option Loaded) :=
  let source := ClauseSparseEliminate.raw w
  match source.value with
  | none => ⟨none,source.work+1⟩
  | some r =>
    let out := rows h r.pass.residual
    ⟨out.value.map (Sigma.mk r.input.names.length), source.work+out.work+2⟩

def load (h : ℕ) (w : Word) := (report h w).value

theorem load_eq (h : ℕ) (w : Word) : load h w = (ClauseSparseEliminate.raw w).value.bind
    (fun r => (collect h r.pass.residual).map (Sigma.mk r.input.names.length)) := by
  cases eq : (ClauseSparseEliminate.raw w).value <;> simp [load,report,eq,AnchoredWordCNF.Work.rows_value]

private theorem compiled (r : Reduced) (h : ℕ) :
    AnchoredWordCNF.compile h 1 r.pass.residual = collect h r.pass.residual := by
  unfold AnchoredWordCNF.compile
  change collect h (r.pass.residual.relabel id) = _
  simp

theorem on_residual (h : ℕ) (w : Word) (r : Reduced) (got : (ClauseSparseEliminate.raw w).value=some r)
    (rs : List Ban) (hit : collect h r.pass.residual = some rs) :
    HistoryCNF.BinarySAT w ↔ ∃ v : Word, v.length=r.input.names.length ∧ Valid rs v := by
  have reduced : HistoryCNF.BinarySAT w ↔ ∃ x, r.pass.residual.eval x=true := by
    rw [ClauseSparseEliminate.raw_sat]; simp [got]
  exact reduced.trans (AnchoredWordCNF.file_model h 1 _ rs ((compiled r h).trans hit))

theorem raw_iff (h : ℕ) (w : Word) (n : ℕ) (rs : List Ban) (ok : load h w=some ⟨n,rs⟩) :
    HistoryCNF.BinarySAT w ↔ ∃ v : Word, v.length=n ∧ Valid rs v := by
  rw [load_eq] at ok
  cases got : (ClauseSparseEliminate.raw w).value with
  | none => simp [got] at ok
  | some r =>
    cases hit : collect h r.pass.residual with
    | none => simp [got,hit] at ok
    | some rules =>
      have eq : (⟨r.input.names.length,rules⟩ : Loaded)=⟨n,rs⟩ := by simpa [got,hit] using ok
      cases eq; exact on_residual h w r got rs hit

/-- A representative word accepted by the residual recovers a verifiable
model on the original names through the existing restoration frames. -/
theorem recover (h : ℕ) (w : Word) (r : Reduced) (got : (ClauseSparseEliminate.raw w).value=some r)
    (rs : List Ban) (hit : collect h r.pass.residual=some rs) (v : Word)
    (size : v.length=r.input.names.length) (valid : Valid rs v) :
    ∃ y : Vector Bool r.input.names.length,
      (ClauseSparseEliminate.recover r (Vector.ofFn (AnchoredWordCNF.decode 1 v size))).value=some y ∧
      ∃ F, HistoryCNF.parse w=some F ∧ F.eval (SpectralRawFormula.extend r.input y.get)=true := by
  let a := AnchoredWordCNF.decode (1 : Equiv.Perm (Fin r.input.names.length)) v size
  let x := Vector.ofFn a
  have accepted : r.pass.residual.eval a=true :=
    (AnchoredWordCNF.compile_exact h 1 _ rs ((compiled r h).trans hit) a).mp (by
      simpa only [a,AnchoredWordCNF.decode_word] using valid)
  have proj : x.get=a := by funext i;simp [x,Vector.get]
  have yes : (ClauseSparseEliminate.recover r x).value.isSome=true :=
    (ClauseSparseEliminate.recover_iff w r got x).trans (proj ▸ accepted)
  obtain ⟨y,out⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨y,out,ClauseSparseEliminate.recover_original w r got x y out⟩

def read (h : ℕ) (w : Word) := (load h w).map fun ⟨n,rs⟩ => !(AnchoredWord.reachable rs n).isEmpty

def amplitudes (h : ℕ) (w : Word) := (load h w).map fun ⟨n,rs⟩ => AnchoredWord.samples rs n

theorem read_on (h : ℕ) (w : Word) (n : ℕ) (rs : List Ban) (ok : load h w=some ⟨n,rs⟩) :
    read h w=some true ↔ HistoryCNF.BinarySAT w := by
  rw [read,ok]
  change some (!(AnchoredWord.reachable rs n).isEmpty)=some true ↔ _
  rw [Option.some.injEq,Bool.not_eq_true']
  exact (AnchoredWord.decision rs n).trans (raw_iff h w n rs ok).symm

theorem mesh (h : ℕ) (w : Word) (n : ℕ) (rs : List Ban) (ok : load h w=some ⟨n,rs⟩)
    (g : ℝ → ℝ) (cont : ContinuousOn g (Icc 0 1))
    (close : ∀ x ∈ Icc (0 : ℝ) 1, |g x - AnchoredWord.field rs n x| ≤ 1) :
    (∃ x ∈ Icc (0 : ℝ) 1, g x=0) ↔ CubeFaceZero.Robust 1 (FoldedSAT.device (RobustWitness.load w).source) :=
  (AnchoredWord.robust rs n g cont close).trans ((raw_iff h w n rs ok).symm.trans (FoldedSAT.raw w).symm)

/-- Indexed list operations for one pass and the actual capped expansion,
before running the suffix search. The original binary file supplies L. -/
theorem work (h : ℕ) (w : Word) :
    (report h w).work ≤ 35*(w.length+1)^3 + w.length*(10*w.length+15) + 2*w.length +
      w.length*AnchoredWordCNF.Work.unitFee w.length h+6 := by
  have src := ClauseSparseEliminate.raw_work w
  cases got : (ClauseSparseEliminate.raw w).value with
  | none => simp [report,got]; omega
  | some r =>
    obtain ⟨p,parsed,rfl⟩ := (ClauseSparseEliminate.raw_loaded ..).mp got
    have bounds := SpectralRawFormula.parameter_bounds w p parsed
    let R := (ClauseSparseEliminate.prepare p.formula).residual
    have shrink : LocalCNF.records R ≤ w.length :=
      (ClauseSparseEliminate.sweep_records (List.finRange _) p.formula).trans bounds.2.2
    have measure : R.length + (R.map List.length).sum = LocalCNF.records R := by
      simp [LocalCNF.records,List.sum_map_add,List.sum_replicate]
    have rowLength (c) (mem : c ∈ R) : c.length ≤ w.length := by
      have ht : c.length ≤ (R.map List.length).sum := List.le_sum_of_mem (List.mem_map_of_mem mem)
      omega
    have total := AnchoredWordCNF.Work.rows_work h R w.length bounds.1 rowLength
    have count : R.length ≤ w.length := by omega
    have upper := Nat.mul_le_mul_right (AnchoredWordCNF.Work.unitFee w.length h) count
    simp only [report,got]
    change (ClauseSparseEliminate.raw w).work + (rows h R).work + 2 ≤ _
    omega

end PhysicalPnp.AnchoredWordProjection
