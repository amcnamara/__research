import PhysicalPnp.AnchoredWordProjection
import PhysicalPnp.AnchoredWordProjectionPure
import PhysicalPnp.GridWitnessOrderFiles

/-! Actual raw square-grid independent-set files reduce to a three-sample
mesh in every size. The same program also rejects negative formulas with
an empty row. -/
namespace PhysicalPnp.AnchoredWordProjection

open Std.Sat (CNF)
open AnchoredWord (Ban)
open AnchoredWordCNF (Loaded collect)
open GridWitnessOrder (file formula)

theorem unate_relabel (F : CNF α) (rename : α → β) (v : β → Bool) :
    Unate v (F.relabel rename) ↔ Unate (v ∘ rename) F := by
  constructor
  · intro h c hc l hl
    exact h (c.relabel rename) (List.mem_map_of_mem hc) (rename l.1,l.2) (List.mem_map_of_mem hl)
  · intro h c hc l hl
    obtain ⟨old,mem,rfl⟩:=List.mem_map.mp hc
    obtain ⟨lit,inside,rfl⟩:=List.mem_map.mp hl
    exact h old mem lit inside

private theorem empty_rows (F : CNF α) :
    F.filter List.isEmpty = List.replicate (F.countP List.isEmpty) [] := by
  induction F with
  | nil=>rfl
  | cons c cs ih=>cases c <;> simp [List.countP_cons,ih,List.replicate_succ]

theorem empty_count_relabel (F : CNF α) (rename : α → β) :
    (F.relabel rename).countP List.isEmpty = F.countP List.isEmpty := by
  induction F with
  | nil=>rfl
  | cons c cs ih=>
    change (c.relabel rename :: CNF.relabel rename cs).countP List.isEmpty = _
    cases c <;> simp [CNF.Clause.relabel,List.countP_cons,ih]

def emptyBan : Ban := ⟨0,[]⟩

private theorem compile_empties {n : ℕ} (h t : ℕ) :
    collect (n:=n) h (List.replicate t [])=some (List.replicate t emptyBan) := by
  have one : AnchoredWordCNF.clause h ([] : AnchoredWordCNF.Clause n) = some [emptyBan] := by
    simp [AnchoredWordCNF.clause,AnchoredWordCNF.slots,AnchoredWordCNF.positions,AnchoredWordCNF.span,
      AnchoredWordCNF.lo,AnchoredWordCNF.lower,AnchoredWordCNF.hi,AnchoredWordCNF.expand,emptyBan]
  induction t with
  | zero=>rfl
  | succ t ih=>simp [List.replicate_succ,collect,one,ih]

/-- Entry point on parsed numeric rows. It uses the same dense packing,
sparse sweep and compiler as the metered raw operation. -/
def numeric (h : ℕ) (F : CNF ℕ) : Option Loaded :=
  let p := SpectralRawFormula.pack F
  (collect h (ClauseSparseEliminate.prepare p.formula).residual).map (Sigma.mk p.names.length)

theorem on_formula (h : ℕ) (w : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse w=some F) :
    load h w=numeric h F := by
  simp only [load_eq,ClauseSparseEliminate.raw_value,SpectralRawFormula.parse,parsed,
    Option.map_some,Option.bind_some,ClauseSparseEliminate.compiled];rfl

/-- Packing can move every name. The sign assignment and the number of
empty clauses survive the change of coordinates. -/
theorem numeric_unate (h : ℕ) (F : CNF ℕ) (v : ℕ → Bool) (signed : Unate v F) :
    numeric h F=some ⟨(SpectralRawFormula.pack F).names.length,List.replicate (F.countP List.isEmpty) emptyBan⟩ := by
  let p := SpectralRawFormula.pack F
  have transport : p.formula.relabel p.names.get=F := SpectralRawFormula.restore F
  have good : Unate (v ∘ p.names.get) p.formula :=
    (unate_relabel ..).mp (transport ▸ signed)
  have residual : (ClauseSparseEliminate.prepare p.formula).residual = List.replicate (F.countP List.isEmpty) [] := by
    rw [ClauseSparseEliminate.prepare,full_sweep _ _ (fun _=>List.mem_finRange _) _ good,empty_rows]
    rw [←empty_count_relabel p.formula p.names.get,transport]
  change (collect h (ClauseSparseEliminate.prepare p.formula).residual).map _ = _
  rw [residual,compile_empties];rfl

theorem raw_unate (h : ℕ) (w : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse w=some F)
    (v : ℕ → Bool) (signed : Unate v F) :
    load h w=some ⟨(SpectralRawFormula.pack F).names.length,List.replicate (F.countP List.isEmpty) emptyBan⟩ :=
  (on_formula h w F parsed).trans (numeric_unate h F v signed)

theorem grid_unate (m : ℕ) : Unate (fun _=>false) (formula m) :=
  fun c mem=> (GridWitnessOrder.proper c mem).2.2

private theorem grid_empty_count (m : ℕ) : (formula m).countP List.isEmpty=0 := by
  apply List.countP_eq_zero.mpr
  intro c mem yes
  have length:=(GridWitnessOrder.proper c mem).1
  simp_all

theorem grid_sweep (m : ℕ) (order : List (Fin (m*m))) (cover : ∀ i,i∈order) :
    (ClauseSparseEliminate.sweep order (formula m)).residual=[] := by
  rw [full_sweep _ order cover _ (grid_unate m),empty_rows,grid_empty_count];rfl

def gridNames (m : ℕ) := (SpectralRawFormula.pack ((formula m).relabel Fin.val)).names.length

theorem grid_load (m h : ℕ) : load h (file m)=some ⟨gridNames m,[]⟩ := by
  have rows := (unate_relabel (formula m) Fin.val (fun _=>false)).mpr (grid_unate m)
  simpa [gridNames,empty_count_relabel,grid_empty_count] using
    raw_unate h (file m) _ (HistoryCNF.parse_serialize (formula m)) _ rows

private theorem no_rules_reachable (n : ℕ) : AnchoredWord.reachable [] n=[[]] := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [AnchoredWord.reachable,ih];rfl

theorem three_samples (n : ℕ) : AnchoredWord.samples [] n = [2,-2,2] := by
  unfold AnchoredWord.samples AnchoredWord.flags
  rw [no_rules_reachable];rfl

theorem grid_read (m h : ℕ) : read h (file m)=some true := by
  rw [read,grid_load];change some (!(AnchoredWord.reachable [] (gridNames m)).isEmpty)=some true
  rw [no_rules_reachable];rfl

theorem grid_amplitudes (m h : ℕ) : amplitudes h (file m)=some [2,-2,2] := by
  rw [amplitudes,grid_load];exact congrArg some (three_samples _)

end PhysicalPnp.AnchoredWordProjection
