import PhysicalPnp.ClauseTwoTerminalReplica
import PhysicalPnp.ClauseSyndromeReplicaMeter

/-! The input to each physical detector is an actual standalone file with
two prescribed odd junctions. A divisibility detector returns one bit and
a residue detector returns a number below its public prime. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Pulse

open ClauseSyndrome Replica
open private board_length from PhysicalPnp.ClauseTwoTerminalReplica

def queries (x : Word) : List (ℕ×Word) := (Meter.schedule (width x)).map fun p=>(p,file x p)

theorem query_iff (x : Word) (p : ℕ) (w : Word) :
    (p,w)∈queries x ↔ p∈Meter.schedule (width x) ∧ w=file x p := by
  simp [queries,eq_comm]

theorem number (x : Word) : (queries x).length=width x+1 := by simp [queries]

theorem promise (x : Word) (p : ℕ) (w : Word) (mem : (p,w)∈queries x) :
    p.Prime ∧ 2<p ∧ p≤32*(width x+1)^2 ∧ Pins.Shared w ∧ 0<volume w := by
  obtain ⟨hp,rfl⟩:=(query_iff ..).mp mem
  obtain ⟨pr,odd,cap⟩:=Meter.parameters _ _ hp
  exact ⟨pr,odd,cap,file_feasible x p (by omega),file_positive x p (by omega)⟩

def yes (x : Word) (bit : ℕ→Word→Bool) := Meter.detect (width x) fun p=>bit p (file x p)

def Valid (x : Word) (bit : ℕ→Word→Bool) :=
  ∀p w,(p,w)∈queries x → (bit p w=true ↔ volume w%p≠0)

theorem binarySAT (x : Word) (bit : ℕ→Word→Bool) (ok : Valid x bit) :
    yes x bit=true ↔ HistoryCNF.BinarySAT x := by
  rw [←source_verdict,yes,←board_length]
  apply Meter.exists_iff
  intro p hp
  simpa only [volume_file] using ok p (file x p) ((query_iff ..).mpr ⟨board_length x ▸ hp,rfl⟩)

theorem native_iff (bit : ℕ→Word→Bool) (ok : ∀x,Valid x bit) :
    InP (fun x=>yes x bit) ↔ PEqualsNP := by
  have same : (fun x=>yes x bit)=HistoryCNF.binarySATLanguage := funext fun x=>
    Bool.eq_iff_iff.mpr ((binarySAT x bit (ok x)).trans (HistoryCNF.binarySATLanguage_correct x).symm)
  rw [same]; exact HistoryWriter.Reduction.raw_sat_iff

def reconstruct (x : Word) (read : ℕ→Word→ℕ) :=
  Meter.recover (width x) (fun p=>read p (file x p))/scale x

theorem models_exact (x : Word) (read : ℕ→Word→ℕ)
    (ok : ∀p w,(p,w)∈queries x → read p w=volume w%p) : reconstruct x read=models x := by
  have actual:=Meter.exact_count (source x).board (source x).target (fun p=>read p (file x p))
    (fun p hp=>by simpa only [volume_file] using ok p (file x p) ((query_iff ..).mpr ⟨board_length x ▸ hp,rfl⟩))
  rw [reconstruct,←board_length]
  rw [actual,source_count,Nat.mul_comm,Nat.mul_div_cancel _ (scale_positive _)]

theorem file_budget (x : Word) (p : ℕ) (w : Word) (mem : (p,w)∈queries x) :
    w.length≤3*(2*x.length+7)+2+(4*(2*x.length+7)+1)*(32*(2*x.length+5)^2*(2*x.length+4)) := by
  obtain ⟨hp,rfl⟩:=(query_iff ..).mp mem
  obtain ⟨m,r⟩:=dimensions x
  have cap:= (Meter.parameters _ _ hp).2.2
  have grow : width x+1≤2*x.length+5 := by unfold width; omega
  have pm : p≤32*(2*x.length+5)^2 := cap.trans (by unfold PrimeBudget.bound; gcongr)
  exact (file_size x p).trans (by gcongr)

end PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Pulse
