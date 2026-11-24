import PhysicalPnp.ClauseTwoTerminalReplicaSource
import PhysicalPnp.ClauseSyndromeReplicaRecovery

/-! Query exact counts only on positive standalone panel files. The finite
difference of the supplied volumes recovers the original dense SAT model
count, including on malformed files or formulas containing an empty clause.
The construction bounds the number of queries, emitted bits, and magnitude
of each integer reading. Computing an exact volume has a separate cost. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaFiles

open ClauseSyndrome Replica

/-- Total number of contacts in the conditioned base board. -/
def width (x : Word) := (source x).switches.length

private theorem board_length (x : Word) : (source x).board.length=width x := by simp [width,Public.board]

def queries (x : Word) := (Recovery.levels (width x)).map (file x)

private theorem window_map (f : ℕ→ℕ) (n i : ℕ) : Differences.window f n i=(List.range' i n).map f := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>simp [Differences.window,List.range'_succ,ih]

theorem levels_spec (m k : ℕ) : k∈Recovery.levels m ↔ ∃j≤m,2*j+3=k := by
  simp only [Recovery.levels,window_map,List.mem_map,List.mem_range',Nat.one_mul,Nat.zero_add]
  constructor
  · rintro ⟨j,⟨i,h,equal⟩,e⟩; exact ⟨j,by omega,e⟩
  · rintro ⟨j,h,e⟩; exact ⟨j,⟨j,by omega,rfl⟩,e⟩

theorem query_iff (x w : Word) : w∈queries x ↔ ∃j≤width x, file x (2*j+3)=w := by
  simp only [queries,List.mem_map,levels_spec]
  exact ⟨fun ⟨_,⟨j,h,rfl⟩,e⟩=>⟨j,h,e⟩,fun ⟨j,h,e⟩=>⟨_,⟨j,h,rfl⟩,e⟩⟩

theorem query_count (x : Word) : (queries x).length=width x+1 := by simp [queries]

theorem admissible (x w : Word) (member : w∈queries x) : Pins.Shared w ∧ 0<volume w := by
  obtain ⟨j,_,rfl⟩:=(query_iff x w).mp member
  exact ⟨file_feasible x (2*j+3) (by omega),file_positive x (2*j+3) (by omega)⟩

/-- Only the values of `read` on the emitted list are used. -/
def score (x : Word) (read : Word→ℕ) : ℤ := Recovery.score (width x) (fun k=>(read (file x k):ℤ))

def normalize (x : Word) : ℤ := (Recovery.nodes (width x)).prod*(scale x:ℤ)

def recover (x : Word) (read : Word→ℕ) : ℕ := (score x read / normalize x).toNat

def decision (x : Word) (read : Word→ℕ) : Bool := decide (0<score x read)

private theorem same_reads (x : Word) (read : Word→ℕ) (valid : ∀w∈queries x,read w=volume w) :
    score x read=score x volume := by
  have exactRow : (Recovery.levels (width x)).map (fun k=>(read (file x k):ℤ))=
      (Recovery.levels (width x)).map (fun k=>(volume (file x k):ℤ)) :=
    List.map_congr_left fun k member=>congrArg Nat.cast (valid _ (List.mem_map.mpr ⟨k,member,rfl⟩))
  simp only [score,Recovery.score,Recovery.row,exactRow]

theorem score_exact (x : Word) (read : Word→ℕ) (valid : ∀w∈queries x,read w=volume w) :
    score x read=normalize x*(models x:ℤ) := by
  rw [same_reads x read valid]
  unfold score normalize
  simp only [volume_file,←board_length,Recovery.score_exact,source_count,Nat.cast_mul,mul_assoc]

theorem normalization_positive (x : Word) : 0<normalize x :=
  mul_pos (Recovery.nodes_positive _) (by exact_mod_cast scale_positive x)

theorem recover_exact (x : Word) (read : Word→ℕ) (valid : ∀w∈queries x,read w=volume w) :
    recover x read=models x := by
  simp only [recover,score_exact x read valid,mul_comm (normalize x),
    Int.mul_ediv_cancel _ (ne_of_gt (normalization_positive x)),Int.toNat_natCast]

theorem decide_raw (x : Word) (read : Word→ℕ) (valid : ∀w∈queries x,read w=volume w) :
    decision x read=true ↔ HistoryCNF.BinarySAT x := by
  simp only [decision,decide_eq_true_eq,score_exact x read valid,mul_pos_iff_of_pos_left (normalization_positive x)]
  exact (show (0:ℤ)<(models x:ℤ) ↔ 0<models x by exact_mod_cast Iff.rfl).trans (models_positive x)

/-- A promised counter need only give the cardinal of the common-word
fiber when the four-address records are proper and the fiber is nonempty. -/
def PositiveCounts (read : Word→ℕ) : Prop := ∀P : Public,P.proper=true →
  (∃zs,Pins.Common P zs) → read (Codec.encode P)=Nat.card (Multiplicity.Words P)

theorem on_queries (read : Word→ℕ) (exactOn : PositiveCounts read) (x w : Word) (member : w∈queries x) :
    read w=volume w := by
  obtain ⟨j,_,rfl⟩:=(query_iff x w).mp member
  let k:=2*j+3
  let P:=replicate (source x) k
  exact (exactOn P (proper _ _ (source_proper x)) (common_copy _ k (by dsimp [k]; omega) (source_span x))).trans
    (common_volume P)

theorem recover_positive (x : Word) (read : Word→ℕ) (exactOn : PositiveCounts read) : recover x read=models x :=
  recover_exact x read (on_queries read exactOn x)

theorem decision_positive (x : Word) (read : Word→ℕ) (exactOn : PositiveCounts read) :
    decision x read=true ↔ HistoryCNF.BinarySAT x := decide_raw x read (on_queries read exactOn x)

theorem raw_count_bound (x : Word) : (queries x).length≤5*(x.length+1) := by
  rw [query_count,width]; have dims:=dimensions x; omega

theorem query_size (x w : Word) (member : w∈queries x) : w.length≤1500*(x.length+1)^3 := by
  obtain ⟨j,cap,rfl⟩:=(query_iff x w).mp member
  have dims:=dimensions x
  have m : (source x).switches.length≤4*(x.length+1) := by omega
  have r : (source x).width≤7*(x.length+1) := by omega
  have k : 2*j+3≤11*(x.length+1) := by unfold width at cap; omega
  apply (file_size x (2*j+3)).trans
  calc
    _ ≤ 3*(7*(x.length+1))+2+(4*(7*(x.length+1))+1)*((11*(x.length+1))*(4*(x.length+1))) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (x.length*x.length),Nat.zero_le (x.length^3)]

private theorem sum_lengths (ws : List Word) (b : ℕ) (small : ∀w∈ws,w.length≤b) :
    (ws.map List.length).sum≤ws.length*b := by
  induction ws with
  | nil=>simp
  | cons w ws ih=>
    have head:=small w List.mem_cons_self
    have rest:=ih (fun u hu=>small u (List.mem_cons_of_mem _ hu))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm b] using
      Nat.add_le_add head rest

theorem total_bits (x : Word) : ((queries x).map List.length).sum≤7500*(x.length+1)^4 := by
  apply (sum_lengths (queries x) _ (query_size x)).trans
  calc
    _ ≤ (5*(x.length+1))*(1500*(x.length+1)^3) := Nat.mul_le_mul_right _ (raw_count_bound x)
    _ = _ := by ring

theorem query_volume_bound (x w : Word) (member : w∈queries x) : volume w≤3^(44*(x.length+1)^2) := by
  obtain ⟨j,cap,rfl⟩:=(query_iff x w).mp member
  have dims:=dimensions x
  have m : (source x).switches.length≤4*(x.length+1) := by omega
  have k : 2*j+3≤11*(x.length+1) := by unfold width at cap; omega
  rw [volume_file]
  apply (reply_bound _ _).trans
  rw [copies_length,board_length,width]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (11*(x.length+1))*(4*(x.length+1)) := Nat.mul_le_mul k m
    _ = _ := by ring

end PhysicalPnp.ClauseTwoTerminal.ReplicaFiles
