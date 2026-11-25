import PhysicalPnp.SingleRailCoverMoves
import PhysicalPnp.BalancedCoverRawSettings

/-! Each raw file consists of copies of the satisfiable clause (v ∨ v).
On its actual single-rail ring, a bounded scale-two start and an even
Boolean target satisfy every junction. Every path of integral settings
that keeps those equations exact and reaches any split setting has a
single move changing at least twice the input length plus six stations. -/
namespace PhysicalPnp.SingleRailCoverMoves.Duplicate
open BalancedCoverRaw (raw raw_neg numSetting numPositive)
open WiringTripleRouting (rail copy encodeModel encodeModel_ok)
open SharingCircle (rot)

abbrev board (k : ℕ) := WiringSATTriples.board (raw k)
abbrev Stations (k : ℕ) := Site (board k)

/-- In particular, every state and Hamming distance below uses the station
numbering of the compiled output file. -/
theorem actual (k : ℕ) (q : ℤ) (z : Stations k→ℤ) :
    Feasible (board k) q z ↔ Scaled (rot (SingleRailSAT.stations (raw k))) (SingleRailSAT.program (raw k)) q z :=
  Iff.rfl

theorem raw_yes (k : ℕ) : HistoryCNF.BinarySAT (SingleRailSAT.file (raw k)) :=
  (SingleRailSAT.file_iff _).mpr (BalancedCoverRaw.raw_sat k)

def start (k : ℕ) := lift (board k) 2 (numSetting k)

theorem start_feasible (k : ℕ) : Feasible (board k) 2 (start k) :=
  lift_correct _ _ _ (BalancedCoverRaw.setting_rows k)

theorem start_range (k : ℕ) (i : Stations k) : 0≤start k i ∧ start k i≤2 :=
  lift_bounds _ _ _ (by norm_num) (BalancedCoverRaw.setting_range k) i

theorem start_read (k : ℕ) : read (board k) (start k) (raw_neg k)=1 := by
  have count_ := BalancedCoverRaw.neg_count k
  have hit : 0<((board k).flatMap SharingCircle.Triple.sites).count (raw_neg k) := by
    rw [count_];omega
  exact (read_lift_named _ _ _ (BalancedCoverRaw.setting_rows k) _ hit).trans (BalancedCoverRaw.setting_neg k)

theorem split_zero (k : ℕ) (z : Stations k→ℤ) (ok : Split (board k) z) :
    read (board k) z (raw_neg k)=0 := BalancedCoverRaw.split_neg k _ (split_read _ z ok)

theorem start_unsplit (k : ℕ) : ¬Split (board k) (start k) := by
  intro ok
  have one:=start_read k
  have zero:=split_zero k _ ok
  omega

def setting (k : ℕ) : Stations k→Bool :=
  WiringSingleRail.install (rail (board k)) (encodeModel (board k) (numPositive k))

theorem setting_model (k : ℕ) : BitModel (board k) (setting k) :=
  WiringSingleRail.install_correct _ _ _ (encodeModel_ok _ _ (BalancedCoverRaw.positive_ok k))

def target (k : ℕ) (i : Stations k) : ℤ := (setting k i).toNat+(setting k i).toNat

theorem target_even (k : ℕ) (i : Stations k) : target k i=0 ∨ target k i=2 := by
  cases v:setting k i <;> simp [target,v]

theorem target_split (k : ℕ) : Split (board k) (target k) :=
  ⟨setting k,setting k,setting_model k,setting_model k,fun _=>rfl⟩

theorem target_feasible (k : ℕ) : Feasible (board k) 2 (target k) := by
  intro i
  let e:=rot (SingleRailSAT.stations (raw k))
  let p:=SingleRailSAT.program (raw k)
  have bits : ((setting k i).toNat:ℤ)+(setting k (e i)).toNat+(setting k (p i)).toNat=1 := by
    exact_mod_cast setting_model k i
  change target k i+target k (e i)+target k (p i)=2
  unfold target
  omega

def jumpSize (k : ℕ) := 8*(2*(k+1)+1)

theorem raw_size (k : ℕ) : jumpSize k=2*(raw k).length+6 := by
  rw [BalancedCoverRaw.raw_length];unfold jumpSize;omega

theorem station_fraction (k : ℕ) : 1155*jumpSize k=8*SingleRailSAT.stations (raw k)+2520 := by
  rw [BalancedCoverRaw.raw_stations];unfold jumpSize;omega

theorem hundred : (raw 99).length=801 ∧ SingleRailSAT.stations (raw 99)=231840 ∧ jumpSize 99=1608 := by
  rw [BalancedCoverRaw.raw_length,BalancedCoverRaw.raw_stations];decide

/-- Every integral path to any split configuration has a large individual
move; there are no box constraints on its intermediate states. -/
theorem path_jump (k : ℕ) (z : Fin (t+1)→Stations k→ℤ) (init : z 0=start k)
    (valid : ∀i,Feasible (board k) 2 (z i)) (split : Split (board k) (z (Fin.last t))) :
    ∃i : Fin t,jumpSize k≤hammingDist (z i.castSucc) (z i.succ) := by
  by_contra! small
  have keep:=path_read (board k) 2 (raw_neg k) z valid (fun i=>by
    rw [BalancedCoverRaw.neg_count];exact small i)
  rw [split_zero k _ split,init,start_read] at keep
  contradiction

theorem no_small_path (k t : ℕ) (z : ℕ→Stations k→ℤ) (init : z 0=start k)
    (valid : ∀i≤t,Feasible (board k) 2 (z i))
    (small : ∀i<t,hammingDist (z i) (z (i+1))<jumpSize k) : ¬Split (board k) (z t) := by
  intro split
  have q:=path_jump k (t:=t) (fun i=>z i.val) init (fun i=>valid i.val (by omega)) split
  obtain ⟨i,hi⟩:=q
  exact (Nat.not_le_of_lt (small _ i.isLt)) hi

theorem direct (k : ℕ) : jumpSize k≤hammingDist (start k) (target k) := by
  have diff : read (board k) (start k) (raw_neg k)≠read (board k) (target k) (raw_neg k) := by
    rw [start_read,split_zero k _ (target_split k)];decide
  simpa only [jumpSize,BalancedCoverRaw.neg_count] using
    move_eight (board k) 2 _ _ (start_feasible k) (target_feasible k) (raw_neg k) diff

end PhysicalPnp.SingleRailCoverMoves.Duplicate
