import PhysicalPnp.WiringAdaptiveProbeDialogue

/-! One scalar pulse per six-station block suffices on the disjointness
benchmark. It sums the local responses at source zero and source two; the
three possible digits distinguish zero, one, and two active switches. -/
namespace PhysicalPnp.WiringAdaptiveProbe.Disjointness

open WiringProbeExchange (score)
open WiringProbeExchange.DecisionCapacity (address)

private def spike (k a : ℕ) : Digit := if a=k then 1 else 0

def pulse (j : Fin b) : Setting :=
  let u := number b (j,0)
  let v := number b (j,2)
  ⟨fun i => spike u.val i + spike v.val i,
   fun s => spike (address _ u) s + spike (address _ v) s⟩

private theorem point (v : Fin n) (z : Fin n → Digit) :
    (∑ i, spike v.val i.val * z i) = z v := by simp [spike,ite_mul,Fin.val_inj]

private def localTrial (i : Fin 6) : Digit :=
  (if i=0 then 1 else 0)+(if i=2 then 1 else 0)

private theorem trial_local (j : Fin b) (i : Fin 6) :
    (pulse j).trial (address _ (number b (j,i))) = localTrial i := by
  have inj : Function.Injective (address (b*6)) :=
    fun _ _ h => congrArg Prod.fst ((WiringNineReader.canonical _).injective h)
  simp [pulse,spike,inj.eq_iff,localTrial]

private def window (x y : Bool) (i : Fin 6) : Digit :=
  1-(localTrial i+localTrial (SharingCircle.rot 6 i)+localTrial (dest x y i))

private theorem pair_digit : ∀ x y : Bool, window x y 0+window x y 2 =
    (if x && y then 0 else if x || y then 8 else 7) := by decide

theorem pulse_file (j : Fin b) (x y : Bits b) :
    read (pulse j) (file x y) =
      some (if x j && y j then 0 else if x j || y j then 8 else 7) := by
  rw [file,read_word]
  congr 1
  let z (i : Fin (b*6)) : Digit := 1-((pulse j).trial (address _ i)+
    (pulse j).trial (address _ (rail b i))+(pulse j).trial (address _ (copies x y i)))
  change (∑ i : Fin (b*6), (spike (number b (j,0)).val i.val+
    spike (number b (j,2)).val i.val)*z i) = _
  simp only [add_mul,Finset.sum_add_distrib,point]
  have atSite (i : Fin 6) : z (number b (j,i)) = window (x j) (y j) i := by
    simp [z,rail,copies,trial_local,window]
  rw [atSite,atSite,pair_digit]

/-- A single stored chronological sweep. File decoding is complete before the
Boolean test on the retained residues. -/
def record (b : ℕ) (w : Word) : Vector (Option Digit) b := .ofFn (fun j => read (pulse j) w)

def scan (b : ℕ) (w : Word) : Bool :=
  let v := record b w
  (List.finRange b).all (fun j => (v.get j).any (· != 0))

theorem scan_file (x y : Bits b) : scan b (file x y)=true ↔ HistoryCNF.BinarySAT (file x y) := by
  have get (j : Fin b) : (record b (file x y)).get j = read (pulse j) (file x y) :=
    Vector.getElem_ofFn (f:=fun i => read (pulse i) (file x y)) j.isLt
  rw [scan,file_iff]
  simp only [List.all_eq_true,List.mem_finRange,true_implies,get,pulse_file,Separate]
  apply forall_congr'
  intro j
  cases x j <;> cases y j <;> decide

/-- The same block tests as a bounded adaptive tree, with early rejection. -/
def sequence (n : ℕ) (order : Fin n → Fin b) : Protocol Bool n :=
  match n with
  | 0 => .stop true
  | m+1 => .ask (pulse (order 0)) (fun r => if r=0 then .stop false
      else sequence m (fun i => order i.succ))

private theorem pulse_ok (j : Fin b) (x y : Bits b) :
    meter (file x y) (pulse j) ≠ 0 ↔ ¬(x j=true ∧ y j=true) := by
  rw [meter,pulse_file]
  cases x j <;> cases y j <;> decide

theorem sequence_correct (n : ℕ) (order : Fin n → Fin b) (x y : Bits b) :
    (sequence n order).run (meter (file x y))=true ↔
      ∀ i, ¬(x (order i)=true ∧ y (order i)=true) := by
  induction n with
  | zero => simp [sequence,Protocol.run]
  | succ n ih =>
    rw [Fin.forall_fin_succ]
    simp only [sequence,Protocol.run]
    by_cases h : meter (file x y) (pulse (order 0))=0
    · rw [if_pos h]
      constructor
      · intro no; cases no
      · intro all
        exact (((pulse_ok (order 0) x y).mpr all.1) h).elim
    · rw [if_neg h,ih]
      exact ⟨fun rest => ⟨(pulse_ok (order 0) x y).mp h,rest⟩,And.right⟩

theorem linear_reader (b : ℕ) : Decides (sequence b id) b :=
  fun x y => (sequence_correct b id x y).trans (file_iff x y).symm

end PhysicalPnp.WiringAdaptiveProbe.Disjointness
