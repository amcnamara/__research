import PhysicalPnp.DetectorPlacementNeighborhood
import PhysicalPnp.DetectorPlacementAccuracy

/-! A preloaded target and n initially zero auxiliary bits provide a
reversible drive on the signed installation chart. Two local involutions
per variable transfer all initially random visible signs to the auxiliary
register. The last involution exchanges the two control sites. -/
namespace PhysicalPnp.DetectorPlacement.Reversible

open Std.Sat
open scoped BigOperators symmDiff
open Neighborhood (distance)

abbrev Signs (n : ℕ) := Fin n → Bool
abbrev State (n : ℕ) := Bool × Signs n × Signs n

/-- True selects the anchor, false selects the beacon. -/
def mounted (control : Bool) (x : Signs n) : Pattern n :=
  if control then layout x else spare x

def visible (s : State n) := mounted s.1 s.2.1

@[simp] theorem mounted_size (c : Bool) (x : Signs n) : (mounted c x).card=n+1 := by
  cases c <;> simp [mounted,layout_size,spare_size]

@[simp] theorem sign_mem (c : Bool) (x : Signs n) (i : Fin n) (b : Bool) :
    signal (i,b) ∈ mounted c x ↔ x i=b := by
  cases c <;> simp [mounted,spare,signal,beacon,layout,anchor]

@[simp] theorem control_mem (c b : Bool) (x : Signs n) :
    (Sum.inr b : Site n) ∈ mounted c x ↔ b=(!c) := by
  cases c <;> cases b <;> simp [mounted,spare,signal,beacon,layout,anchor]

@[simp] theorem value_mounted (c : Bool) (x : Signs n) : value (mounted c x)=x := by
  funext i
  simp [value,sign_mem]

theorem one_sign (c : Bool) (x : Signs n) (i : Fin n) (b : Bool) :
    distance (mounted c x) (mounted c (Function.update x i b)) ≤ 2 := by
  have sub : mounted c x ∆ mounted c (Function.update x i b) ⊆ pair i := by
    intro a mem
    rcases a with ⟨j,q⟩|q
    · by_cases same : j=i
      · subst j; cases q <;> simp [pair,signal]
      · change signal (j,q) ∈ _ ∆ _ at mem
        simp [Finset.mem_symmDiff,Function.update_of_ne same] at mem
    · simp only [Finset.mem_symmDiff,control_mem] at mem
      tauto
  exact (Finset.card_le_card sub).trans_eq (by simp [pair,signal])

theorem control_distance (c : Bool) (x : Signs n) :
    distance (mounted c x) (mounted (!c) x)=2 := by
  have diff : mounted c x ∆ mounted (!c) x = ({anchor,beacon} : Pattern n) := by
    ext a
    rcases a with ⟨i,q⟩|q
    · change signal (i,q) ∈ _ ∆ _ ↔ _
      simp only [Finset.mem_symmDiff,sign_mem]
      simp [anchor,beacon]
    · cases c <;> cases q <;> simp [Finset.mem_symmDiff,anchor,beacon]
  simp [distance,diff,anchor,beacon]

inductive Gate (n : ℕ)
  | write (i : Fin n) (target : Bool)
  | swap (i : Fin n)
  | control
deriving DecidableEq

def act (g : Gate n) (s : State n) : State n :=
  match g with
  | .write i b => (s.1,s.2.1,Function.update s.2.2 i (s.2.2 i ^^ b))
  | .swap i => (s.1,Function.update s.2.1 i (s.2.2 i),Function.update s.2.2 i (s.2.1 i))
  | .control => (!s.1,s.2)

theorem act_twice (g : Gate n) : Function.Involutive (act g) := by
  rintro ⟨c,x,a⟩
  cases g with
  | write i b =>
    simp [act,Function.update_idem,Bool.xor_assoc,Function.update_eq_self]
  | swap i => simp [act,Function.update_idem,Function.update_eq_self]
  | control => simp [act]

def stage (g : Gate n) : State n ≃ State n := (act_twice g).toPerm _

theorem local_stage (g : Gate n) (s : State n) : distance (visible s) (visible (act g s)) ≤ 2 := by
  rcases s with ⟨c,x,a⟩
  cases g with
  | write i b => simp [act,visible]
  | swap i => exact one_sign c x i (a i)
  | control => exact (control_distance c x).le

def run (gs : List (Gate n)) (s : State n) := gs.foldl (fun u g => act g u) s

@[simp] theorem run_append (gs hs : List (Gate n)) (s : State n) :
    run (gs++hs) s=run hs (run gs s) := List.foldl_append

def transfers (w : Signs n) (ids : List (Fin n)) :=
  ids.flatMap (fun i => [Gate.write i (w i),Gate.swap i])

def program (w : Signs n) := transfers w (List.finRange n) ++ [.control]

@[simp] theorem transfers_length (w : Signs n) (ids : List (Fin n)) :
    (transfers w ids).length=2*ids.length := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    change ([Gate.write i (w i),Gate.swap i] ++ transfers w ids).length = _
    simp [ih,Nat.mul_add]

theorem ticks (w : Signs n) : (program w).length=2*n+1 := by simp [program]

private theorem one_transfer (i : Fin n) (b c : Bool) (x a : Signs n) :
    run [.write i b,.swap i] (c,x,a) =
      (c,Function.update x i (a i ^^ b),Function.update a i (x i)) := by
  simp [run,act,Function.update_idem]

theorem transfer_state (w : Signs n) (ids : List (Fin n)) (distinct : ids.Nodup)
    (c : Bool) (x a : Signs n) :
    run (transfers w ids) (c,x,a)=
      (c,fun i => if i∈ids then a i ^^ w i else x i,
        fun i => if i∈ids then x i else a i) := by
  induction ids generalizing x a with
  | nil => simp [transfers,run]
  | cons i ids ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    change run ([Gate.write i (w i),Gate.swap i] ++ transfers w ids) (c,x,a)=_
    rw [run_append,one_transfer,ih tail]
    congr 2 <;> funext j <;> by_cases same : j=i
    all_goals first | subst j; simp [fresh] | simp [same,Function.update_of_ne same]

theorem program_state (w : Signs n) (c : Bool) (x a : Signs n) :
    run (program w) (c,x,a)=(!c,fun i => a i ^^ w i,x) := by
  rw [program,run_append,transfer_state w _ (List.nodup_finRange n)]
  simp [run,act]

def clean (x : Signs n) : State n := (false,x,fun _ => false)

theorem clean_target (w x : Signs n) : run (program w) (clean x)=(true,w,x) := by
  simp [clean,program_state]

theorem physical_target (w x : Signs n) :
    visible (run (program w) (clean x))=layout w ∧ visible (clean x)=spare x := by
  exact ⟨by rw [clean_target]; rfl,rfl⟩

/-- Every initial visible sign string succeeds when the public target satisfies
the formula. The (2^n) strings end with different auxiliary records. -/
theorem all_inputs (F : CNF (Fin n)) (w : Signs n) (satisfies : F.eval w=true) :
    (Finset.univ.filter (fun x : Signs n =>
      DetectorPlacementMeasurement.missed (padded F) (visible (run (program w) (clean x)))=0)).card=2^n := by
  have hits := (hit_padded F (layout w)).mpr ((layout_iff F w).mpr satisfies)
  have misses := (DetectorPlacementMeasurement.missed_zero_iff _ _).mpr hits
  simp [physical_target,misses]

end PhysicalPnp.DetectorPlacement.Reversible
