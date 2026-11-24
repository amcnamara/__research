import PhysicalPnp.DetectorPlacementNeighborhood
import PhysicalPnp.DetectorPlacementAccuracy
import PhysicalPnp.DetectorPlacementBalance
import PhysicalPnp.DetectorPlacementWorkspace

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

private theorem preimage_size {A : Type*} [Fintype A] [DecidableEq A] (e : A ≃ A) (event : Finset A) :
    (Finset.univ.filter (fun s => e s ∈ event)).card=event.card := by
  have eq : Finset.univ.filter (fun s => e s ∈ event)=event.image e.symm := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro mem; exact ⟨e s,mem,e.symm_apply_apply s⟩
    · rintro ⟨u,mem,rfl⟩; simpa using mem
  rw [eq,Finset.card_image_of_injective _ e.symm.injective]

theorem chart_uniform (g : Gate n) (event : Finset (State n)) :
    (Finset.univ.filter (fun s => act g s ∈ event)).card=event.card := preimage_size (stage g) event

abbrev Hardware (n : ℕ) := Pattern n × Signs n

def pack (s : State n) : Hardware n := (visible s,s.2.2)

def unpack (p : Hardware n) : State n :=
  (decide (anchor ∈ p.1),value p.1,p.2)

@[simp] theorem unpack_pack (s : State n) : unpack (pack s)=s := by
  rcases s with ⟨c,x,a⟩
  change (decide ((Sum.inr false : Site n) ∈ mounted c x),value (mounted c x),a)=(c,x,a)
  cases c <;> simp

/-- Extend the chart gate by the identity to all other physical layouts.
The chart program above needs no chart test on its promised representation. -/
def hardwareStep (g : Gate n) (p : Hardware n) : Hardware n :=
  if pack (unpack p)=p then pack (act g (unpack p)) else p

@[simp] theorem hardware_on_chart (g : Gate n) (s : State n) :
    hardwareStep g (pack s) = pack (act g s) := by simp [hardwareStep]

theorem hardware_twice (g : Gate n) : Function.Involutive (hardwareStep g) := by
  intro p
  by_cases image : ∃s,pack s=p
  · obtain ⟨s,rfl⟩ := image
    simp only [hardware_on_chart,act_twice g s]
  · have outside : pack (unpack p)≠p := fun eq => image ⟨_,eq⟩
    simp [hardwareStep,outside]

theorem hardware_budget (g : Gate n) (p : Hardware n) :
    (hardwareStep g p).1.card=p.1.card := by
  by_cases image : ∃s,pack s=p
  · obtain ⟨s,rfl⟩ := image
    rw [hardware_on_chart]
    simp [pack,visible]
  · have outside : pack (unpack p)≠p := fun eq => image ⟨_,eq⟩
    simp [hardwareStep,outside]

theorem hardware_local (g : Gate n) (p : Hardware n) :
    distance p.1 (hardwareStep g p).1 ≤ 2 := by
  by_cases image : ∃s,pack s=p
  · obtain ⟨s,rfl⟩ := image
    rw [hardware_on_chart]
    exact local_stage g s
  · have outside : pack (unpack p)≠p := fun eq => image ⟨_,eq⟩
    simp [hardwareStep,outside]

theorem hardware_uniform (g : Gate n) (event : Finset (Hardware n)) :
    (Finset.univ.filter (fun p => hardwareStep g p ∈ event)).card=event.card :=
  preimage_size ((hardware_twice g).toPerm _) event

def execute (gs : List (Gate n)) (p : Hardware n) := gs.foldl (fun u g => hardwareStep g u) p

theorem execute_pack (gs : List (Gate n)) (s : State n) : execute gs (pack s)=pack (run gs s) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change execute gs (hardwareStep g (pack s))=pack (run gs (act g s))
    rw [hardware_on_chart,ih]

theorem hardware_target (w x : Signs n) :
    execute (program w) (spare x,fun _ => false)=(layout w,x) := by
  change execute (program w) (pack (clean x))=_
  rw [execute_pack,clean_target]
  rfl

noncomputable section

def kernel (g : Gate n) : GibbsBarrier.Kernel (Hardware n) where
  prob p q := if q=hardwareStep g p then 1 else 0
  nonneg _ _ := by split <;> norm_num
  total _ := by simp

/-- At infinite temperature every budget-admissible layout and every
auxiliary string have the same Boltzmann weight. -/
def zeroWeight (p : Hardware n) : ℝ := if p.1.card≤n+1 then 1 else 0

theorem balance_zero (g : Gate n) (p q : Hardware n) :
    zeroWeight p * (kernel g).prob p q = zeroWeight q * (kernel g).prob q p := by
  by_cases hit : q=hardwareStep g p
  · subst q
    simp [kernel,zeroWeight,hardware_budget,hardware_twice g p]
  · have back : p≠hardwareStep g q := by
      intro b
      exact hit (by rw [b,hardware_twice g])
    simp [kernel,hit,back]

theorem stationary_zero (g : Gate n) (q : Hardware n) :
    (∑ p, zeroWeight p * (kernel g).prob p q) = zeroWeight q :=
  Balance.stationary_of_balance _ _ (balance_zero g) q

theorem bounded_gate (g : Gate n) : Environment.bounded (kernel g) 2 := by
  intro p q positive
  by_cases hit : q=hardwareStep g p
  · subst q; exact hardware_local g p
  · simp [kernel,hit] at positive

theorem stable_gate (F : CNF (Fin n)) (g : Gate n) :
    Environment.stable F 0 Workspace.uniform (kernel g) := by
  have weights (p : Hardware n) : Environment.weight F 0 Workspace.uniform p =
      zeroWeight p * (1/(Fintype.card (Signs n) : ℝ)) := by
    simp [Environment.weight,Workspace.uniform,Locality.weight,Balance.weight,zeroWeight]
  intro q
  simp only [weights]
  calc
    _ = (∑ p, zeroWeight p*(kernel g).prob p q)*(1/(Fintype.card (Signs n) : ℝ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => mul_right_comm ..)
    _ ≤ _ := (congrArg (fun t : ℝ => t*(1/(Fintype.card (Signs n) : ℝ))) (stationary_zero g q)).le

def initial (n : ℕ) : Hardware n → ℝ :=
  Workspace.joint n (fun _ a => if a=(fun _=>false) then 1 else 0)

theorem initial_total (n : ℕ) : ∑ p, initial n p = 1 :=
  Workspace.joint_total n _ (fun _ => by simp)

private theorem initial_mass (f : Hardware n → ℝ) :
    GibbsBarrier.mass (initial n) f =
      GibbsBarrier.mass (Locality.start n) (fun S => f (S,fun _ => false)) := by
  simp [GibbsBarrier.mass,initial,Workspace.joint,Fintype.sum_prod_type,mul_ite,ite_mul]

def schedule (w : Signs n) := (program w).map kernel

@[simp] theorem schedule_length (w : Signs n) : (schedule w).length = 2*n+1 := by simp [schedule,ticks]

theorem schedule_properties (F : CNF (Fin n)) (w : Signs n) :
    ∀ K ∈ schedule w, Environment.bounded K 2 ∧ Environment.stable F 0 Workspace.uniform K := by
  intro K mem
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨bounded_gate g,stable_gate F g⟩

private theorem scheduled_final (goal : Hardware n→Prop) [DecidablePred goal]
    (gs : List (Gate n)) (p : Hardware n) (final_ : goal (execute gs p)) :
    DetectorPlacementGateway.scheduled goal (gs.map kernel) p=1 := by
  induction gs generalizing p with
  | nil =>
    change goal p at final_
    simp [DetectorPlacementGateway.scheduled,GibbsBarrier.mark,final_]
  | cons g gs ih =>
    have next := ih (hardwareStep g p) final_
    by_cases reached : goal p
    · simp [DetectorPlacementGateway.scheduled,reached]
    · simp [DetectorPlacementGateway.scheduled,reached,GibbsBarrier.average,kernel,ite_mul,next]

/-- In the same first-hit experiment used for the workspace bound, the
uniform shelf with a clean auxiliary register reaches the supplied
satisfying installation with probability one. -/
theorem schedule_hit (F : CNF (Fin n)) (w : Signs n) (satisfies : F.eval w=true) :
    Environment.scheduleHit F (initial n) (schedule w) = 1 := by
  have ground : layout w∈Cooling.ground F := by
    apply Finset.mem_filter.mpr
    exact ⟨by simp [Cooling.allowed,layout_size],
      (DetectorPlacementMeasurement.missed_zero_iff _ _).mpr
        ((hit_padded F (layout w)).mpr ((layout_iff F w).mpr satisfies))⟩
  have hit (x : Signs n) : DetectorPlacementGateway.scheduled
      (fun p : Hardware n => p.1 ∈ Cooling.ground F) (schedule w) (spare x,fun _=>false)=1 := by
    apply scheduled_final
    rw [hardware_target]
    exact ground
  rw [Environment.scheduleHit,initial_mass,Locality.start_mass]
  simp [hit,Signs,Fintype.card_fun]

end

end PhysicalPnp.DetectorPlacement.Reversible
