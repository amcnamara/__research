import PhysicalPnp.TourSwitchFlagSpliceTours
import PhysicalPnp.TourSwitchMerge
import PhysicalPnp.TourSwitchPresentation

/-! Compile a public list of row-choice equalities to an ordinary unweighted
graph. Each step tests a single current relative orbit. A redundant tie is
skipped. A new tie subdivides the two alternatives at different rows, adds
one numbered vertex and materializes both new permutations and their
inverses. All original port numbers are retained in an indexed table. -/
namespace PhysicalPnp.TourSwitchFlagSync

open Equiv Equiv.Perm
open TourSwitchMerge (Meter)
open TourSwitchFlagSplice (OrdinaryTour FlagTour Stable relative insert choose)

abbrev Tie (n : ℕ) := Fin n × Fin n
def Agrees (ties : List (Tie n)) (f : Fin n → Bool) : Prop :=
  ∀ t ∈ ties, f t.1 = f t.2

structure Board (n : ℕ) where
  size : ℕ
  off : Perm (Fin size)
  on : Perm (Fin size)
  port : Vector (Fin size) n

/-- Store both directions of the permutation; later orbit tests and
subdivisions read these arrays directly. -/
def cache (p : Perm (Fin m)) : Perm (Fin m) :=
  let direct := Vector.ofFn p
  let inverse := Vector.ofFn p.symm
  { toFun := direct.get
    invFun := inverse.get
    left_inv := by intro x; simp [direct,inverse,Vector.get]
    right_inv := by intro x; simp [direct,inverse,Vector.get] }

@[simp] theorem cache_eq (p : Perm (Fin m)) : cache p = p := Equiv.ext (fun i=>by simp [cache,Vector.get])

def start (A B : Perm (Fin n)) : Board n := ⟨n,cache A,cache B,Vector.ofFn id⟩

def grow (C : Board n) (t : Tie n) : Board n :=
  let e := (finSuccEquiv C.size).symm
  ⟨C.size+1,cache (e.permCongr (insert C.off (C.port.get t.1))),
    cache (e.permCongr (insert C.on (C.port.get t.2))),
    C.port.map (fun j => e (some j))⟩

def orbit (C : Board n) (t : Tie n) :=
  TourSwitchMerge.walk (TourSwitchMerge.initial (relative C.off C.on)) (C.port.get t.2) C.size (C.port.get t.1)

theorem orbit_iff (C : Board n) (t : Tie n) : (orbit C t).value = true ↔
    (relative C.off C.on).SameCycle (C.port.get t.1) (C.port.get t.2) :=
  TourSwitchMerge.walk_orbit _ _ (TourSwitchMerge.initial_stores _) _ _

/-- Work counts the entries tabulated for the relative permutation, the
two forward/inverse pairs and the port map, the metered orbit walk, and
one branch. One tabulation entry takes a bounded number of indexed reads,
writes and arithmetic operations on vertex labels. -/
def stepReport (C : Board n) (t : Tie n) : Meter (Board n) :=
  let scan := orbit C t
  if scan.value then ⟨C,C.size+scan.work+1⟩ else
    ⟨grow C t,C.size+scan.work+4*(C.size+1)+n+1⟩

def step (C : Board n) (t : Tie n) : Board n := (stepReport C t).value

def runReport (C : Board n) : List (Tie n) → Meter (Board n)
  | [] => ⟨C,1⟩
  | t::ts =>
    let first := stepReport C t
    let rest := runReport first.value ts
    ⟨rest.value,first.work+rest.work+1⟩

def run (C : Board n) (ties : List (Tie n)) := (runReport C ties).value

def compile (A B : Perm (Fin n)) (ties : List (Tie n)) := run (start A B) ties

def Holds (C : Board n) (P : (Fin n → Bool) → Prop) := FlagTour C.off C.on (fun F => P (F ∘ C.port.get))

private theorem relabel_relative {U W : Type*} (e : U ≃ W) (A B : Perm U) (x : U) :
    relative (e.permCongr A) (e.permCongr B) (e x) = e (relative A B x) := by
  have inv : (e.permCongr A)⁻¹ = e.permCongr (A⁻¹) := rfl
  simp [relative,mul_apply,inv,Equiv.permCongr_apply]

private theorem relabel_stable {U W : Type*} (e : U ≃ W) (A B : Perm U) (F : W → Bool) :
    Stable (relative (e.permCongr A) (e.permCongr B)) F ↔ Stable (relative A B) (F ∘ e) := by
  constructor
  · intro h x
    simpa [Function.comp_def,relabel_relative] using h (e x)
  · intro h y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [relabel_relative]
    exact h x

private theorem relabel_choose {U W : Type*} (e : U ≃ W) (A B : Perm U) (F : W → Bool)
    (large : Stable (relative (e.permCongr A) (e.permCongr B)) F)
    (small : Stable (relative A B) (F ∘ e)) :
    choose (e.permCongr A) (e.permCongr B) F large = e.permCongr (choose A B (F ∘ e) small) := by
  apply Equiv.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  cases h : F (e x) <;> simp [TourSwitchFlagSplice.choose_apply,Equiv.permCongr_apply,Function.comp_def,h]

theorem relabel_iff {U W : Type*} (e : U ≃ W) (A B : Perm U) (P : (U → Bool) → Prop) :
    FlagTour (e.permCongr A) (e.permCongr B) (fun F => P (F ∘ e)) ↔ FlagTour A B P := by
  constructor
  · rintro ⟨F,large,pred,tour⟩
    have small := (relabel_stable e A B F).1 large
    rw [relabel_choose e A B F large small] at tour
    exact ⟨F ∘ e,small,pred,(TourSwitchPresentation.conjugate_tour e _).1 tour⟩
  · rintro ⟨f,small,pred,tour⟩
    let F := f ∘ e.symm
    have back : F ∘ e = f := by funext x; simp [F]
    have small' : Stable (relative A B) (F ∘ e) := back ▸ small
    have large := (relabel_stable e A B F).2 small'
    refine ⟨F,large,by change P (F ∘ e); rwa [back],?_⟩
    rw [relabel_choose e A B F large small',TourSwitchPresentation.conjugate_tour]
    simpa only [back] using tour

private theorem stable_same {U W : Type*} [Finite U] (h : Perm U) (F : U → W)
    (stable : Stable h F) {x y : U} (same : h.SameCycle x y) : F x=F y := by
  obtain ⟨k,rfl⟩ := same.exists_nat_pow_eq
  clear same
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',mul_apply,stable,←ih]

theorem step_iff (C : Board n) (t : Tie n) (P : (Fin n → Bool) → Prop) :
    Holds (step C t) P ↔ Holds C (fun f => P f ∧ f t.1=f t.2) := by
  cases tested : (orbit C t).value with
  | true =>
    have same := (orbit_iff C t).1 tested
    have val : step C t=C := by simp [step,stepReport,tested]
    rw [val]
    constructor
    · rintro ⟨F,h,pred,tour⟩
      exact ⟨F,h,⟨pred,stable_same _ F h same⟩,tour⟩
    · rintro ⟨F,h,⟨pred,_⟩,tour⟩; exact ⟨F,h,pred,tour⟩
  | false =>
    have apart : ¬(relative C.off C.on).SameCycle (C.port.get t.1) (C.port.get t.2) := by
      intro same
      have := (orbit_iff C t).2 same
      simp_all
    have val : step C t=grow C t := by simp [step,stepReport,tested]
    rw [val]
    let e := (finSuccEquiv C.size).symm
    let L := insert C.off (C.port.get t.1)
    let R := insert C.on (C.port.get t.2)
    let old (F : Fin C.size → Bool) := P (F ∘ C.port.get)
    have conv := relabel_iff e L R (fun G => old (G ∘ some))
    have extra := TourSwitchFlagSplice.constrained_iff C.off C.on (C.port.get t.1) (C.port.get t.2) apart old
    have ports (F : Fin (C.size+1) → Bool) :
        (F ∘ (grow C t).port.get) = ((F ∘ e) ∘ some) ∘ C.port.get := by
      funext x
      simp [grow,e,Function.comp_def,Vector.get]
    simpa only [Holds,grow,cache_eq] using (show Holds (grow C t) P ↔ _ from by
      unfold Holds
      simp only [ports]
      simpa only [grow,cache_eq] using conv.trans extra)

theorem run_iff (C : Board n) (ties : List (Tie n)) (P : (Fin n → Bool) → Prop) :
    Holds (run C ties) P ↔ Holds C (fun f => P f ∧ Agrees ties f) := by
  induction ties generalizing C P with
  | nil => simp [run,runReport,Agrees]
  | cons t ts ih =>
    change Holds (run (step C t) ts) P ↔ _
    rw [ih,step_iff]
    apply iff_of_eq
    congr 1
    funext f
    simp [Agrees, and_assoc, and_left_comm, and_comm]

/-- Every input tie is enforced on actual Hamiltonian cycles of the output
row graph. Empty, repeated and already implied ties need no extra vertex. -/
theorem compile_iff (A B : Perm (Fin n)) (ties : List (Tie n)) :
    OrdinaryTour (compile A B ties).off (compile A B ties).on ↔ FlagTour A B (Agrees ties) := by
  rw [TourSwitchFlagSplice.ordinary_iff]
  change Holds (run (start A B) ties) (fun _ => True) ↔ _
  rw [run_iff]
  simp [Holds,start,Vector.get,Function.comp_def]

theorem step_size (C : Board n) (t : Tie n) : (step C t).size ≤ C.size+1 := by
  cases h : (orbit C t).value <;> simp [step,stepReport,grow,h]

theorem run_size (C : Board n) (ties : List (Tie n)) : (run C ties).size ≤ C.size+ties.length := by
  induction ties generalizing C with
  | nil => simp [run,runReport]
  | cons t ts ih =>
    have small := step_size C t
    have rest := ih (step C t)
    change (run (step C t) ts).size ≤ _
    simp only [List.length_cons]
    omega

theorem compile_size (A B : Perm (Fin n)) (ties : List (Tie n)) :
    (compile A B ties).size ≤ n+ties.length := run_size _ _

theorem step_work (C : Board n) (t : Tie n) : (stepReport C t).work ≤ 7*C.size+n+6 := by
  have scan : (orbit C t).work ≤ 2*C.size+1 := TourSwitchMerge.walk_work _ _ _ _
  cases h : (orbit C t).value <;> simp only [stepReport,h,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem run_work (C : Board n) (ties : List (Tie n)) :
    (runReport C ties).work ≤ (7*(C.size+ties.length)+n+7)*ties.length+1 := by
  induction ties generalizing C with
  | nil => simp [runReport]
  | cons t ts ih =>
    have small := step_size C t
    have one := step_work C t
    have rest := ih (step C t)
    have widen : 7*((step C t).size+ts.length)+n+7 ≤ 7*(C.size+(ts.length+1))+n+7 := by omega
    have after_ := rest.trans (Nat.add_le_add_right (Nat.mul_le_mul_right ts.length widen) 1)
    change (stepReport C t).work+(runReport (step C t) ts).work+1 ≤ _
    simp only [List.length_cons,Nat.mul_succ]
    omega

/-- Both directions of the input permutations and the original port map
are materialized in 5n entries before the splice passes. -/
def compileReport (A B : Perm (Fin n)) (ties : List (Tie n)) : Meter (Board n) :=
  let out := runReport (start A B) ties
  ⟨out.value,5*n+out.work⟩

theorem compileReport_value (A B : Perm (Fin n)) (ties : List (Tie n)) :
    (compileReport A B ties).value=compile A B ties := rfl

theorem compile_work (A B : Perm (Fin n)) (ties : List (Tie n)) :
    (compileReport A B ties).work ≤ 5*n+(7*(n+ties.length)+n+7)*ties.length+1 := by
  have cost := run_work (start A B) ties
  change _ ≤ (7*(n+ties.length)+n+7)*ties.length+1 at cost
  change 5*n+_ ≤ _
  omega

end PhysicalPnp.TourSwitchFlagSync
