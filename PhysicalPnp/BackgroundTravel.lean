import PhysicalPnp.BackgroundObserver
import PhysicalPnp.ConeLoaderFold

/-! A single service head travels between two locally marked positions on opposite rays. -/

namespace PhysicalPnp.BackgroundAdvice.Travel

open ConeLoader (foldPos)

/-- An auxiliary square with address i is at physical coordinate -(i+1). -/
def auxPos (i : ℕ) : ℤ := -(i:ℤ)-1

inductive Stage where
  | ready | seek (aux : Bool) | back (aux : Bool)
  deriving DecidableEq, Fintype

structure Flight (Q W : Type) where
  head : ℤ
  stage : Stage
  frame : Frame Q W

def home (c : Frame Q W) : Flight Q W := ⟨0,.ready,c⟩

/-- Each site has finite payload, one possible work cursor, and one auxiliary cursor.
Only the negative ray supplies auxiliary symbols. Positive sites fold the work tape. -/
structure Site (W : Type) where
  origin : Bool
  firstAux : Bool
  workMarker : Option Bool
  auxMarker : Bool
  payload : Option (W × W)
  tag : Tag

instance [Fintype W] : Fintype (Site W) :=
  Fintype.ofEquiv (Bool × Bool × Option Bool × Bool × Option (W × W) × Tag)
    ⟨fun z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2⟩,
     fun s => (s.origin,s.firstAux,s.workMarker,s.auxMarker,s.payload,s.tag),
     fun _ => rfl,fun _ => rfl⟩

def site (a : Medium) (c : Frame Q W) (j : ℤ) : Site W :=
  ⟨decide (j=0),decide (j= -1), if j=foldPos c.pos then some (decide (c.pos<0)) else none,
   decide (j=auxPos c.cursor), if j<0 then none else some (c.tape j,c.tape (-j)),if j<0 then a (-j-1).toNat else .start⟩

def side (P : Program Q W) : Q ⊕ Bool → Option Bool
  | .inr _ => none
  | .inl q => match P.code q with
    | .work _ => some false
    | .advice _ => some true

def marked (which : Bool) (c : Frame Q W) := if which then auxPos c.cursor else foldPos c.pos

def tick (P : Program Q W) (a : Medium) (f : Flight Q W) : Flight Q W :=
  match f.stage with
  | .ready => match side P f.frame.ctrl with
    | none => f
    | some which => {f with stage := .seek which}
  | .seek which =>
    if side P f.frame.ctrl = some which ∧ f.head = marked which f.frame then
      let c := P.step a f.frame
      ⟨marked which c,.back which,c⟩
    else {f with head := if which then f.head-1 else f.head+1}
  | .back which =>
    if f.head=0 then {f with stage := .ready}
    else {f with head := if which then f.head+1 else f.head-1}

def run (P : Program Q W) (a : Medium) (f : Flight Q W) : ℕ → Flight Q W
  | 0 => f
  | t+1 => tick P a (run P a f t)

theorem run_add (P : Program Q W) (a : Medium) (f : Flight Q W) (s t : ℕ) :
    run P a f (s+t) = run P a (run P a f s) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (tick P a) ih

/-- start from the left or from the right and walk until the marked square is reached. -/
private theorem seek (P : Program Q W) (a : Medium) (c : Frame Q W) (aux : Bool)
    (k : ℕ) : run P a ⟨if aux then marked aux c+k else marked aux c-k,.seek aux,c⟩ k =
      ⟨marked aux c,.seek aux,c⟩ := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have first : run P a ⟨if aux then marked aux c+(k+1:ℕ) else marked aux c-(k+1:ℕ),.seek aux,c⟩ 1 =
        ⟨if aux then marked aux c+k else marked aux c-k,.seek aux,c⟩ := by
      cases aux <;> simp [run,tick,show (k:ℤ)+1≠0 by omega] <;> omega
    calc
      _ = run P a _ (1+k) := congrArg (run P a _) (Nat.add_comm k 1)
      _ = _ := by rw [run_add,first,ih]

private theorem back (P : Program Q W) (a : Medium) (c : Frame Q W) (aux : Bool) (k : ℕ) :
    run P a ⟨if aux then -(k:ℤ) else k,.back aux,c⟩ (k+1) = home c := by
  induction k with
  | zero => cases aux <;> rfl
  | succ k ih =>
    have first : run P a ⟨if aux then -((k+1:ℕ):ℤ) else (k+1:ℕ),.back aux,c⟩ 1 =
        ⟨if aux then -(k:ℤ) else k,.back aux,c⟩ := by
      cases aux <;> simp [run,tick,show 1+(k:ℤ)≠0 by omega,show -1+ -(k:ℤ)≠0 by omega]
      omega
    rw [show k+1+1=1+(k+1) by omega,run_add,first,ih]

private def dist (aux : Bool) (c : Frame Q W) := if aux then c.cursor+1 else c.pos.natAbs

private theorem coord (aux : Bool) (c : Frame Q W) :
    marked aux c = if aux then -(dist aux c : ℤ) else (dist aux c : ℤ) := by
  cases aux
  · simp only [marked,dist,Bool.false_eq_true,if_false,foldPos]
    omega
  · simp [marked,dist,auxPos]; omega

/-- One instruction starts and finishes at the physical origin. Travel to and
from the marked square, including the return of the answer, is charged. -/
theorem service (P : Program Q W) (a : Medium) (c : Frame Q W) :
    ∃ u ≤ 2 * (c.pos.natAbs + c.cursor) + 6, run P a (home c) u = home (P.step a c) := by
  cases h : side P c.ctrl with
  | none =>
    cases hc : c.ctrl with
    | inr b => exact ⟨0,by omega,by simp [run,Program.step,Program.stepWith,hc]⟩
    | inl q => cases eq : P.code q <;> simp [side,hc,eq] at h
  | some which =>
    let out := P.step a c
    let k := dist which c
    let j := dist which out
    have start : run P a (home c) 1 = ⟨0,.seek which,c⟩ := by simp [run,tick,home,h]
    have outbound : run P a ⟨0,.seek which,c⟩ k = ⟨marked which c,.seek which,c⟩ := by
      convert seek P a c which k using 2
      rw [coord]; dsimp [k]; cases which <;> simp
    have perform : run P a ⟨marked which c,.seek which,c⟩ 1 = ⟨marked which out,.back which,out⟩ := by
      simp [run,tick,h,out]
    have inbound : run P a ⟨marked which out,.back which,out⟩ (j+1) = home out := by
      rw [coord]; exact back P a out which j
    refine ⟨1+(k+(1+(j+1))),?_,?_⟩
    · have wh := P.step_pos a c
      have ah := P.step_cursor a c
      dsimp [k,j,out,dist]
      cases which <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
    · rw [run_add,start,run_add,outbound,run_add,perform,inbound]

/-- Every physical tick changes the logical frame by zero or one instructions. -/
theorem projection (P : Program Q W) (a : Medium) (f : Flight Q W) :
    (tick P a f).frame = f.frame ∨ (tick P a f).frame = P.step a f.frame := by
  rcases f with ⟨p,stage,c⟩
  cases stage with
  | ready => cases eq : side P c.ctrl <;> simp [tick,eq]
  | seek b => by_cases eq : side P c.ctrl = some b ∧ p = marked b c <;> simp [tick,eq]
  | back b => by_cases eq : p=0 <;> simp [tick,eq]

theorem project_run (P : Program Q W) (a : Medium) (c : Frame Q W) (t : ℕ) :
    ∃ j ≤ t, (run P a (home c) t).frame = P.run a c j := by
  induction t with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ t ih =>
    obtain ⟨j,hj,eq⟩ := ih
    rcases projection P a (run P a (home c) t) with same | next
    · exact ⟨j,by omega,same.trans eq⟩
    · exact ⟨j+1,by omega,next.trans (congrArg (P.step a) eq)⟩

/-- A t-instruction run on raw public input uses at most 2t²+6t single-head ticks. -/
theorem timed_run (P : Program Q W) (a : Medium) (x : Word) (t : ℕ) :
    ∃ u ≤ 2*t^2+6*t, run P a (home (P.initial x)) u = home (P.run a (P.initial x) t) := by
  induction t with
  | zero => exact ⟨0,by simp,rfl⟩
  | succ t ih =>
    obtain ⟨u,hu,eq⟩ := ih
    obtain ⟨v,hv,one⟩ := service P a (P.run a (P.initial x) t)
    have p := P.position_bound a (P.initial x) t
    have c := P.cursor_bound a (P.initial x) t
    simp only [show (P.initial x).pos = 0 from rfl,zero_sub,zero_add] at p
    simp only [show (P.initial x).cursor = 0 from rfl,zero_add] at c
    have wp : (P.run a (P.initial x) t).pos.natAbs ≤ t := by omega
    have travel : v ≤ 4*t+6 := by omega
    exact ⟨u+v,by nlinarith [Nat.zero_le t],by rw [run_add,eq,one,Program.run]⟩

def Observes (O : Observer) (media : ℕ → Medium) (L : Language) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, ∃ u ≤ p.eval x.length,
    let endState := run O.program (media x.length) (home (O.program.initial x)) u
    endState.head=0 ∧ endState.stage=.ready ∧ endState.frame.ctrl=.inr (L x)

/-- An answer returned to the origin stays there through any remaining clock ticks. -/
theorem observes_at_deadline (O : Observer) (media : ℕ → Medium) (L : Language) :
    Observes O media L ↔ ∃ p : Polynomial ℕ, ∀ x,
      let f := run O.program (media x.length) (home (O.program.initial x)) (p.eval x.length)
      f.head=0 ∧ f.stage=.ready ∧ f.frame.ctrl=.inr (L x) := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,fun x => ?_⟩
    obtain ⟨u,hu,atOrigin,ready,answer⟩ := h x
    let f := run O.program (media x.length) (home (O.program.initial x)) u
    have stays (n : ℕ) : run O.program (media x.length) f n = f := by
      have one : tick O.program (media x.length) f = f := by
        change f.stage=.ready at ready
        change f.frame.ctrl=.inr (L x) at answer
        simp [tick,ready,side,answer]
      induction n with
      | zero => rfl
      | succ n ih => rw [run,ih,one]
    have atClock := run_add O.program (media x.length) (home (O.program.initial x)) u (p.eval x.length-u)
    rw [Nat.add_sub_of_le hu] at atClock
    change _ = run O.program (media x.length) f _ at atClock
    rw [stays] at atClock
    simp only [atClock]
    exact ⟨atOrigin,ready,answer⟩
  · rintro ⟨p,h⟩
    exact ⟨p,fun x => ⟨_,le_rfl,h x⟩⟩

theorem observes_iff (O : Observer) (media : ℕ → Medium) (L : Language) :
    Observes O media L ↔ Recognizes O media L := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,fun x => ?_⟩
    obtain ⟨u,hu,_,_,out⟩ := h x
    obtain ⟨j,hj,eq⟩ := project_run O.program (media x.length) (O.program.initial x) u
    exact ⟨j,hj.trans hu,eq ▸ out⟩
  · rintro ⟨p,h⟩
    refine ⟨2*p^2+6*p,fun x => ?_⟩
    obtain ⟨t,ht,out⟩ := h x
    obtain ⟨j,hj,eq⟩ := timed_run O.program (media x.length) x t
    refine ⟨j,?_,?_⟩
    · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat]
      exact hj.trans (by gcongr)
    · rw [eq]; exact ⟨rfl,rfl,out⟩

end PhysicalPnp.BackgroundAdvice.Travel
