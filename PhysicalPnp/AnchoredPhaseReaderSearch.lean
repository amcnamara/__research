import PhysicalPnp.AnchoredPhaseReader

namespace PhysicalPnp.AnchoredPhaseReader
open Std.Sat (CNF)
open ClausePairBlindRestriction (restrict eval_restrict)

inductive Result (α : Type*) where
  | unknown | no | yes (trueSites : List α)
  deriving DecidableEq, Repr

def Result.bit : Result α → Option Bool
  | .unknown => none | .no => some false | .yes _ => some true

def Result.known : Result α → Bool
  | .unknown => false | _ => true

variable [DecidableEq α]

def Sound (F : CNF α) : Result α → Prop
  | .unknown => True
  | .no => ¬Models F
  | .yes a => F.eval (assignment a)=true

def basic (F : CNF α) : Result α :=
  let ps := singles F
  if Clash ps then .no else
    let H := F.filterMap (reduceRow ps)
    if H.contains [] then .no else
      let a := trueNames ps ++ trueNames H.flatten
      if F.eval (assignment a) then .yes a else .unknown

theorem basic_sound (F : CNF α) : Sound F (basic F) := by
  change Sound F (if Clash (singles F) then .no else if (reduce F).contains [] then .no else
    if F.eval (assignment (candidate F)) then .yes (candidate F) else .unknown)
  split
  next h => exact clash_no F h
  split
  next h =>
    rintro ⟨a,ha⟩
    obtain ⟨l,impossible,_⟩ := (eval_iff ..).mp (preserves F a ha) [] (by simpa using h)
    exact List.not_mem_nil impossible
  split
  next h => exact h
  trivial

theorem basic_complete (F : CNF α) (ok : Unate (reduce F)) : (basic F).known=true := by
  change (if Clash (singles F) then Result.no else if (reduce F).contains [] then .no else
    if F.eval (assignment (candidate F)) then .yes (candidate F) else .unknown).known=true
  split
  · rfl
  next clash =>
    split
    · rfl
    next live =>
      rw [if_pos (fill_unate F (by simpa using clash) ok (by simpa using live))]
      rfl

def put (u : α) (b : Bool) (xs : List α) : List α := if b then u::xs else xs.filter (· != u)

theorem assign_put (u : α) (b : Bool) (xs : List α) :
    assignment (put u b xs)=Function.update (assignment xs) u b := by
  funext j
  by_cases same : j=u
  · subst j; cases b <;> simp [put,assignment]
  · cases b <;> simp [put,assignment,same,Ne.symm same,Function.update_of_ne]

def lift (u : α) (b : Bool) : Result α → Result α
  | .unknown => .unknown | .no => .no | .yes xs => .yes (put u b xs)

def trial (F : CNF α) (u : α) (b : Bool) := lift u b (basic (restrict F u b))

def Within (F : CNF α) (u : α) (b : Bool) : Result α → Prop
  | .unknown => True
  | .no => ∀x,x u=b → F.eval x≠true
  | .yes xs => F.eval (assignment xs)=true

theorem trial_sound (F : CNF α) (u : α) (b : Bool) : Within F u b (trial F u b) := by
  have good := basic_sound (restrict F u b)
  cases h : basic (restrict F u b) with
  | unknown => simp [trial,h,lift,Within]
  | no =>
    rw [h] at good; simp only [trial,h,lift,Within]
    intro a pin yes
    apply good
    refine ⟨a,?_⟩
    rwa [eval_restrict,←pin,Function.update_eq_self]
  | yes xs =>
    rw [h] at good
    change (restrict F u b).eval (assignment xs)=true at good
    simpa only [trial,h,lift,Within,assign_put,eval_restrict] using good

def combine : Result α → Result α → Result α
  | .yes xs,_ => .yes xs
  | _,.yes xs => .yes xs
  | .no,.no => .no
  | _,_ => .unknown

def splitOn (F : CNF α) (u : α) := combine (trial F u false) (trial F u true)

theorem split_sound (F : CNF α) (u : α) : Sound F (splitOn F u) := by
  have left := trial_sound F u false
  have right := trial_sound F u true
  cases a : trial F u false <;> cases b : trial F u true <;>
    simp only [splitOn,a,b,combine,Within,Sound] at left right ⊢ <;> try assumption
  rintro ⟨x,yes⟩
  cases h : x u
  · exact left x h yes
  · exact right x h yes

theorem split_known (F : CNF α) (u : α) (ok : ∀b,Unate (reduce (restrict F u b))) : (splitOn F u).known=true := by
  have get (b : Bool) : (trial F u b).known=true := by
    have h := basic_complete _ (ok b)
    unfold trial
    cases z : basic (restrict F u b) <;> simp_all [Result.known,lift]
  have l := get false
  have r := get true
  cases a : trial F u false <;> cases b : trial F u true <;> simp [a,b,Result.known,splitOn,combine] at *

def keys (F : CNF α) := F.flatten.map Prod.fst

def scan (F : CNF α) : List α → Result α
  | [] => basic F
  | u::us =>
    match splitOn F u with
    | .unknown => scan F us
    | .no => .no
    | .yes a => .yes a

def solve (F : CNF α) := scan F (keys F)

theorem scan_sound (F : CNF α) (us : List α) : Sound F (scan F us) := by
  induction us with
  | nil => exact basic_sound F
  | cons u us ih =>
    have h := split_sound F u
    cases z : splitOn F u <;> simp_all [scan]

theorem solve_sound (F : CNF α) : Sound F (solve F) := scan_sound F _

private theorem scan_known (F : CNF α) (us : List α) (h : (basic F).known=true ∨ ∃u∈us,(splitOn F u).known=true) :
    (scan F us).known=true := by
  induction us with
  | nil => simpa [scan] using h
  | cons j js ih =>
    cases z : splitOn F j with
    | no => simp [scan,z,Result.known]
    | yes _ => simp [scan,z,Result.known]
    | unknown =>
      simp only [scan,z]
      apply ih
      rcases h with basic | ⟨u,mem,a⟩
      · exact Or.inl basic
      rcases List.mem_cons.mp mem with rfl|mem
      · simp [z,Result.known] at a
      · exact Or.inr ⟨u,mem,a⟩

theorem complete_at (F : CNF α) (u : α) (occurs : u∈keys F) (ok : ∀b,Unate (reduce (restrict F u b))) :
    (solve F).known=true := scan_known F _ (.inr ⟨u,occurs,split_known F u ok⟩)

theorem complete_basic (F : CNF α) (ok : Unate (reduce F)) : (solve F).known=true :=
  scan_known F _ (.inl (basic_complete F ok))

def raw (w : Word) : Result ℕ :=
  match HistoryCNF.parse w with
  | none => .no
  | some F => solve F

def read (w : Word) := (raw w).bit

theorem raw_witness (w : Word) (a : List ℕ) (hit : raw w=.yes a) :
    ∃F,HistoryCNF.parse w=some F ∧ F.eval (assignment a)=true := by
  cases h : HistoryCNF.parse w with
  | none => simp [raw,h] at hit
  | some F =>
    have good := solve_sound F
    have z : solve F=.yes a := by simpa [raw,h] using hit
    rw [z] at good
    exact ⟨F,rfl,good⟩

theorem read_sound (w : Word) (b : Bool) (hit : read w=some b) : HistoryCNF.BinarySAT w ↔ b=true := by
  cases h : HistoryCNF.parse w with
  | none => simp [read,raw,h,Result.bit] at hit; simp [HistoryCNF.BinarySAT,h,←hit]
  | some F =>
    have good := solve_sound F
    cases z : solve F with
    | unknown => simp [read,raw,h,z,Result.bit] at hit
    | no =>
      have eq : false=b := Option.some.inj (by simpa only [read,raw,h,z,Result.bit] using hit)
      subst b
      rw [z] at good
      simpa [HistoryCNF.BinarySAT,h,Models] using (show ¬Models F from good)
    | yes a =>
      have eq : true=b := Option.some.inj (by simpa only [read,raw,h,z,Result.bit] using hit)
      subst b
      rw [z] at good
      simpa [HistoryCNF.BinarySAT,h,Models] using (show Models F from ⟨assignment a,good⟩)

end PhysicalPnp.AnchoredPhaseReader
