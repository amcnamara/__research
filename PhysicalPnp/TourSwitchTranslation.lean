import PhysicalPnp.TourSwitchTranslationMotion

/-! A materialized suffix table contains at most one actual flag history
per lane residue. One orientation is shared by the whole table. Prepending
a layer takes two predecessor lookups per residue and stores a list cell
with a pointer to the suffix history. -/
namespace PhysicalPnp.TourSwitchTranslation

structure Layer (s : ℕ) where
  negative : Bool
  first : Lane s
  second : Lane s
  deriving DecidableEq

abbrev Choices (s : ℕ) := Lane s × Lane s

def rotation (p : Choices s) : Layer s := ⟨false,p.1,p.2⟩

def Layer.pick (c : Layer s) (flag : Bool) := if flag then c.second else c.first
def Layer.motion (c : Layer s) (flag : Bool) : Motion s := ⟨c.negative,c.pick flag⟩

inductive Chosen : List (Layer s) → List Bool → Motion s → Prop
  | nil : Chosen [] [] (unitMotion s)
  | cons (f : Bool) (tail : Chosen cs fs t) :
      Chosen (c::cs) (f::fs) (followed (c.motion f) t)

theorem Chosen.length_eq (h : Chosen cs fs t) : fs.length=cs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

structure Bank (s : ℕ) where
  negative : Bool
  table : Vector (Option (List Bool)) (s+1)

def Bank.get (B : Bank s) (r : Lane s) := B.table.get r
def previous (B : Bank s) (c : Layer s) (f : Bool) (r : Lane s) := r-signed B.negative (c.pick f)

def entry (B : Bank s) (c : Layer s) (r : Lane s) : Option (List Bool) :=
  match B.get (previous B c false r) with
  | some fs => some (false::fs)
  | none => (B.get (previous B c true r)).map (true::·)

def table : List (Layer s) → Bank s
  | [] => ⟨false,Vector.ofFn (fun r => if r=0 then some [] else none)⟩
  | c::cs =>
    let B := table cs
    ⟨c.negative ^^ B.negative, Vector.ofFn (entry B c)⟩

@[simp] theorem table_nil_get (r : Lane s) :
    (table ([] : List (Layer s))).get r = if r=0 then some [] else none := by simp [table,Bank.get,Vector.get]

@[simp] theorem table_cons_get (c : Layer s) (cs : List (Layer s)) (r : Lane s) :
    (table (c::cs)).get r = entry (table cs) c r := by simp [table,Bank.get,Vector.get]

private theorem entry_from (B : Bank s) (c : Layer s) (r : Lane s) (fs : List Bool)
    (hit : entry B c r=some fs) :
    ∃ f tail, fs=f::tail ∧ B.get (previous B c f r)=some tail := by
  cases h : B.get (previous B c false r) with
  | some a =>
    have eq : false::a=fs := Option.some.inj (by simpa [entry,h] using hit)
    exact ⟨false,a,eq.symm,h⟩
  | none =>
    cases h' : B.get (previous B c true r) with
    | none => simp [entry,h,h'] at hit
    | some a =>
      have eq : true::a=fs := Option.some.inj (by simpa [entry,h,h'] using hit)
      exact ⟨true,a,eq.symm,h'⟩

private theorem entry_exists (B : Bank s) (c : Layer s) (r : Lane s) (f : Bool) (fs : List Bool)
    (hit : B.get (previous B c f r)=some fs) : ∃ xs, entry B c r=some xs := by
  cases f
  · exact ⟨false::fs,by simp [entry,hit]⟩
  · cases h : B.get (previous B c false r) <;> simp [entry,h,hit]

theorem stored (cs : List (Layer s)) (r : Lane s) (fs : List Bool) (hit : (table cs).get r=some fs) :
    Chosen cs fs ⟨(table cs).negative,r⟩ := by
  induction cs generalizing r fs with
  | nil =>
    rw [table_nil_get] at hit
    split at hit
    · subst r; cases hit; exact .nil
    · contradiction
  | cons c cs ih =>
    rw [table_cons_get] at hit
    obtain ⟨f,tail,rfl,prev⟩ := entry_from _ _ _ _ hit
    have h := Chosen.cons (c:=c) f (ih _ _ prev)
    convert h using 1
    apply (congrArg (Motion.mk ((table (c::cs)).negative)))
    change r=signed (table cs).negative (c.pick f)+(r-signed (table cs).negative (c.pick f))
    abel

theorem represented (h : Chosen cs fs t) :
    (table cs).negative=t.negative ∧ ∃ chosenFlags, (table cs).get t.offset=some chosenFlags := by
  induction h with
  | nil => exact ⟨rfl,[],by simp [unitMotion]⟩
  | @cons cs fs t c f h ih =>
    obtain ⟨neg,bs,hb⟩ := ih
    refine ⟨congrArg (c.negative ^^ ·) neg,?_⟩
    rw [table_cons_get]
    apply entry_exists _ _ _ f bs
    have back : previous (table cs) c f (followed (c.motion f) t).offset=t.offset := by
      simp [previous,followed,Layer.motion,neg,add_comm]
    rwa [back]

def eligible (B : Bank s) (r : Lane s) : Bool := (B.get r).isSome && accepts ⟨B.negative,r⟩

def answer (B : Bank s) : Option (List Bool) :=
  ((List.finRange (s+1)).find? (eligible B)).bind B.get

def solve (cs : List (Layer s)) := answer (table cs)

theorem solve_sound (cs : List (Layer s)) (fs : List Bool) (hit : solve cs=some fs) :
    ∃ t, Chosen cs fs t ∧ t.perm.IsCycleOn Set.univ := by
  let B := table cs
  cases search : (List.finRange (s+1)).find? (eligible B) with
  | none => simp [solve,answer,←show B=table cs from rfl,search] at hit
  | some r =>
    have yes := List.find?_some search
    obtain ⟨_,test⟩ := Bool.and_eq_true_iff.mp yes
    have stored_ : B.get r=some fs := by simpa [solve,answer,←show B=table cs from rfl,search] using hit
    exact ⟨_,stored cs r fs stored_,(accepts_iff _).mp test⟩

theorem solve_iff (cs : List (Layer s)) : (solve cs).isSome=true ↔
    ∃ fs t, Chosen cs fs t ∧ t.perm.IsCycleOn Set.univ := by
  constructor
  · intro yes
    obtain ⟨fs,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨fs,solve_sound _ _ hit⟩
  · rintro ⟨fs,t,h,cycle⟩
    obtain ⟨neg,bs,hit⟩ := represented h
    let B := table cs
    have possible : eligible B t.offset=true := by
      simp [B,eligible,hit,neg,(accepts_iff t).2 cycle]
    cases eq : (List.finRange (s+1)).find? (eligible B) with
    | none => exact False.elim (List.find?_eq_none.mp eq _ (List.mem_finRange _) possible)
    | some r =>
      have yes : eligible B r = true := List.find?_some eq
      have rhs := (Bool.and_eq_true_iff.mp yes).1
      simpa [solve,answer,←show B=table cs from rfl,eq] using rhs

end PhysicalPnp.TourSwitchTranslation
