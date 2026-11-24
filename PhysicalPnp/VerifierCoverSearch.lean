import PhysicalPnp.VerifierCoverPersistence
import Mathlib.Data.List.FinRange

/-! Deterministic branching above the half-integral optimum. A coordinate
that can be pinned at no extra fractional cost needs only one child.
Both children are explored only when each feasible branch increases cost. -/
namespace PhysicalPnp.VerifierCoverSearch

open VerifierCoverRelax

abbrev Solver (n : ℕ) := Pins n → Option (Half n)
structure Certified (E : Edges n) (O : Solver n) : Prop where
  optimal : ∀ p u, O p=some u → Optimal E p u
  complete : ∀ p u, Feasible E p u → (O p).isSome=true

structure Report (n : ℕ) where
  answer : Option (Fin n → Bool)
  probes : ℕ

private def empty : Report n := ⟨none,0⟩
private def carry (a : Report n) : Report n := ⟨a.answer,2+a.probes⟩
private def both (a b : Report n) : Report n := ⟨a.answer.orElse (fun _ => b.answer),2+a.probes+b.probes⟩
private def same (u : Half n) (o : Option (Half n)) := o.any (fun v => cost v == cost u)
private def asBits (u : Half n) (i : Fin n) := decide (u i=2)

/-- Thunks ensure that a discarded zero-cost alternative is never run.
Both LP tests have already been computed by the parent. -/
private def choose (u : Half n) (lo hi : Option (Half n)) (left right : Unit → Report n) : Report n :=
  if same u lo then carry (left ()) else
  if same u hi then carry (right ()) else both (left ()) (right ())

def walk (O : Solver n) (B : ℕ) : List (Fin n) → Pins n → Option (Half n) → Report n
  | _, _, none => empty
  | [], _, some u => if cost u≤B then ⟨some (asBits u),0⟩ else empty
  | i::is, p, some u =>
    if cost u≤B then
      let low := pin p i false
      let high := pin p i true
      let lo := O low
      let hi := O high
      choose u lo hi (fun _ => walk O B is low lo) (fun _ => walk O B is high hi)
    else empty

def run (O : Solver n) (B : ℕ) : Report n :=
  let p : Pins n := fun _ => none
  let top := walk O B (List.finRange n) p (O p)
  ⟨top.answer,top.probes+1⟩

def Target (E : Edges n) (p : Pins n) (B : ℕ) (a : Fin n → Bool) :=
  Feasible E p (integral a) ∧ cost (integral a)≤B

private def Represents (P : α → Prop) (s : Option α) :=
  (∀ a, s=some a → P a) ∧ ((∃a,P a) → s.isSome=true)

private theorem impossible {P : α → Prop} (h : ∀ a, ¬P a) : Represents P none :=
  ⟨by simp,fun ⟨a,yes⟩ => (h a yes).elim⟩

private theorem promote {P Q : α → Prop} {a : Option α} (rep : Represents Q a)
    (sub : ∀ v,Q v → P v) (exists_ : (∃v,P v) → ∃v,Q v) : Represents P a :=
  ⟨fun v h => sub v (rep.1 v h),fun ready => rep.2 (exists_ ready)⟩

private theorem joined {P Q R : α → Prop} {a b : Option α} (left : Represents Q a) (right : Represents R b)
    (subL : ∀ v,Q v → P v) (subR : ∀ v,R v → P v) (split : (∃ v,P v) → (∃v,Q v) ∨ (∃v,R v)) :
    Represents P (a.orElse (fun _ => b)) := by
  cases a with
  | some v =>
    exact ⟨fun w h => (Option.some.inj h) ▸ subL v (left.1 v rfl),fun _ => rfl⟩
  | none =>
    refine ⟨fun v w => subR v (right.1 v w),?_⟩
    intro yes
    rcases split yes with h|h
    · exact (Bool.false_ne_true (left.2 h)).elim
    · exact right.2 h

private def Domain (p : Pins n) (is : List (Fin n)) := ∀ i, p i=none ↔ i∈is

private theorem smaller {p : Pins n} {i : Fin n} {is : List (Fin n)} (dom : Domain p (i::is))
    (distinct : (i::is).Nodup) (b : Bool) : Domain (pin p i b) is := by
  intro j
  by_cases h : j=i
  · subst j; simp [pin,(List.nodup_cons.mp distinct).1]
  · simpa [pin,Function.update_of_ne h,h] using dom j

private theorem full {p : Pins n} {u : Half n} {E : Edges n} (dom : Domain p []) (ok : Feasible E p u) :
    integral (asBits u)=u := by
  funext i
  cases v : p i with
  | none => exact (List.not_mem_nil ((dom i).mp v)).elim
  | some b =>
    have eq := ok.2 i b v
    have matched : u i=label b := by apply Fin.ext; cases b <;> exact eq
    change label (decide (u i=2))=u i
    rw [matched]
    cases b <;> decide

private theorem child_transfer {B : ℕ} {E : Edges n} {O : Solver n} (cert : Certified E O)
    {p : Pins n} {i : Fin n} (free : p i=none) {u : Half n} (opt : Optimal E p u) (b : Bool)
    (equal : same u (O (pin p i b))=true) :
    (∃a,Target E p B a) → ∃a,Target E (pin p i b) B a := by
  rintro ⟨a,ok,cap⟩
  cases h : O (pin p i b) with
  | none => simp [same,h] at equal
  | some v =>
    have price : cost v=cost u := by simpa [same,h] using equal
    obtain ⟨a',good,le⟩ := keeps_budget free opt (cert.optimal _ _ h).1 price ok
    exact ⟨a',good,le.trans cap⟩

private theorem walk_correct {E : Edges n} {O : Solver n} (cert : Certified E O) (B : ℕ)
    (is : List (Fin n)) (p : Pins n) (nd : is.Nodup) (dom : Domain p is) :
    Represents (Target E p B) (walk O B is p (O p)).answer := by
  induction is generalizing p with
  | nil =>
    cases got : O p with
    | none =>
      apply impossible
      rintro a ⟨ok,_⟩
      have h := cert.complete p _ ok
      simp [got] at h
    | some u =>
      have opt := cert.optimal _ _ got
      by_cases within : cost u≤B
      · simp only [walk,within,↓reduceIte]
        refine ⟨fun a ha => ?_,fun _ => rfl⟩
        obtain rfl := Option.some.inj ha
        exact ⟨by rw [full dom opt.1]; exact opt.1,by rwa [full dom opt.1]⟩
      · simp only [walk,within,↓reduceIte]
        exact impossible (fun _ h => within ((opt.2 _ h.1).trans h.2))
  | cons i is ih =>
    cases got : O p with
    | none =>
      apply impossible
      rintro a ⟨ok,_⟩
      have h := cert.complete p _ ok
      simp [got] at h
    | some u =>
      have opt := cert.optimal _ _ got
      by_cases within : cost u≤B
      · simp only [walk,within,↓reduceIte]
        have free : p i=none := (dom i).mpr List.mem_cons_self
        have kids (b : Bool) := ih (pin p i b) (List.nodup_cons.mp nd).2 (smaller dom nd b)
        have sub (b : Bool) a (h : Target E (pin p i b) B a) : Target E p B a :=
          ⟨((pin_iff free b).mp h.1).1,h.2⟩
        unfold choose
        split
        next keeps => exact promote (kids false) (sub false) (child_transfer cert free opt false keeps)
        next =>
          split
          next keeps => exact promote (kids true) (sub true) (child_transfer cert free opt true keeps)
          next =>
            apply joined (kids false) (kids true) (sub false) (sub true)
            rintro ⟨a,good,cap⟩
            have child : Target E (pin p i (a i)) B a := ⟨(pin_iff free _).mpr ⟨good,rfl⟩,cap⟩
            cases h : a i with
            | false => exact Or.inl ⟨a,by rwa [h] at child⟩
            | true => exact Or.inr ⟨a,by rwa [h] at child⟩
      · simp only [walk,within,↓reduceIte]
        exact impossible (fun _ h => within ((opt.2 _ h.1).trans h.2))

theorem sound {E : Edges n} {O : Solver n} (cert : Certified E O) (B : ℕ) (a : Fin n → Bool)
    (found : (run O B).answer=some a) : Target E (fun _ => none) B a := by
  exact (walk_correct cert B (List.finRange n) _ (List.nodup_finRange _) (by intro i; simp)).1 a found

theorem complete {E : Edges n} {O : Solver n} (cert : Certified E O) (B : ℕ) (a : Fin n → Bool)
    (ok : Target E (fun _ => none) B a) : (run O B).answer.isSome=true := by
  exact (walk_correct cert B (List.finRange n) _ (List.nodup_finRange _) (by intro i; simp)).2 ⟨a,ok⟩

end PhysicalPnp.VerifierCoverSearch
