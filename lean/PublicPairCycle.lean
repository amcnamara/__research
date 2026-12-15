import PublicLostDirections

/-! Rotate the same partners around a single cycle. At a retained candidate
the last bit is the parity of the data; outside the candidates there must be
a mismatch, even with every entry of the moved segment zero. -/

namespace PublicPairCycle

open PublicMissingSyndrome PublicLostDirections

/-- Program rows in pairs use the same two partner names for either value. -/
theorem exchange (u v pay b : Bool) :
    let d := u
    let f := v ^^ pay
    ((d ^^ (if b then pay else false)), (f ^^ (if b then false else pay))) =
      (u ^^ (b && pay), v ^^ (b && pay)) := by
  cases u <;> cases v <;> cases pay <;> cases b <;> rfl

variable {I K : Type} {d : ℕ}

abbrev Names (d : ℕ) := Option (Fin d)
abbrev Bits := ℕ → Bool

def index (d i : ℕ) : Names d :=
  if h : i < d then some ⟨i,h⟩ else none

def seq (w : Witness (Names d)) (i : ℕ) := w (index d i)

def running (v : Bits) : Bits
  | 0 => false
  | i+1 => v i ^^ running v i

def agrees (d : ℕ) (v z : Bits) : Prop :=
  (∀ i, i < d → (v i ^^ z i) = z (i+1)) ∧ (v d ^^ z d) = z 0

theorem wrap (w : Witness (Names d)) :
    agrees d (seq w) (running (seq w)) ↔ w none = running (seq w) d := by
  constructor
  · intro h
    have q := h.2
    have eq : seq w d = w none := by simp [seq,index]
    rw [eq] at q
    simpa [running] using q
  · intro h
    refine ⟨fun _ _ => rfl, ?_⟩
    have eq : seq w d = w none := by simp [seq,index]
    rw [eq,h]
    simp [running]

open scoped Classical in
noncomputable def shield (d : ℕ) (v : Bits) : Bits :=
  fun i => decide ((∀ j, j ≤ d → v j = false) ∧ i = 1)

theorem mismatch (hd : 0 < d) (v : Bits) : ¬ agrees d v (shield d v) := by
  intro h
  by_cases hz : ∀ i, i ≤ d → v i = false
  · have q := h.1 0 hd
    simp [shield,hz,hz 0 (Nat.zero_le d)] at q
    obtain ⟨x,hx,hit⟩ := q
    rw [hz x hx] at hit
    contradiction
  · apply hz
    intro i hi
    rcases lt_or_eq_of_le hi with lt | rfl
    · simpa [shield,hz] using h.1 i lt
    · simpa [shield,hz] using h.2

abbrev Chart (I : Type) (d : ℕ) (K : Type) := Label (Option I) (Names d) K
variable {fill : Chart I d K → Prop}

def seg (y : Chart I d K) : Bits :=
  fun i => y.matrix (some none) (some (index d i))

def kept (y : Chart I d K) : Prop :=
  y.reserve = false ∧ (∀ k, y.pad k = false) ∧
    (∀ i, y.matrix i none = slot i) ∧
    (∀ i, slot i = false → ∀ j : Names d, y.matrix i (some j) = false)

variable (V : Test I (Names d)) (a : Program I)

noncomputable def partners (x : Word (Option I) (Names d) K fill) : Bits :=
  match x with
  | .ordinary y _ => shield d (seg y)
  | .spare y _ _ => shield d (seg y)
  | .copy _ w => running (seq w)

def rematched (x : Word (Option I) (Names d) K fill) : Prop :=
  kept (original V a x) ∧ agrees d (seg (original V a x)) (partners x)

theorem equivalent (hd : 0 < d)
    (checked : ∀ w, V a w = true → w none = running (seq w) d)
    (x : Word (Option I) (Names d) K fill) :
    rematched V a x ↔ passes V a (fun _ => False) x := by
  constructor
  · rintro ⟨⟨hr,hp,hc,ht⟩,cycle⟩
    refine ⟨?_,hr,hp,hc,ht,fun _ h => h.elim⟩
    cases x with
    | ordinary y h => exact (mismatch hd (seg y) cycle).elim
    | spare y h r => exact (mismatch hd (seg y) cycle).elim
    | copy => rfl
  · intro test
    obtain ⟨w,rfl,ok⟩ := (exact_word V a _ x).mp test
    have cut : kept (original V a (.copy (fill := fill) (extend a true) w)) :=
      ⟨test.2.1,test.2.2.1,test.2.2.2.1,test.2.2.2.2.1⟩
    refine ⟨cut, ?_⟩
    rw [copied V a w ok]
    exact (wrap w).mpr (checked w ok)

theorem same_trials (hd : 0 < d)
    (checked : ∀ w, V a w = true → w none = running (seq w) d)
    (j : Names d) (z b : Bool) :
    (∃ x : Word (Option I) (Names d) K fill, rematched V a x ∧ (z ^^ tap j x) = b) ↔
    feasible (ignoreBit V) (extend a false) j fill hole z b := by
  simp only [equivalent V a hd checked]
  exact same_signed_answer V a _ j z b

#print axioms exchange
#print axioms wrap
#print axioms mismatch
#print axioms equivalent
#print axioms same_trials

end PublicPairCycle
