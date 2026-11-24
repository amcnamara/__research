import PhysicalPnp.FixedSearchCrossingSynopsis

/-! A deterministic preparation shared by the two holders of a raw name.
Each of h bits may depend on the sender's private name and the public
history. A receiver may keep any function of that history and its name.
The last result measures how much communication is needed to install the
correct single readout bit before starting the tape. -/
namespace PhysicalPnp.FixedSearch.Crossing.Preparation

open Files (Payload)

/-- A full binary conversation. The tag at each node chooses the sender.
A shorter branch can finish its budget by sending fixed padding bits. -/
inductive Dialog (A : Type) : ℕ → Type
  | done : Dialog A 0
  | left {h} (bit : A → Bool) (next : Bool → Dialog A h) : Dialog A (h+1)
  | right {h} (bit : A → Bool) (next : Bool → Dialog A h) : Dialog A (h+1)

def transcript : {h : ℕ} → Dialog A h → A → A → Payload h
  | _,.done,_,_ => Fin.elim0
  | _,.left f next,a,b => Fin.cons (f a) (transcript (next (f a)) a b)
  | _,.right f next,a,b => Fin.cons (f b) (transcript (next (f b)) a b)

/-- Two input pairs following the same dialogue path can exchange their
left or right names while preserving the complete exchange. -/
theorem rectangle (D : Dialog A h) {a b c d : A}
    (same : transcript D a b=transcript D c d) :
    transcript D a d=transcript D a b ∧ transcript D c b=transcript D a b := by
  induction D with
  | done => exact ⟨rfl,rfl⟩
  | left f next ih =>
    have first : f a=f c := congrFun same 0
    have rest := congrArg Fin.tail same
    simp only [transcript,Fin.tail_cons,←first] at rest
    obtain ⟨ad,cb⟩ := ih (f a) rest
    simp only [transcript,←first,ad,cb,and_self]
  | right f next ih =>
    have first : f b=f d := congrFun same 0
    have rest := congrArg Fin.tail same
    simp only [transcript,Fin.tail_cons,←first] at rest
    obtain ⟨ad,cb⟩ := ih (f b) rest
    simp only [transcript,←first,ad,cb,and_self]

/-- Send the bits selected by a fixed list of local tests. -/
def send (bits : Fin h → A → Bool) : Dialog A h :=
  match h with
  | 0 => .done
  | _+1 => .left (bits 0) (fun _=>send (Fin.tail bits))

theorem send_transcript (bits : Fin h → A → Bool) (a b : A) :
    transcript (send bits) a b=fun i=>bits i a := by
  induction h with
  | zero => exact Subsingleton.elim _ _
  | succ h ih =>
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · change (transcript (send (Fin.tail bits)) a b) j=_
      rw [ih]
      rfl

/-- The receiver can compute inequality exactly from its local name and
the transcript iff the two parties can exchange at least n bits. -/
theorem installs_bit_iff (n h : ℕ) :
    (∃ (D : Dialog (Payload n) h) (read : Payload n → Payload h → Bool),
      ∀ a b, read b (transcript D a b)=decide (a≠b)) ↔ n≤h := by
  constructor
  · rintro ⟨D,read,works⟩
    have inj : Function.Injective (fun a=>transcript D a a) := by
      intro a b eq
      by_contra ne
      have mixed := (rectangle D eq).1.trans eq
      have bad : decide (a≠b)=decide (b≠b) := by rw [←works a b,mixed,works b b]
      simp [ne] at bad
    have room := Fintype.card_le_of_injective _ inj
    simp only [Payload,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at room
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp room
  · intro room
    let bits (i : Fin h) (a : Payload n) := if hy : i.val<n then a ⟨i.val,hy⟩ else false
    let recover (v : Payload h) : Payload n := fun i=>v ⟨i.val,i.isLt.trans_le room⟩
    refine ⟨send bits,(fun b v=>decide (recover v≠b)),fun a b=>?_⟩
    rw [send_transcript]
    have back : recover (fun i=>bits i a)=a := by funext i; simp [recover,bits,i.isLt]
    change decide (recover (fun i=>bits i a)≠b)=decide (a≠b)
    rw [back]

end PhysicalPnp.FixedSearch.Crossing.Preparation
