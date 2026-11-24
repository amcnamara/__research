import PhysicalPnp.BinarySATMembership

/-! On any accepted mask, only literal signs can carry a one. Their locations
are a deterministic function of the public bits alone. Count all compatible
masks on the original raw word, including noncanonical variable spellings. -/
namespace PhysicalPnp.VerifierMaskSlots

open BinarySATGrammar (State Tape step run)
open BinarySATVerifier (accepts)

inductive Phase | top | clause | sign | tag | digit | stop
  deriving DecidableEq, Fintype

def next : Phase → Bool → Phase
  | .top,b => if b then .clause else .stop
  | .clause,b => if b then .sign else .top
  | .sign,_ => .tag
  | .tag,b => if b then .digit else .clause
  | .digit,_ => .tag
  | .stop,_ => .stop

def slots (q : Phase) : Word → Word
  | [] => []
  | b::x => decide (q=.sign)::slots (next q b) x

@[simp] theorem slot_length (q : Phase) (x : Word) : (slots q x).length=x.length := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih => simp [slots,ih]

private def credit : Phase → ℕ | .clause => 1 | .sign => 2 | _ => 0

private theorem capacity (q : Phase) (x : Word) : 3*(slots q x).count true ≤ x.length+credit q := by
  induction x generalizing q with
  | nil => simp [slots]
  | cons b x ih =>
    have prev := ih (next q b)
    cases q <;> cases b <;> simp [slots,credit,next,List.count_cons] at * <;> omega

/-- At most one third of all private bits can be undetermined on any raw file. -/
theorem third (x : Word) : 3*(slots .top x).count true ≤ x.length := by simpa [credit] using capacity .top x

private def phase : State → Phase
  | .top => .top | .clause _ => .clause | .sign _ => .sign | .tag _ => .tag | .digit _ => .digit
  | .bad | .done => .stop

private theorem move (q : State) (b f : Bool) (ok : step q b f ≠ .bad) :
    phase (step q b f)=next (phase q) b ∧ (f=true → phase q=.sign) := by
  cases q <;> cases b <;> cases f <;> simp_all [phase,next,step]

/-- Enumerate the allowed flags, independently of the verification constraint. -/
def masks : Word → List Word
  | [] => [[]]
  | false::s => (masks s).map (false :: ·)
  | true::s => (masks s).map (false :: ·) ++ (masks s).map (true :: ·)

theorem length_masks (s : Word) : (masks s).length=2^(s.count true) := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [masks,ih,List.count_cons,pow_succ]; omega

theorem masks_nodup (s : Word) : (masks s).Nodup := by
  have inject (b : Bool) : Function.Injective (List.cons (α:=Bool) b) := fun _ _ h=> (List.cons.inj h).2
  induction s with
  | nil => simp [masks]
  | cons b s ih =>
    cases b with
    | false => exact List.Nodup.map (inject false) ih
    | true =>
      apply List.nodup_append.mpr ⟨List.Nodup.map (inject false) ih,List.Nodup.map (inject true) ih,?_⟩
      intro w h₁ h₂
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h₁
      simp at h₂

private theorem bad (t : Tape) : run .bad t=.bad := by induction t with | nil => rfl | cons p t ih => exact ih

private theorem supported (q : State) (t : Tape) (ok : run q t=.done) :
    t.map Prod.snd ∈ masks (slots (phase q) (t.map Prod.fst)) := by
  induction t generalizing q with
  | nil => simp [masks,slots]
  | cons p t ih =>
    rcases p with ⟨b,f⟩
    change run (step q b f) t=.done at ok
    have live : step q b f≠.bad := by intro h; rw [h,bad] at ok; contradiction
    obtain ⟨shape,flag⟩ := move q b f live
    have tail := ih _ ok
    rw [shape] at tail
    cases f <;> by_cases sign : phase q=.sign <;> simp_all [slots,masks]

def candidates (x : Word) := (masks (slots .top x)).filter (accepts x)

theorem mem_iff (x w : Word) : w∈candidates x ↔ accepts x w=true := by
  refine ⟨fun h=>(List.mem_filter.mp h).2,fun hit=>List.mem_filter.mpr ⟨?_,hit⟩⟩
  obtain ⟨len,valid,_⟩ := (BinarySATMembership.accepts_iff x w).mp hit
  have good : run .top (x.zip w)=.done := of_decide_eq_true valid
  have h := supported .top _ good
  simpa [phase,List.map_fst_zip,List.map_snd_zip,len] using h

theorem candidates_nodup (x : Word) : (candidates x).Nodup := (masks_nodup _).filter _

theorem count_bound (x : Word) : (candidates x).length ≤ 2^(x.length/3) := calc
  _ ≤ (masks (slots .top x)).length := List.length_filter_le ..
  _ = _ := length_masks _
  _ ≤ _ := Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le (by decide : 0<3)).mpr (by simpa [Nat.mul_comm] using third x))

end PhysicalPnp.VerifierMaskSlots
