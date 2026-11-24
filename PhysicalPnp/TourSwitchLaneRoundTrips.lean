import PhysicalPnp.TourSwitchLaneChannel

/-! Reuse a narrow link by returning the current lane number to the sender.
Each round sends one lane in each direction. The only retained history bit
records whether zero has already been revisited. Both parties keep their own
public half of the input throughout. -/
namespace PhysicalPnp.TourSwitchLaneRoundTrips

open Equiv Equiv.Perm
open TourSwitchLaneChannel (LanePerm half file)

def ticks (f : α → α) : ℕ → α → α
  | 0,s => s
  | n+1,s => ticks f n (f s)

private theorem ticks_succ (f : α → α) (n : ℕ) (s : α) : ticks f (n+1) s=f (ticks f n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (f s)

def tick (p r : Fin k → Fin k) (root : Fin k) (s : Fin k × Bool) : Fin k × Bool :=
  (r (p s.1),s.2 || (s.1 == root))

def record (p r : Fin k → Fin k) (root : Fin k) (n : ℕ) :=
  ticks (tick p r root) n (r (p root),false)

theorem trajectory (p r : LanePerm k) (root : Fin k) (n : ℕ) :
    (record p r root n).1=((r*p)^(n+1)) root ∧
    ((record p r root n).2=true ↔ ∃j,0<j ∧ j<n+1 ∧ ((r*p)^j) root=root) := by
  induction n with
  | zero => simp [record,ticks,mul_apply]
  | succ n ih =>
    have step := ticks_succ (tick p r root) n (r (p root),false)
    change record p r root (n+1)=tick p r root (record p r root n) at step
    rw [step]
    constructor
    · simp only [tick,ih.1,pow_succ' (r*p) (n+1),mul_apply]
    · simp only [tick,Bool.or_eq_true,beq_iff_eq,ih.1,ih.2]
      constructor
      · rintro (⟨j,pos,lt,arrive⟩|eq)
        · exact ⟨j,pos,by omega,arrive⟩
        · exact ⟨n+1,by omega,by omega,eq⟩
      · rintro ⟨j,pos,lt,eq⟩
        by_cases edge : j=n+1
        · exact Or.inr (edge ▸ eq)
        · exact Or.inl ⟨j,pos,by omega,eq⟩

theorem first_return {k : ℕ} (q : LanePerm k) (root : Fin k) :
    q.IsCycleOn Set.univ ↔ (q^k) root=root ∧ ∀j,0<j → j<k → (q^j) root ≠ root := by
  constructor
  · intro full
    have f : q.IsCycleOn (↑(Finset.univ : Finset (Fin k))) := by simpa using full
    refine ⟨by simpa using f.pow_card_apply (Finset.mem_univ root),?_⟩
    intro j pos lt eq
    have dvd := (f.pow_apply_eq (Finset.mem_univ root)).1 eq
    simp only [Finset.card_univ,Fintype.card_fin] at dvd
    exact (not_le_of_gt lt) (Nat.le_of_dvd pos dvd)
  · rintro ⟨_,early⟩
    let seen (i : Fin k) := (q^i.val) root
    have ordered (i j : Fin k) (lt : i.val<j.val) (eq : seen i=seen j) : False := by
      apply early (j.val-i.val) (by omega) (by have := j.isLt; omega)
      apply (q^i.val).injective
      change (q^i.val*q^(j.val-i.val)) root=(q^i.val) root
      rw [←pow_add,Nat.add_sub_of_le lt.le]
      exact eq.symm
    have inj : Function.Injective seen := by
      intro i j eq
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact (ordered i j h eq).elim
      · exact Fin.ext h
      · exact (ordered j i h eq.symm).elim
    have all (u : Fin k) : q.SameCycle root u := by
      obtain ⟨t,hit⟩ := (Finite.surjective_of_injective inj) u
      exact ⟨(t.val : ℤ),by simpa only [zpow_natCast] using hit⟩
    exact ⟨q.bijective.bijOn_univ,fun i _ j _ => (all i).symm.trans (all j)⟩

def decideFrom (p r : Fin (k+1) → Fin (k+1)) : Bool :=
  let final := record p r 0 k
  (final.1 == 0) && !final.2

theorem decision (p r : LanePerm (k+1)) :
    decideFrom p r=true ↔ TourSwitchLaneChannel.Tour p r := by
  have h := trajectory p r (0 : Fin (k+1)) k
  rw [TourSwitchLaneChannel.Tour,first_return (r*p) 0]
  simp only [decideFrom,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',h.1]
  apply and_congr_right
  intro _
  constructor
  · intro quiet j positive lt eq
    exact Bool.eq_false_iff.mp quiet (h.2.mpr ⟨j,positive,lt,eq⟩)
  · intro early
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨j,pos,lt,eq⟩ := h.2.mp hit
    exact early j pos lt eq

/-- Local unpacking may use each party's entire half. All crossing values
are lane numbers. The shared clock prescribes precisely k+1 round trips. -/
def raw (k : ℕ) (left right : Word) : Bool :=
  let p := TourSwitchLaneChannel.unpack (k+1) 0 left
  let r := TourSwitchLaneChannel.unpack (k+1) 1 right
  decideFrom p r

theorem raw_correct (p r : LanePerm (k+1)) : raw k (half 0 p) (half 1 r)=true ↔
    TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*(k+1)) (file p r)) := by
  rw [raw,TourSwitchLaneChannel.unpack_half,TourSwitchLaneChannel.unpack_half,
    decision,TourSwitchLaneChannel.file_tour]

/-- One of 2^h possible packet values, with the same capacity as h bits. -/
abbrev Packet (h : ℕ) := Fin (2^h)

def pack (room : k+1≤2^h) (i : Fin (k+1)) : Packet h := i.castLE room
def unpack (v : Packet h) : Fin (k+1) := ⟨v.val%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

@[simp] theorem roundtrip (room : k+1≤2^h) (i : Fin (k+1)) : unpack (pack room i)=i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- The sender can compute the outgoing packet with only its own permutation.
The receiver sees the packet and its own permutation and sends back a packet. -/
def outgoing (p : Fin (k+1) → Fin (k+1)) (room : k+1≤2^h) (i : Fin (k+1)) := pack room (p i)
def response (r : Fin (k+1) → Fin (k+1)) (room : k+1≤2^h) (v : Packet h) := pack room (r (unpack v))
def exchange (p r : Fin (k+1) → Fin (k+1)) (room : k+1≤2^h) (i : Fin (k+1)) : Fin (k+1) :=
  unpack (response r room (outgoing p room i))

private theorem exchange_eq (p r : Fin (k+1) → Fin (k+1)) (room : k+1≤2^h) :
    exchange p r room = r ∘ p := by funext i; simp [exchange,response,outgoing]

private theorem charged (f : α → α) (s : α) (n c : ℕ) :
    ticks (fun v : α × ℕ => (f v.1,v.2+2)) n (s,c)=(ticks f n s,c+2*n) := by
  induction n generalizing s c with
  | zero => simp [ticks]
  | succ n ih =>
    rw [ticks,ticks,ih]
    congr 1
    omega

/-- Count individual one-way packet transmissions on the actual raw halves. -/
def packetReader (k h : ℕ) (room : k+1≤2^h) (left right : Word) : Bool × ℕ :=
  let p := TourSwitchLaneChannel.unpack (k+1) 0 left
  let r := TourSwitchLaneChannel.unpack (k+1) 1 right
  let move := exchange p r room
  let first := (move 0,false)
  let step := tick id move 0
  let (final,transfers) := ticks (fun v => (step v.1,v.2+2)) k (first,2)
  ((final.1==0) && !final.2,transfers)

theorem packet_spec (room : k+1≤2^h) (left right : Word) :
    packetReader k h room left right=(raw k left right,2*(k+1)) := by
  simp only [packetReader,charged,exchange_eq,raw,decideFrom,record]
  congr 1
  omega

theorem hundred (p r : LanePerm 100) :
    let report := packetReader 99 7 (by decide) (half 0 p) (half 1 r)
    (report.1=true ↔ TourSwitchLaneChannel.Tour p r) ∧ report.2=200 := by
  dsimp only
  rw [packet_spec,raw_correct,TourSwitchLaneChannel.file_tour]
  simp

end PhysicalPnp.TourSwitchLaneRoundTrips
