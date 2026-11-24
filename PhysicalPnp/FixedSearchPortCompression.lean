import PhysicalPnp.FixedSearchPortLog
import PhysicalPnp.FixedSearchCrossingBound

/-! On the two-unit family the complete stage-zero physical bank record
fits in one bit. The two possibilities have distinct lengths. Any native
one-bit encoder that can reproduce the record pays the raw crossing cost,
even with an arbitrary fixed decoder for the bit. -/
namespace PhysicalPnp.FixedSearch.PhysicalRace

open Crossing.Files (Payload file)

set_option maxRecDepth 4096

private theorem singleton_seek (f : α→Option Word×ℕ) (a : α) : Work.seek f [a]=f a := by
  apply Prod.ext
  · cases h : (f a).1 <;> simp [Work.seek,h]
  · cases h : (f a).1 <;> simp [Work.seek,h]

private theorem zero_cost (price : ℕ→ℕ→ℕ) (b : Bench e s) (x : Word) :
    (measure price b 0 x).2=(attemptAt price b 0 0 x).2 := by
  change (Work.seek (fun u=>Work.seek (fun i=>attemptAt price b i u x) (List.range (u+1))) [0]).2=_
  rw [singleton_seek]
  change (Work.seek (fun i=>attemptAt price b i 0 x) [0]).2=_
  rw [singleton_seek]

theorem reference_lengths (b : Bench e s) :
    (contents (log b 0 NameCost.equal).2).length=portCost 0 0 ∧
    (contents (log b 0 NameCost.separate).2).length=2*portCost 0 0 := by
  have same : NameCost.name []=NameCost.name [] := rfl
  have distinct : NameCost.name []≠NameCost.name [true] := by decide
  have charge (price : ℕ→ℕ→ℕ) :
      (measure price b 0 NameCost.equal).2=price 0 0 ∧
      (measure price b 0 NameCost.separate).2=2*price 0 0 := by
    simp only [zero_cost,attemptAt,NameCost.equal,NameCost.separate,NameCost.parse_pair,
      if_pos same,if_neg distinct,if_true,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul,and_self,and_true]
  exact ⟨(log_bits b 0 _).trans (charge portCost).1,(log_bits b 0 _).trans (charge portCost).2⟩

private theorem positive_price (i u : ℕ) : 0<portCost i u := by
  unfold portCost
  rw [history_square]
  exact Nat.mul_pos (by decide : 0<956) (Nat.add_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))

private theorem records_differ (b : Bench e s) :
    (log b 0 NameCost.equal).2 ≠ (log b 0 NameCost.separate).2 := by
  obtain ⟨one,two⟩ := reference_lengths b
  have paid := positive_price 0 0
  intro same
  rw [same,two] at one
  omega

/-- A public decoder for the complete raw port bank sequence. Both arms
replay fixed files independent of the size and spelling of the names. -/
def expand (b : Bench e s) (c : Bool) : Banks :=
  (log b 0 (if c then NameCost.separate else NameCost.equal)).2

theorem expands (b : Bench e s) (a z : Payload n) :
    expand b (decide (a≠z))=(log b 0 (file a z)).2 := by
  have same := congrArg Prod.snd (pair_report b 0 (Crossing.Files.name a) (Crossing.Files.name z))
  change (log b 0 (file a z)).2=(log b 0 (if Crossing.Files.value a=Crossing.Files.value z then
    NameCost.equal else NameCost.separate)).2 at same
  by_cases eq : a=z
  · subst z
    rw [if_pos rfl] at same
    rw [show decide (a≠a)=false by simp]
    exact same.symm
  · have ne := fun h=>eq (Crossing.Files.value_injective n h)
    rw [if_neg ne] at same
    rw [decide_eq_true eq]
    exact same.symm

/-- At every positive payload length both Boolean codes occur on real
files, and they decode to different complete sequences of port banks. -/
theorem exact_alphabet (b : Bench e s) {n : ℕ} (pos : 0<n) :
    Function.Injective (expand b) ∧
    ∀ c, ∃ a z : Payload n, (log b 0 (file a z)).2=expand b c := by
  constructor
  · intro c d eq
    cases c <;> cases d
    · rfl
    · exact False.elim (records_differ b eq)
    · exact False.elim (records_differ b eq.symm)
    · rfl
  · let zeros : Payload n := fun _=>false
    let ones : Payload n := fun _=>true
    have ne : zeros≠ones := fun h=>Bool.false_ne_true (congrFun h ⟨0,pos⟩)
    intro c
    cases c
    · exact ⟨zeros,zeros,by simpa using (expands b zeros zeros).symm⟩
    · exact ⟨zeros,ones,by simpa [ne] using (expands b zeros ones).symm⟩

/-- One fixed tape program prepares the lossless bit within the matching
quadratic upper bound at every length. Decoding time is unrestricted. -/
theorem native_encoder (b : Bench e s) (a z : Payload n) :
    ∃ c, (Last.machine.run (Last.machine.initial (file a z) []) (4*(8*n+13)^2)).control=.halt c ∧
      expand b c=(log b 0 (file a z)).2 := by
  refine ⟨decide (a≠z),?_,expands b a z⟩
  simpa only [Crossing.Files.sat] using Crossing.Files.quadratic_upper a z

/-- Relabel the two halt outcomes in the transition table, preserving
every position, written symbol, finite-state count, and transition time. -/
private def relabel (g : Bool→Bool) : Control q→Control q
  | .live i => .live i
  | .halt v => .halt (g v)

private def post (M : Machine) (g : Bool→Bool) : Machine :=
  ⟨M.extraStates,M.workSymbols,fun q s=>let v:=M.transition q s; ⟨v.move,relabel g v.control,v.write⟩⟩

private def liftConfig (M : Machine) (g : Bool→Bool) (c : M.Config) : (post M g).Config :=
  ⟨c.pos,relabel g c.control,c.tape⟩

private theorem post_step (M : Machine) (g : Bool→Bool) (c : M.Config) :
    (post M g).step (liftConfig M g c)=liftConfig M g (M.step c) := by
  obtain ⟨i,ctrl,tape⟩ := c
  cases ctrl <;> rfl

private theorem post_run (M : Machine) (g : Bool→Bool) (x : Word) (t : ℕ) :
    (post M g).run ((post M g).initial x []) t=liftConfig M g (M.run (M.initial x []) t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Machine.run,ih,post_step,Machine.run]

/-- M only promises to emit a bit that an arbitrary fixed decoder expands
into the exact bank record. A quadratic worst case follows for M itself. -/
theorem encoding_time (M : Machine) (b : Bench e s) (n : ℕ) (pos : 0<n) (decoder : Bool→Banks)
    (works : ∀a z : Payload n, ∃t c,(M.run (M.initial (file a z) []) t).control=.halt c ∧
      decoder c=(log b 0 (file a z)).2) :
    ∃a : Payload n, ∀t c,(M.run (M.initial (file a a) []) t).control=.halt c →
      n*((n-1)/Crossing.bits M)≤2*t := by
  let readBit (c : Bool) := decide (decoder c=(log b 0 NameCost.separate).2)
  have decode (a z : Payload n) (c : Bool) (right : decoder c=(log b 0 (file a z)).2) :
      readBit c=decide (a≠z) := by
    rw [←expands] at right
    by_cases eq : a=z <;> simp [readBit,right,eq,expand,records_differ b]
  have decides (a z : Payload n) : ∃t,((post M readBit).run ((post M readBit).initial (file a z) []) t).control
      =.halt (decide (a≠z)) := by
    obtain ⟨t,c,halt,code⟩ := works a z
    refine ⟨t,?_⟩
    rw [post_run]
    simp only [liftConfig,halt,relabel,decode a z c code]
  obtain ⟨a,hard⟩ := Crossing.quadratic (post M readBit) n pos decides
  refine ⟨a,fun t c halt=>hard t ?_⟩
  obtain ⟨v,d,hd,hcode⟩ := works a a
  have eq := M.halt_unique _ halt hd
  rw [post_run]
  simp only [liftConfig,halt,relabel,eq,decode a a d hcode,show decide (a≠a)=false by simp]

end PhysicalPnp.FixedSearch.PhysicalRace
