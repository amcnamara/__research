import PhysicalPnp.VerifierMaskHornHybrid

/-! Each independent draw can be implemented from exactly one fair bit
per sign slot. The executable writer fills the non-sign positions with
zero in a single pass over the public slot pattern. -/
namespace PhysicalPnp.VerifierMaskHornHybrid

open VerifierMaskSlots (masks slots)
open VerifierMaskHybrid (pool)
open VerifierMaskSlotSuperposition (h)
open VerifierProjectionLine (Fiber)

/-- Read a seed bit only at true positions in the public slot pattern. -/
def fill : Word→Word→Word
  | [],_=>[]
  | false::s,r=>false::fill s r
  | true::s,r=>r.headD false::fill s r.tail

private def payload : Word→Word→Word
  | true::s,b::w=>b::payload s w
  | false::s,_::w=>payload s w
  | _,_=>[]

private theorem fill_allowed (s r : Word) : fill s r∈masks s := by
  induction s generalizing r with
  | nil=>simp [fill,masks]
  | cons flag s ih=>
    cases flag with
    | false=>exact List.mem_map.mpr ⟨_,ih r,rfl⟩
    | true=>
      cases bit:r.headD false with
      | false=>exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih r.tail,by simp only [fill,bit]⟩)
      | true=>exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih r.tail,by simp only [fill,bit]⟩)

private theorem payload_fill (s r : Word) (size : r.length=s.count true) : payload s (fill s r)=r := by
  induction s generalizing r with
  | nil=>simp at size; simp [fill,payload,size]
  | cons flag s ih=>
    cases flag with
    | false=>exact ih r (by simpa [List.count_cons] using size)
    | true=>
      cases r with
      | nil=>simp [List.count_cons] at size
      | cons b r=>simp [fill,payload,ih r (by simpa [List.count_cons] using size)]

private theorem fill_payload (s w : Word) (allowed : w∈masks s) :
    (payload s w).length=s.count true ∧ fill s (payload s w)=w := by
  induction s generalizing w with
  | nil=>
    have empty:w=[] := by simpa [masks] using allowed
    subst w
    decide
  | cons flag s ih=>
    cases flag with
    | false=>
      obtain ⟨t,ht,rfl⟩:=List.mem_map.mp allowed
      obtain ⟨length_,eq⟩:=ih t ht
      simp [fill,payload,List.count_cons,length_,eq]
    | true=>
      obtain left|right:=List.mem_append.mp allowed
      · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp left
        obtain ⟨length_,eq⟩:=ih t ht
        simp [fill,payload,List.count_cons,length_,eq]
      · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp right
        obtain ⟨length_,eq⟩:=ih t ht
        simp [fill,payload,List.count_cons,length_,eq]

abbrev Seed (x : Word) := Fin (h x)→Bool

def draw (x : Word) (r : Seed x) : pool x :=
  ⟨fill (slots .top x) (List.ofFn r),List.mem_toFinset.mpr (fill_allowed _ _)⟩

private theorem fill_length (s r : Word) : (fill s r).length=s.length := by
  induction s generalizing r with
  | nil=>rfl
  | cons b s ih=>cases b <;> simp [fill,ih]

theorem draw_length (x : Word) (r : Seed x) : (draw x r).val.length=x.length := by
  simp [draw,fill_length]

/-- Starting from the native paired input tape, this is the single-head
verifier operation used to test one generated candidate. -/
theorem native_trial (x : Word) (r : Seed x) :
    (BinarySATMembership.verifier.run (BinarySATMembership.verifier.initial x (draw x r).val)
      (BinarySATMembership.clock.eval x.length)).control=.halt (BinarySATVerifier.accepts x (draw x r).val) :=
  BinarySATMembership.verifies x _ (draw_length x r).le

private theorem draw_injective (x : Word) : Function.Injective (draw x) := by
  intro u v same
  have recovered:=congrArg (fun w : pool x=>payload (slots .top x) w.val) same
  change payload (slots .top x) (fill _ (List.ofFn u))=payload (slots .top x) (fill _ (List.ofFn v)) at recovered
  rw [payload_fill _ _ (by simp [h]),payload_fill _ _ (by simp [h])] at recovered
  exact List.ofFn_injective recovered

private def unpack (x : Word) (w : pool x) : Seed x :=
  fun i=>(payload (slots .top x) w.val)[i.val]'(by
    rw [(fill_payload _ _ (List.mem_toFinset.mp w.property)).1]; exact i.isLt)

private theorem inverse (x : Word) (w : pool x) : draw x (unpack x w)=w := by
  apply Subtype.ext
  obtain ⟨length_,eq⟩:=fill_payload (slots .top x) w.val (List.mem_toFinset.mp w.property)
  have recovered:List.ofFn (unpack x w)=payload (slots .top x) w.val := by
    apply List.ext_getElem
    · simp [length_,h]
    · intro i h₁ h₂
      simp [unpack]
  change fill _ (List.ofFn (unpack x w))=w.val
  rwa [recovered]

def coinEquiv (x : Word) : Seed x ≃ pool x where
  toFun:=draw x
  invFun:=unpack x
  left_inv r:=draw_injective x (inverse x (draw x r))
  right_inv:=inverse x

def fair (k : ℕ) (x : Word) (tape : Fin q→Seed x) := report k x (fun i=>draw x (tape i))

abbrev CoinFailures (k : ℕ) (x : Word) (q : ℕ) := {tape : Fin q→Seed x // (fair k x tape).answer=none}

def coinFailures (k : ℕ) (x : Word) (q : ℕ) : CoinFailures k x q ≃ Failures k x q :=
  (Equiv.piCongrRight (fun _ : Fin q=>coinEquiv x)).subtypeEquiv (fun _=>Iff.rfl)

theorem fair_failure_count (k : ℕ) (x : Word) (q : ℕ) : Nat.card (CoinFailures k x q)=
    if (VerifierMaskHornSelect.recover k x).isSome then 0 else (2^h x-Nat.card (Fiber x true))^q :=
  (Nat.card_congr (coinFailures k x q)).trans (failure_count k x q)

theorem fair_total (x : Word) (q : ℕ) : Nat.card (Fin q→Seed x)=2^(q*h x) := by
  rw [Nat.mul_comm,pow_mul]
  simp [Seed,Nat.card_eq_fintype_card,Fintype.card_fun]

theorem fair_sound (k : ℕ) (x w : Word) (tape : Fin q→Seed x) (ok : (fair k x tape).answer=some w) :
    BinarySATVerifier.accepts x w=true := sound k x w _ ok

end PhysicalPnp.VerifierMaskHornHybrid
