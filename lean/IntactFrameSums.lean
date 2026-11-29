import RobustIntactFibers
import IndependentBlockSum

/-! Finite tables indexed by the named wires and by the six high bits at each gate. -/
namespace RobustLift.Positive
open RobustLift

def lookupTable [DecidableEq α] (fallback : β) : List α → List β → α → β
  | k::ks,b::bs,x => if x=k then b else lookupTable fallback ks bs x
  | _,_,_ => fallback

theorem tabulate_lookup [DecidableEq α] (d : β) (ks : List α) (bs : List β)
    (unique : ks.Nodup) (size : bs.length=ks.length) : ks.map (lookupTable d ks bs)=bs := by
  induction ks generalizing bs with
  | nil => cases bs <;> simp_all
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    cases bs with
    | nil => cases size
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at size
      rw [List.map_cons,show lookupTable d (k::ks) (b::bs) k=b by simp [lookupTable]]
      congr 1
      calc
        _ = ks.map (lookupTable d ks bs) := List.map_congr_left (fun x hx => by
          have ne : x≠k := fun eq => fresh (eq ▸ hx)
          simp [lookupTable,ne])
        _ = bs := ih bs tail size

theorem recorded_lookup [DecidableEq α] (d : β) (ks : List α) (f : α → β) (k : α) (hk : k ∈ ks) :
    lookupTable d ks (ks.map f) k=f k := by
  induction ks with
  | nil => cases hk
  | cons j js ih =>
    by_cases eq : k=j
    · simp [eq,lookupTable]
    · simp [lookupTable,eq,ih ((List.mem_cons.mp hk).resolve_left eq)]

theorem words_unique (letters : List β) (distinct : letters.Nodup) (ks : List α) :
    (IndependentBlockSum.tuples (fun _ => letters) ks).Nodup := by
  induction ks with
  | nil => simp [IndependentBlockSum.tuples]
  | cons x xs ih =>
    apply List.pairwise_flatMap.mpr
    refine ⟨fun a _ => nodup_map_on _ _ ih (fun _ _ _ _ eq => (List.cons.inj eq).2),?_⟩
    apply distinct.imp
    rintro a b ne l hl r hr eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    exact ne (List.cons.inj eq).1

theorem words_contain (letters : List β) (all : ∀ b, b ∈ letters) (ks : List α) (f : α → β) :
    ks.map f ∈ IndependentBlockSum.tuples (fun _ => letters) ks := by
  induction ks with
  | nil => simp [IndependentBlockSum.tuples]
  | cons k ks ih => exact List.mem_flatMap.mpr ⟨f k,all _,List.mem_map.mpr ⟨ks.map f,ih,rfl⟩⟩

theorem word_length (letters : List β) (ks : List α) (xs : List β)
    (hx : xs ∈ IndependentBlockSum.tuples (fun _ => letters) ks) : xs.length=ks.length := by
  induction ks generalizing xs with
  | nil => simp [IndependentBlockSum.tuples] at hx; simp [hx]
  | cons k ks ih =>
    obtain ⟨b,_,found⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp found
    exact congrArg Nat.succ (ih ys hy)

theorem total_sum (xs : List α) (f : α → Nat) : total f xs=(xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]

theorem read_weight (ks : List α) (f : α → β) (localWeight : α → β → Nat) :
    IndependentBlockSum.weight localWeight ks (ks.map f)=
      IndependentBlockSum.product (ks.map (fun k => localWeight k (f k))) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [IndependentBlockSum.weight,IndependentBlockSum.product,ih]

theorem sum_table_product [DecidableEq α] (d : β) (ks : List α) (unique : ks.Nodup)
    (letters : List β) (localWeight : α → β → Nat) :
    total (fun bs => IndependentBlockSum.product (ks.map (fun k => localWeight k (lookupTable d ks bs k))))
      (IndependentBlockSum.tuples (fun _ => letters) ks) =
      IndependentBlockSum.product (ks.map (fun k => total (localWeight k) letters)) := by
  simp only [total_sum]
  rw [←IndependentBlockSum.sumProduct (fun _ => letters) localWeight ks]
  apply congrArg List.sum
  apply List.map_congr_left; intro bs hb
  rw [←read_weight,tabulate_lookup _ _ _ unique (word_length _ _ _ hb)]

abbrev SixPack := Bool × Bool × Bool × Bool × Bool × Bool
def capture (f : Fin 6 → Bool) : SixPack := (f 0,f 1,f 2,f 3,f 4,f 5)
def useSix (p : SixPack) := six p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

theorem capture_use (p : SixPack) : capture (useSix p)=p := rfl

theorem use_capture (f : Fin 6 → Bool) : useSix (capture f)=f := by
  funext j
  have cases' : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases cases' j with e|e|e|e|e|e <;> subst j <;> rfl

def highAlphabet : List SixPack := (List.range 64).map (fun i => capture (highBits i))
def lowHigh : SixPack := capture (fun _ => false)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem high_unique : highAlphabet.Nodup := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem high_present (h : SixPack) : h ∈ highAlphabet := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact (by decide : ∀ a b c d e f : Bool, (a,b,c,d,e,f) ∈ highAlphabet) a b c d e f

end RobustLift.Positive
