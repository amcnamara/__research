import PhysicalPnp.ClauseSyndromeQuotientBinary
import PhysicalPnp.ClauseSyndromeFiber

/-! Two private parity readings per source cell suffice to give every physical
cell two distinct nonzero columns. The companion cell repeats the chosen
private tag, so a zero private output forces both physical actions to agree. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient.Tags

open scoped symmDiff
open Fiber (prependBit)
open Independent (head tail)

def pack (l h : Bool) (s : Signal r) := prependBit l (prependBit h s)

private theorem prefix_inj (a b : Bool) (s t : Signal r) :
    prependBit a s=prependBit b t ↔ a=b ∧ s=t := by
  constructor
  · intro eq
    exact ⟨by simpa using congrArg head eq,by simpa using congrArg tail eq⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem pack_inj (a b c d : Bool) (s t : Signal r) :
    pack a b s=pack c d t ↔ a=c ∧ b=d ∧ s=t := by
  simp only [pack,prefix_inj]

private theorem prefix_add (a b : Bool) (s t : Signal r) :
    prependBit a s ∆ prependBit b t=prependBit (a ^^ b) (s ∆ t) := by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · cases a <;> cases b <;> simp [prependBit,Finset.mem_symmDiff,Finset.mem_map,Fin.succ_ne_zero]
  · cases a <;> cases b <;> simp [prependBit,Finset.mem_symmDiff]

theorem pack_add (a b c d : Bool) (s t : Signal r) :
    pack a b s ∆ pack c d t=pack (a ^^ c) (b ^^ d) (s ∆ t) := by
  simp only [pack,prefix_add]

def extendBits (s : Signal r) : Signal (r+2) := pack false false s

@[simp] theorem extend_zero : extendBits (∅ : Signal r)=∅ := by simp [extendBits,pack,prependBit]

theorem extend_add (u v : Signal r) : extendBits (u ∆ v)=extendBits u ∆ extendBits v :=
  (pack_add false false false false u v).symm

def stamp (k : Choice) (s : Signal r) : Signal (r+2) :=
  pack (k==.left) (k==.right) s

theorem matched (a b : Choice) (u v t : Signal r) :
    stamp a u ∆ (stamp b ∅ ∆ extendBits v)=extendBits t ↔ a=b ∧ u ∆ v=t := by
  cases a <;> cases b <;> simp [stamp,extendBits,pack_add,pack_inj]

def headCell (c : Cell r) : Cell (r+2) := ⟨stamp .left c.left,stamp .right c.right⟩
def repeatCell (r : ℕ) : Cell (r+2) := headCell ⟨∅,∅⟩

@[simp] theorem head_read (c : Cell r) (a : Choice) : (headCell c).read a=stamp a (c.read a) := by
  cases a with
  | off=>exact extend_zero.symm
  | left=>rfl
  | right=>rfl

@[simp] theorem repeat_read (a : Choice) : (repeatCell r).read a=stamp a ∅ := by
  cases a with
  | off=>exact extend_zero.symm
  | left=>rfl
  | right=>rfl

def width (r : ℕ) : ℕ→ℕ
  | 0=>r
  | n+1=>width r n+2

theorem width_eq (r n : ℕ) : width r n=r+2*n := by
  induction n with
  | zero=>simp [width]
  | succ n ih=>rw [width,ih]; omega

def encode : (n : ℕ)→Signal r→Signal (width r n)
  | 0,s=>s
  | n+1,s=>extendBits (encode n s)

@[simp] theorem encode_zero (n : ℕ) : encode n (∅ : Signal r)=∅ := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [encode,ih]

theorem encode_add (n : ℕ) (u v : Signal r) : encode n (u ∆ v)=encode n u ∆ encode n v := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [encode,ih,extend_add]

def board : (cs : List (Cell r))→List (Cell (width r cs.length))
  | []=>[]
  | c::cs=> headCell (Tile.liftCell (encode cs.length) c) :: repeatCell _ ::
    (board cs).map (Tile.liftCell extendBits)

def double : List Choice→List Choice
  | []=>[]
  | a::as=>a::a::double as

@[simp] theorem count (cs : List (Cell r)) : (board cs).length=2*cs.length := by
  induction cs with | nil=>rfl | cons c cs ih=>simp [board,ih]; omega

private theorem lift_read (f : Signal r→Signal d) (zero : f ∅=∅) (c : Cell r) (a : Choice) :
    (Tile.liftCell f c).read a=f (c.read a) := by
  cases a with | off=>exact zero.symm | left=>rfl | right=>rfl

/-- Each original physical witness has exactly one accepting extension on the
specified target. The equality describes every individual returned choice. -/
theorem faithful (cs : List (Cell r)) (ks : List Choice) (t : Signal r) :
    reading (board cs) ks=some (encode cs.length t) ↔ ∃as,double as=ks ∧ reading cs as=some t := by
  induction cs generalizing ks t with
  | nil=>
    cases ks with
    | nil=>
      constructor
      · intro h; exact ⟨[],rfl,h⟩
      · rintro ⟨as,h,ok⟩; cases as <;> simp_all [board,double,reading,encode]
    | cons k ks=>
      constructor
      · simp [board,reading]
      · rintro ⟨as,h,ok⟩; cases as <;> simp_all [double,reading]
  | cons c cs ih=>
    constructor
    · intro hit
      cases ks with
      | nil=>simp [board,reading] at hit
      | cons a ks=>
        cases ks with
        | nil=>simp [board,reading] at hit
        | cons b ks=>
          simp only [board,reading,Independent.map_reading _ extend_zero extend_add,
            Option.map_map] at hit
          obtain ⟨u,prior,eq⟩:=Option.map_eq_some_iff.mp hit
          have pair:= (matched a b (encode cs.length (c.read a)) u (encode cs.length t)).mp
            (by simpa only [Function.comp_apply,head_read,repeat_read,lift_read _ (encode_zero _) c a] using eq)
          obtain ⟨rfl,combined⟩:=pair
          have e : u=encode cs.length (c.read a ∆ t) := by rw [encode_add,←combined]; simp
          obtain ⟨w,hw,ok⟩:=(ih ks (c.read a ∆ t)).mp (e ▸ prior)
          exact ⟨a::w,by simp [double,hw],by simp [reading,ok]⟩
    · rintro ⟨as,rfl,hit⟩
      cases as with
      | nil=>simp [reading] at hit
      | cons a as=>
        obtain ⟨v,prior,rfl⟩:=Option.map_eq_some_iff.mp hit
        have lifted:=(ih (double as) v).mpr ⟨as,rfl,prior⟩
        simp only [board,double,reading,Independent.map_reading _ extend_zero extend_add,lifted,
          Option.map_some,head_read,repeat_read,lift_read _ (encode_zero _) c a]
        apply congrArg some
        exact (matched a a _ _ _).mpr ⟨rfl,(encode_add ..).symm⟩

theorem target_iff (cs : List (Cell r)) (t : Signal r) :
    encode cs.length t∈outputs (board cs) ↔ t∈outputs cs := by
  rw [reachable,reachable]
  constructor
  · rintro ⟨ks,h⟩
    obtain ⟨as,_,ok⟩:=(faithful cs ks t).mp h
    exact ⟨as,ok⟩
  · rintro ⟨as,h⟩
    exact ⟨double as,(faithful ..).mpr ⟨as,rfl,h⟩⟩

end PhysicalPnp.ClauseSyndrome.Quotient.Tags
