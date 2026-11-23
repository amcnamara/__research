import PhysicalPnp.BackgroundObserver

/-! Sequential self-framing packets on a single unbounded binary background. -/

namespace PhysicalPnp.BackgroundAdvice

open ConeLoader

def base (a : ℕ → Word) : ℕ → ℕ
  | 0 => 0
  | n+1 => base a n + (a n).length + 2

theorem base_strict (a : ℕ → Word) : StrictMono (base a) :=
  strictMono_nat_of_lt_succ (fun n => by simp [base]; omega)

private theorem base_at_least (a : ℕ → Word) (n : ℕ) : n ≤ base a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [base]; omega

/-- The serializer itself is executable given a family of words. Every packet has
two endmarkers, so no more than k prior packets need inspection at token offset k. -/
private def seekSlot (a : ℕ → Word) : ℕ → ℕ → ℕ → Tag
  | 0,j,k => finiteWord (a j) k
  | r+1,j,k => if k < (a j).length+2 then finiteWord (a j) k
    else seekSlot a r (j+1) (k-((a j).length+2))

def slots (a : ℕ → Word) (k : ℕ) : Tag := seekSlot a k 0 k

private theorem seekSlot_correct (a : ℕ → Word) (n i : ℕ) (hi : i ≤ (a n).length+1)
    (r j : ℕ) (before : j ≤ n) (enough : n ≤ j+r) :
    seekSlot a r j (base a n+i-base a j) = finiteWord (a n) i := by
  induction r generalizing j with
  | zero =>
    obtain rfl : j=n := by omega
    simp [seekSlot]
  | succ r ih =>
    by_cases eq : j=n
    · subst j; simp [seekSlot,show i < (a n).length+2 by omega]
    · have next : j+1 ≤ n := by omega
      have order := (base_strict a).monotone next
      have width : base a (j+1)=base a j+(a j).length+2 := rfl
      have far : ¬base a n+i-base a j < (a j).length+2 := by omega
      rw [seekSlot,if_neg far]
      rw [show base a n+i-base a j-((a j).length+2) = base a n+i-base a (j+1) by omega]
      exact ih (j+1) next (by omega)

theorem in_slot (a : ℕ → Word) (n i : ℕ) (hi : i ≤ (a n).length+1) :
    slots a (base a n+i) = finiteWord (a n) i := by
  have bound := base_at_least a n
  simpa [slots,base] using seekSlot_correct a n i hi (base a n+i) 0 (by omega) (by omega)

def freeMove (i : ℕ) (_ : Tag) : Direction → ℕ
  | .stay => i
  | .left => i-1
  | .right => i+1

def freeRun (P : Program Q W) (a : Medium) (c : Frame Q W) : ℕ → Frame Q W
  | 0 => c
  | t+1 => P.stepWith freeMove a (freeRun P a c t)

theorem free_add (P : Program Q W) (a : Medium) (c : Frame Q W) (s t : ℕ) :
    freeRun P a c (s+t) = freeRun P a (freeRun P a c s) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (P.stepWith freeMove a) ih

private def flag : Tag → Bool
  | .bit _ => false
  | _ => true

private def data : Tag → Bool
  | .bit b => b
  | .start => false
  | .stop => true

private def decode (f b : Bool) : Tag := if f then (if b then .stop else .start) else .bit b

private theorem decode_parts (z : Tag) : decode (flag z) (data z) = z := by cases z <;> rfl

/-- Each token occupies two consecutive, ordinary binary cells. -/
def bits (a : Medium) (k : ℕ) := if k%2=0 then flag (a (k/2)) else data (a (k/2))

private theorem first_bit (a : Medium) (i : ℕ) : fixed (bits a) (2*i+1) = .bit (flag (a i)) := by
  simp [fixed,bits]

private theorem second_bit (a : Medium) (i : ℕ) : fixed (bits a) (2*i+2) = .bit (data (a i)) := by
  change Tag.bit (bits a (2*i+1)) = _
  simp [bits, Nat.add_div]

inductive BinaryState (Q : Type) where
  | boot | main (q : Q) | second (q : Q) (flag : Bool) | back (left : Bool) (next : Q ⊕ Bool)
  deriving Fintype

private def wrapped : Q ⊕ Bool → BinaryState Q ⊕ Bool := Sum.map BinaryState.main id

private def bitValue : Tag → Bool
  | .bit b => b
  | _ => false

/-- A rightward virtual move ends on the following flag. A leftward move walks
three cells from the data bit to the preceding flag. -/
def binary (P : Program Q W) : Program (BinaryState Q) W where
  start := .boot
  load := P.load
  code
    | .boot => .advice (fun _ => (.right,.inl (.main P.start)))
    | .main q => match P.code q with
      | .work f => .work (fun home w => let z := f home w; ⟨z.move,wrapped z.next,z.write⟩)
      | .advice _ => .advice (fun b => (.right,.inl (.second q (bitValue b))))
    | .second q f => .advice (fun b => match P.code q with
      | .work _ => (.stay,.inr false)
      | .advice g =>
        let z := g (decode f (bitValue b))
        match z.1 with
        | .right => (.right,wrapped z.2)
        | .stay => (.left,wrapped z.2)
        | .left => (.left,.inl (.back true z.2)))
    | .back true k => .advice (fun _ => (.left,.inl (.back false k)))
    | .back false k => .advice (fun _ => (.left,wrapped k))

def coded (c : Frame Q W) : Frame (BinaryState Q) W :=
  ⟨c.pos,2*c.cursor+1,wrapped c.ctrl,c.tape⟩

/-- All token cursors move left only at positive positions. -/
def LeftSafe (P : Program Q W) (a : Medium) (c : Frame Q W) : Prop :=
  ∀ q g, c.ctrl=.inl q → P.code q=.advice g → (g (a c.cursor)).1=.left → 0<c.cursor

theorem binary_step (P : Program Q W) (a : Medium) (c : Frame Q W) (safe : LeftSafe P a c) :
    ∃ t ≤ 4, (binary P).run (fixed (bits a)) (coded c) t = coded (P.stepWith freeMove a c) := by
  rcases c with ⟨p,i,k,tape⟩
  cases k with
  | inr b => exact ⟨0,by decide,rfl⟩
  | inl q =>
    cases g : P.code q with
    | work f =>
      exact ⟨1,by decide,by simp [Program.run,Program.step,Program.stepWith,coded,binary,g,wrapped]⟩
    | advice f =>
      generalize z : f (a i) = out at *
      obtain ⟨dir,next⟩ := out
      cases dir with
      | right | stay =>
        exact ⟨2,by decide,by simp [Program.run,Program.step,Program.stepWith,coded,binary,g,wrapped,
          first_bit,second_bit,bitValue,advance,decode_parts,z,freeMove] <;> omega⟩
      | left =>
        have pos : 0 < i := safe _ _ rfl g (by simp [z])
        have two : (binary P).run (fixed (bits a)) (coded ⟨p,i,.inl q,tape⟩) 2 =
            ⟨p,2*i+1,.inl (.back true next),tape⟩ := by
          simp [Program.run,Program.step,Program.stepWith,coded,binary,g,wrapped,
            first_bit,second_bit,bitValue,advance,decode_parts,z]
        have notStart : fixed (bits a) (2*i) ≠ .start := by
          cases eq : 2*i with
          | zero => omega
          | succ k => simp [fixed]
        refine ⟨4,by decide,?_⟩
        rw [show 4=2+2 by rfl,Program.run_add,two]
        simp [Program.run,Program.step,Program.stepWith,coded,binary,g,wrapped,first_bit,
          advance,freeMove,z,notStart]
        omega

end PhysicalPnp.BackgroundAdvice
