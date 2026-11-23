import PhysicalPnp.ParityGuardBinaryFormula
import PhysicalPnp.ClauseWalshTemplateCost

/-! Load a two-strength physical board from the explicit clauses. Extract
the fixed Walsh table once, separate the offset and materialize the other
records in an array. A second pass emits one bit per physical mount. -/

namespace PhysicalPnp.ParityGuardProgram

open LocalReferenceSpin (Formula)
open ClauseWalsh (Term Terms)
open ClauseWalshTemplate (slots records coefficient)
open ParityGuardFormula (Index directions key coefficients)
open ParityGuardBinary (FullSite pinCount raise)
open ParityGuardBinaryFormula (Board radius)

def separate : Terms n→ℤ × Terms n
  | [] => (0,[])
  | t::ts =>
    let p := separate ts
    if t.1=∅ then (t.2,p.2) else (p.1,t::p.2)

private theorem separate_map (ss : List (Finset (Fin n))) (c : Finset (Fin n)→ℤ) :
    separate (ss.map (fun s=>(s,c s)))=
      (if ∅∈ss then c ∅ else 0,(ss.filter (fun s=>s != ∅)).map (fun s=>(s,c s))) := by
  induction ss with
  | nil => simp [separate]
  | cons s ss ih =>
    by_cases empty : s=∅
    · subst s; simp [separate,ih]
    · simp [separate,ih,empty,Ne.symm empty]

theorem separate_records (F : Formula n) :
    separate (records F)=(coefficient F ∅,(directions n).map (fun s=>(s,coefficient F s))) := by
  simpa [directions] using separate_map (slots n) (coefficient F)

structure Cache (n : ℕ) where
  offset : ℤ
  rows : Array (Term n)
  count : rows.size=(directions n).length

def cache (F : Formula n) : Cache n :=
  let pair := separate (records F)
  ⟨pair.1,pair.2.toArray,by simp [pair,separate_records]⟩

def Cache.row (c : Cache n) (i : Index n) : Term n :=
  c.rows[i.val]'(by rw [c.count]; exact i.isLt)

theorem cache_offset (F : Formula n) : (cache F).offset=coefficient F ∅ := by
  simp [cache,separate_records]

theorem cache_row (F : Formula n) (i : Index n) : (cache F).row i=(key n i,coefficients F i) := by
  simp [Cache.row,cache,separate_records,key,coefficients]

/-- First come the two banks of R comparators for each nonconstant key,
then the guard pins, then the offset bank. -/
def count (k R : ℕ) := k*(2*R)+(2*R*k+1)+2*R

def layout (k R : ℕ) : FullSite (Fin k) R ≃ Fin (count k R) :=
  let sides := (finTwoEquiv.symm.prodCongr (Equiv.refl (Fin R))).trans finProdFinEquiv
  let keys := ((Equiv.refl (Fin k)).prodCongr sides).trans finProdFinEquiv
  let pins : Fin (pinCount (Fin k) R) ≃ Fin (2*R*k+1) := finCongr (by simp [pinCount])
  let main := (keys.sumCongr pins).trans finSumFinEquiv
  (main.sumCongr (Equiv.refl (Fin (2*R)))).trans finSumFinEquiv

abbrev length (n m : ℕ) := count (directions n).length (radius m)
abbrev Image (n m : ℕ) := Vector Bool (length n m)

def address (n m : ℕ) : Board n m ≃ Fin (length n m) := layout _ _

def setting (offset : ℤ) (w : Fin k→ℤ) : FullSite (Fin k) R→Bool
  | .inl (.inl (i,b,j)) => decide (j.val<raise (w i) b)
  | .inl (.inr _) => false
  | .inr j => decide (j.val<((R:ℤ)-offset).toNat)

theorem setting_eq (offset : ℤ) (w : Fin k→ℤ) (s : FullSite (Fin k) R) :
    setting offset w s=decide (ParityGuardBinary.fullStrength offset w s=2) := by
  rcases s with (⟨i,b,j⟩|j)|j
  · by_cases h : j.val<raise (w i) b <;>
      simp [setting,ParityGuardBinary.fullStrength,ParityGuardBinary.strength,ParityGuardBinary.level,h]
  · rfl
  · by_cases h : j.val<((R:ℤ)-offset).toNat <;>
      simp [setting,ParityGuardBinary.fullStrength,ParityGuardBinary.level,h]

/-- The width comes from the already allocated array. The emitter sees
coefficients, keys and the offset, and has no access to the formula. -/
def emit (R : ℕ) (offset : ℤ) (rows : Array (Term n)) : Vector Bool (count rows.size R) :=
  let order := layout rows.size R
  Vector.ofFn (fun j=>setting offset (fun i=>rows[i.val].2) (order.symm j))

def fromCache (c : Cache n) (m : ℕ) : Image n m :=
  (emit (radius m) c.offset c.rows).cast (congrArg (fun k=>count k (radius m)) c.count)

def image (F : Formula n) (m : ℕ) : Image n m := fromCache (cache F) m

def read (bits : Image n m) (s : Board n m) : Bool := bits[(address n m s).val]

private theorem emit_at (rows : Array (Term n)) (offset : ℤ) (h : rows.size=k) (R : ℕ) (s : FullSite (Fin k) R) :
    ((emit R offset rows).cast (congrArg (fun d=>count d R) h))[(layout k R s).val]=
      setting offset (fun i : Fin k=>(rows[i.val]'(by rw [h]; exact i.isLt)).2) s := by
  subst k
  simp [emit,Vector.cast]

theorem read_image (F : Formula n) (m : ℕ) (s : Board n m) :
    read (image F m) s=ParityGuardBinaryFormula.program F m s := by
  calc read (image F m) s=setting (cache F).offset (fun i=>((cache F).row i).2) s :=
         emit_at (cache F).rows (cache F).offset (cache F).count (radius m) s
       _ = _ := by
         simp only [cache_row,cache_offset,setting_eq]
         rfl

theorem energy (F : Formula n) (m : ℕ) (v : Fin (n+1)→Bool) :
    ParityGuardBinaryFormula.run n m (read (image F m)) v=ParityGuardBinaryFormula.energy F m v := by
  rw [show read (image F m)=ParityGuardBinaryFormula.program F m from funext (read_image F m)]
  exact ParityGuardBinaryFormula.run_program F m v

theorem threshold_iff (F : Formula n) (m : ℕ) (narrow : ∀c∈F,c.length≤3) (fits : F.length≤m)
    (v : Fin (n+1)→Bool) :
    ParityGuardBinaryFormula.run n m (read (image F m)) v=ParityGuardBinaryFormula.threshold n m ↔
      v 0=true ∧ F.eval (Fin.tail v)=true := by
  rw [energy]
  exact ParityGuardBinaryFormula.at_threshold_iff F narrow fits v

theorem image_size (F : Formula n) (m : ℕ) : (image F m).toArray.size=
    4*(8*m)*(directions n).length+1+2*(8*m) := by
  rw [Vector.size_toArray]
  unfold length count radius
  ring

theorem image_bound (F : Formula n) (m : ℕ) : (image F m).toArray.size≤32*m*(n+1)^3+16*m+1 := by
  rw [image_size,←ParityGuardBinaryFormula.site_count]
  exact ParityGuardBinaryFormula.budget n m

end PhysicalPnp.ParityGuardProgram
