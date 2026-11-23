import PhysicalPnp.SpectralRawFormula
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! A metered copy of the existing framed SAT reader, including malformed
strings, fuel computation on suffixes and conversion of little-endian
digit words to natural-number identifiers. -/
namespace PhysicalPnp.ClauseLocalBlocks

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open private unframeFuel unframe readBit readLiteral from PhysicalPnp.HistoryCNF

private abbrev Read (α : Type) := Word→Meter (Option (α×Word))
private def Short (r : Read α) := ∀bs a tail,(r bs).value=some (a,tail) → tail.length≤bs.length

private def framedFuel (r : Read α) : ℕ→Read (List α)
  | 0, _ | _+1, [] => ⟨none,1⟩
  | _+1,false::tail => ⟨some ([],tail),1⟩
  | fuel+1,true::tail =>
    let p := r tail
    match p.value with
    | none => ⟨none,p.work+2⟩
    | some (x,next) =>
      let rest := framedFuel r fuel next
      ⟨rest.value.map (fun t=>(x::t.1,t.2)),p.work+rest.work+3⟩

private theorem fuel_value (r : Read α) (ref : Word→Option (α×Word)) (correct : ∀b,(r b).value=ref b)
    (fuel : ℕ) (bs : Word) : (framedFuel r fuel bs).value=unframeFuel ref fuel bs := by
  induction fuel generalizing bs with
  | zero => cases bs <;> rfl
  | succ fuel ih =>
    rcases bs with _|⟨bit,bs⟩
    · rfl
    cases bit
    · rfl
    · simp only [framedFuel,unframeFuel,correct]
      cases h : ref bs with
      | none => rfl
      | some p =>
        rcases p with ⟨x,tail⟩
        simp only [ih]
        change Option.map (fun t=>(x::t.1,t.2)) (unframeFuel ref fuel tail)=
          (unframeFuel ref fuel tail).bind (fun t=>some (x::t.1,t.2))
        cases unframeFuel ref fuel tail <;> rfl

private theorem fuel_shape (r : Read α) (short : Short r) (fuel : ℕ) (bs : Word) (xs : List α) (tail : Word)
    (hit : (framedFuel r fuel bs).value=some (xs,tail)) : tail.length≤bs.length ∧ xs.length≤fuel := by
  induction fuel generalizing bs xs tail with
  | zero => simp [framedFuel] at hit
  | succ fuel ih =>
    rcases bs with _|⟨b,bs⟩
    · simp [framedFuel] at hit
    cases b
    · simp only [framedFuel,Option.some.injEq,Prod.mk.injEq] at hit
      rcases hit with ⟨rfl,rfl⟩; simp
    · cases h : (r bs).value with
      | none => simp [framedFuel,h] at hit
      | some p =>
        rcases p with ⟨x,next⟩
        cases h' : (framedFuel r fuel next).value with
        | none => simp [framedFuel,h,h'] at hit
        | some q =>
          rcases q with ⟨ys,t⟩
          obtain ⟨rfl,rfl⟩ : x::ys=xs ∧ t=tail := by simpa [framedFuel,h,h'] using hit
          have a := short bs x next h
          have c := ih next ys t h'
          simp only [List.length_cons]
          omega

private theorem fuel_work (r : Read α) (short : Short r) (L H : ℕ)
    (budget : ∀w:Word,w.length≤L → (r w).work≤H) (fuel : ℕ) (bs : Word) (size : bs.length≤L) :
    (framedFuel r fuel bs).work≤(fuel+1)*(H+3) := by
  induction fuel generalizing bs with
  | zero => simp [framedFuel]
  | succ fuel ih =>
    rcases bs with _|⟨b,bs⟩
    · simp [framedFuel,Nat.succ_mul]; omega
    have tailSize : bs.length≤L := by simpa using (Nat.le_succ _).trans size
    have part := budget bs tailSize
    cases b
    · simp [framedFuel,Nat.succ_mul]; omega
    · cases h : (r bs).value with
      | none => simp only [framedFuel,h,Nat.succ_mul]; omega
      | some p =>
        rcases p with ⟨x,next⟩
        have rec := ih next ((short bs x next h).trans tailSize)
        simp only [framedFuel,h]
        calc _ ≤ H+(fuel+1)*(H+3)+3 := by omega
             _ = _ := by ring

private def frameRead (r : Read α) (bs : Word) : Meter (Option (List α×Word)) :=
  let p := framedFuel r bs.length bs
  ⟨p.value,p.work+bs.length+1⟩

private theorem frame_short (r : Read α) (short : Short r) : Short (frameRead r) :=
  fun bs xs t h=>(fuel_shape r short bs.length bs xs t h).1

private theorem frame_work (r : Read α) (short : Short r) (L H : ℕ)
    (budget : ∀w:Word,w.length≤L → (r w).work≤H) (bs : Word) (size : bs.length≤L) :
    (frameRead r bs).work≤(L+1)*(H+4) := by
  have a := (fuel_work r short L H budget bs.length bs size).trans
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ size))
  change (framedFuel r bs.length bs).work≤(L+1)*(H+3) at a
  change (framedFuel r bs.length bs).work+bs.length+1≤_
  rw [show H+4=(H+3)+1 by omega,Nat.mul_add,Nat.mul_one]
  omega

private def readOne (bs : Word) : Meter (Option (Bool×Word)) := ⟨readBit bs,1⟩

private theorem one_short : Short readOne := by
  intro bs b t h
  cases bs with
  | nil => simp [readOne,readBit] at h
  | cons v bs =>
    obtain ⟨rfl,rfl⟩ : v=b ∧ bs=t := by simpa [readOne,readBit] using h
    simp

private def literalRead : Read (ℕ×Bool)
  | [] => ⟨none,1⟩
  | b::rest =>
    let d := frameRead readOne rest
    match d.value with
    | none => ⟨none,d.work+1⟩
    | some (ds,t) => ⟨some ((ds.foldr Nat.bit 0,b),t),d.work+2*ds.length+3⟩

private theorem literal_value (bs : Word) : (literalRead bs).value=readLiteral bs := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have eq : (frameRead readOne bs).value=unframe readBit bs := fuel_value _ _ (fun _=>rfl) ..
    simp only [literalRead,readLiteral,eq]
    cases unframe readBit bs <;> rfl

private theorem literal_short : Short literalRead := by
  intro bs a t hit
  rcases bs with _|⟨b,bs⟩
  · simp [literalRead] at hit
  cases h : (frameRead readOne bs).value with
  | none => simp [literalRead,h] at hit
  | some p =>
    rcases p with ⟨ds,tail⟩
    have pair : (ds.foldr Nat.bit 0,b)=a ∧ tail=t := by simpa [literalRead,h] using hit
    obtain e := pair.2
    exact e ▸ (frame_short _ one_short bs ds tail h).trans (Nat.le_succ _)

private theorem literal_work (L : ℕ) (bs : Word) (size : bs.length≤L) : (literalRead bs).work≤8*(L+1) := by
  rcases bs with _|⟨b,bs⟩
  · simp [literalRead]; omega
  have sz : bs.length≤L := (Nat.le_succ _).trans size
  have frame := frame_work _ one_short L 1 (fun _ _=>le_refl _) bs sz
  cases h : (frameRead readOne bs).value with
  | none => simp only [literalRead,h]; omega
  | some p =>
    rcases p with ⟨ds,t⟩
    have num := (fuel_shape readOne one_short bs.length bs ds t h).2
    simp only [literalRead,h]
    omega

def parseNames (bs : Word) : Meter (Option (CNF ℕ)) :=
  let p := frameRead (frameRead literalRead) bs
  ⟨p.value.bind (fun (F,t)=>if t.isEmpty then some F else none),p.work+2⟩

theorem parseNames_value (bs : Word) : (parseNames bs).value=HistoryCNF.parse bs := by
  have inner (w : Word) : (frameRead literalRead w).value=unframe readLiteral w :=
    fuel_value _ _ literal_value ..
  have outer : (frameRead (frameRead literalRead) bs).value=unframe (unframe readLiteral) bs :=
    fuel_value _ _ inner ..
  simp only [parseNames,outer,HistoryCNF.parse]
  cases unframe (unframe readLiteral) bs with
  | none => rfl
  | some p => rcases p with ⟨F,t⟩; cases t <;> rfl

theorem parseNames_work (bs : Word) : (parseNames bs).work≤18*(bs.length+1)^3 := by
  let L := bs.length
  have inner (w : Word) (size : w.length≤L) : (frameRead literalRead w).work≤(L+1)*(8*(L+1)+4) :=
    frame_work _ literal_short L _ (literal_work L) w size
  have outer := frame_work _ (frame_short _ literal_short) L _ inner bs (le_refl _)
  change (frameRead (frameRead literalRead) bs).work+2≤18*(L+1)^3
  nlinarith [Nat.zero_le L,Nat.zero_le (L*L),Nat.zero_le (L*L*L)]

end PhysicalPnp.ClauseLocalBlocks
