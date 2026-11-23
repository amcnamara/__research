import PhysicalPnp.ParityGuardProgram

/-! High-level work to load the complete physical bit image. A support
comparison, signed coefficient operation, array access or finite-address
word operation is one unit. This is a random-access word accounting. -/

namespace PhysicalPnp.ParityGuardProgram

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)
open ClauseWalsh (Terms Term)
open ClauseWalshTemplate (records slots)
open ParityGuardFormula (directions)
open ParityGuardBinary (FullSite)
open ParityGuardBinaryFormula (radius)

private def separateMeter : Terms n→Meter (ℤ × Terms n)
  | [] => ⟨(0,[]),1⟩
  | t::ts =>
    let rest := separateMeter ts
    if t.1=∅ then ⟨(t.2,rest.value.2),rest.work+3⟩
    else ⟨(rest.value.1,t::rest.value.2),rest.work+4⟩

private theorem separate_value (ts : Terms n) : (separateMeter ts).value=separate ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => by_cases e : t.1=∅ <;> simp [separateMeter,separate,e,ih]

private theorem separate_work (ts : Terms n) : (separateMeter ts).work≤1+4*ts.length := by
  induction ts with
  | nil => simp [separateMeter]
  | cons t ts ih => by_cases e : t.1=∅ <;> simp [separateMeter,e] <;> omega

/-- Extract every coefficient once. Charge the pass that separates the
offset and the copy into the random-access key/coefficient array. -/
def prepareMeter (F : Formula n) : Meter (Cache n) :=
  let src := ClauseWalshTemplate.compileMeter F
  let p := separateMeter src.value
  let rows := p.value.2.toArray
  let c : Cache n := ⟨p.value.1,rows,by
    simp [rows,p,src,separate_value,ClauseWalshTemplate.compile_value,separate_records]⟩
  ⟨c,src.work+p.work+1+2*rows.size⟩

theorem prepare_value (F : Formula n) : (prepareMeter F).value=cache F := by
  simp [prepareMeter,cache,separate_value,ClauseWalshTemplate.compile_value]

theorem prepare_work (F : Formula n) (narrow : ∀c∈F,c.length≤3) :
    (prepareMeter F).work≤ClauseWalshTemplate.workBound n F.length+2+6*(n+1)^3 := by
  have raw := ClauseWalshTemplate.compile_work F narrow
  have small := ClauseWalshTemplate.slots_bound n
  have dirs := ParityGuardFormula.directions_bound n
  have sep := separate_work (records F)
  have num : (records F).length=(slots n).length := by
    simpa only [List.length_map] using congrArg List.length (ClauseWalshTemplate.record_supports F)
  rw [num] at sep
  simp only [prepareMeter,separate_value,ClauseWalshTemplate.compile_value,separate_records,List.size_toArray,
    List.length_map]
  omega

/-- A regular direction mount reads exactly one cached signed coefficient.
The offset bank reads the single shared offset, and the pin bank is fixed. -/
def tableReads : FullSite (Fin k) R→ℕ
  | .inl (.inl _) => 1
  | _ => 0

theorem table_reads (k R : ℕ) :
    (∑ j : Fin (count k R),tableReads ((layout k R).symm j))=k*(2*R) := by
  rw [(layout k R).symm.sum_comp tableReads]
  simp [ParityGuardBinary.FullSite,ParityGuardBinary.Site,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,tableReads,Nat.mul_two,Nat.two_mul]

/-- Twelve word-level units allow for the inverse address and output
traversals. A regular row also fetches its coefficient, selects a sign
and compares with its local address. A pin has no strength computation. -/
private def cellWork : FullSite (Fin k) R→ℕ
  | .inl (.inl _) => 5
  | .inl (.inr _) => 1
  | .inr _ => 4

private theorem cell_bound (s : FullSite (Fin k) R) : cellWork s≤5 := by
  rcases s with (p|j)|j <;> norm_num [cellWork]

def emitMeter (R : ℕ) (offset : ℤ) (rows : Array (Term n)) : Meter (Vector Bool (count rows.size R)) :=
  let order := layout rows.size R
  let jobs := Vector.ofFn (fun j=>
    let s := order.symm j
    (setting offset (fun i=>rows[i.val].2) s,cellWork s))
  ⟨jobs.map Prod.fst,(jobs.toList.map Prod.snd).sum+12*(count rows.size R)+1⟩

theorem emit_value (R : ℕ) (offset : ℤ) (rows : Array (Term n)) :
    (emitMeter R offset rows).value=emit R offset rows := by
  apply Vector.ext
  intro i hi
  simp [emitMeter,emit]

theorem emit_work (R : ℕ) (offset : ℤ) (rows : Array (Term n)) :
    (emitMeter R offset rows).work≤17*(count rows.size R)+1 := by
  have cap := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>cell_bound ((layout rows.size R).symm j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at cap
  change (∑ j,cellWork ((layout rows.size R).symm j))≤count rows.size R*5 at cap
  simp only [emitMeter,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  omega

/-- The metered implementation and unmetered image have the same bits.
Its two array passes per output belong to the emitter, after extraction. -/
def loadMeter (F : Formula n) (m : ℕ) : Meter (Image n m) :=
  let c := prepareMeter F
  let b := emitMeter (radius m) c.value.offset c.value.rows
  ⟨b.value.cast (congrArg (fun k=>count k (radius m)) c.value.count),c.work+b.work⟩

theorem load_value (F : Formula n) (m : ℕ) : (loadMeter F m).value=image F m := by
  have same (c : Cache n) :
      (emitMeter (radius m) c.offset c.rows).value.cast (congrArg (fun k=>count k (radius m)) c.count)=
        fromCache c m := by rw [emit_value]; rfl
  exact (same (prepareMeter F).value).trans (congrArg (fun c=>fromCache c m) (prepare_value F))

def loadBound (n m : ℕ) :=
  ClauseWalshTemplate.workBound n m+3+6*(n+1)^3+17*(32*m*(n+1)^3+16*m+1)

theorem load_work (F : Formula n) (m : ℕ) (narrow : ∀c∈F,c.length≤3) (fits : F.length≤m) :
    (loadMeter F m).work≤loadBound n m := by
  have prep := prepare_work F narrow
  let c := (prepareMeter F).value
  have out := emit_work (radius m) c.offset c.rows
  have bits : count c.rows.size (radius m)≤32*m*(n+1)^3+16*m+1 := by
    rw [c.count]
    simpa only [Vector.size_toArray] using image_bound F m
  have grow : ClauseWalshTemplate.workBound n F.length≤ClauseWalshTemplate.workBound n m := by
    let c := (n+1)^3
    have step : 16*F.length+2≤16*m+2 := by omega
    have scaled := Nat.mul_le_mul_left c step
    change 7*c+(c+1)^2+(1+84*F.length)+(1+c*(16*F.length+2))≤
      7*c+(c+1)^2+(1+84*m)+(1+c*(16*m+2))
    omega
  change (prepareMeter F).work+(emitMeter (radius m) c.offset c.rows).work≤_
  unfold loadBound
  omega

end PhysicalPnp.ParityGuardProgram
