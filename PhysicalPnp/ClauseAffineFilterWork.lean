import PhysicalPnp.ClauseAffineFilterProbe

/-! Materialize the filtered rows and count the work, including each
feasibility probe, the pin-list append, and table construction. -/

namespace PhysicalPnp.ClauseAffineFilter

open ClauseLocalAffine (Bits Block Equation)
open ClauseEnergyPolynomial (Meter)
open GroundReadoutTernary (Table)

def buildTable : (r : ℕ)→(Bits r→Meter Bool)→Meter (Table r)
  | 0,f =>
    let hit := f Fin.elim0
    ⟨.leaf hit.value,hit.work+1⟩
  | r+1,f =>
    let lo := buildTable r (fun x=>f (Fin.cons false x))
    let hi := buildTable r (fun x=>f (Fin.cons true x))
    ⟨.split lo.value hi.value,lo.work+hi.work+1⟩

theorem table_value (r : ℕ) (f : Bits r→Meter Bool) :
    (buildTable r f).value=Table.make r (fun x=>(f x).value) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [buildTable,Table.make,ih]

theorem table_work (r bound : ℕ) (f : Bits r→Meter Bool) (cost : ∀x,(f x).work≤bound) :
    (buildTable r f).work+1≤2^r*(bound+2) := by
  induction r with
  | zero => simpa [buildTable] using Nat.add_le_add_right (cost Fin.elim0) 2
  | succ r ih =>
    have lo := ih (fun x=>f (Fin.cons false x)) (fun x=>cost (Fin.cons false x))
    have hi := ih (fun x=>f (Fin.cons true x)) (fun x=>cost (Fin.cons true x))
    simp only [buildTable,pow_succ]
    nlinarith only [lo,hi]

def rowJob (es : List (Equation n)) (B : Block n) (y : Bits B.address.length) : Meter Bool :=
  if B.table.get y then
    let result := probe (es++pins B y)
    ⟨result.value,result.work+es.length+3*B.address.length+2⟩
  else ⟨false,B.address.length+1⟩

def blockJob (es : List (Equation n)) (B : Block n) : Meter (Block n) :=
  let run := buildTable B.address.length (rowJob es B)
  ⟨{B with table := run.value},run.work+1⟩

def perBlock (n t : ℕ) := 8*(probeBudget n (t+3)+t+13)

theorem block_value (es : List (Equation n)) (B : Block n) : (blockJob es B).value=keep B (extendible es B) := by
  have same : (fun x=>(rowJob es B x).value)=(fun x=>B.table.get x && extendible es B x) := by
    funext x
    cases h : B.table.get x <;> simp [rowJob,h,extendible]
  simp only [blockJob,keep,table_value,same]

theorem block_work (es : List (Equation n)) (B : Block n) :
    (blockJob es B).work≤perBlock n es.length := by
  have arity := B.small
  have power : 2^B.address.length≤8 := Nat.pow_le_pow_right (by decide) arity
  have each (y : Bits B.address.length) :
      (rowJob es B y).work≤probeBudget n (es.length+3)+es.length+11 := by
    unfold rowJob
    split
    · have h := probe_work (es++pins B y)
      rw [List.length_append,pins_size] at h
      have le : probeBudget n (es.length+B.address.length)≤probeBudget n (es.length+3) := by
        unfold probeBudget
        gcongr
      change (probe (es++pins B y)).work+es.length+3*B.address.length+2≤_
      omega
    · change B.address.length+1≤_
      omega
  exact (table_work B.address.length _ (rowJob es B) each).trans (by
    unfold perBlock
    gcongr)

def run (es : List (Equation n)) : List (Block n)→Meter (List (Block n))
  | [] => ⟨[],1⟩
  | B::bs =>
    let row := blockJob es B
    let rest := run es bs
    ⟨row.value::rest.value,row.work+rest.work+1⟩

theorem run_value (es : List (Equation n)) (bs : List (Block n)) : (run es bs).value=screen bs es := by
  induction bs with
  | nil => rfl
  | cons B bs ih => simp [run,screen,mask,block_value] at ih ⊢; exact ih

theorem run_work (es : List (Equation n)) (bs : List (Block n)) :
    (run es bs).work≤1+bs.length*(perBlock n es.length+1) := by
  induction bs with
  | nil => simp [run]
  | cons B bs ih =>
    simp only [run,List.length_cons,Nat.succ_mul]
    have bound := block_work es B
    omega

end PhysicalPnp.ClauseAffineFilter
