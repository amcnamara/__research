import PhysicalPnp.WiringCurveDiscovery

/-! Indexed work for public wiring discovery. Array access, finite-port
arithmetic, and a bounded-list constructor are unit operations. The
parser charges each raw digit. Template regeneration charges every
numeric digit, emitted bit, list copy, and each twelve-row source cell.
The equality test and final scan charge input bits. -/
namespace PhysicalPnp.WiringCurve.Discovery.Work

open Std.Sat SharingCircle
open ClauseEnergyPolynomial (Meter)
open private frame emitLiteral emitFormula framed_bits_length from PhysicalPnp.HistoryCNF
open private namedBlock named from PhysicalPnp.WiringCurveDiscovery

private def ports (rows : Array (CNF.Clause ℕ)) (j : Fin (r+1)) (p : Order 3) : List (Fin 3)→Meter Bool
  | []=>⟨true,1⟩
  | l::ls=>if readPort rows j l == some (address j (p l)) then
      let rest:=ports rows j p ls;⟨rest.value,rest.work+40⟩ else ⟨false,40⟩

private theorem ports_value (rows : Array (CNF.Clause ℕ)) (j : Fin (r+1)) (p : Order 3) (ls : List (Fin 3)) :
    (ports rows j p ls).value=ls.all (fun l=>readPort rows j l == some (address j (p l))) := by
  induction ls with
  | nil=>rfl
  | cons l ls ih=>by_cases h:readPort rows j l=some (address j (p l)) <;> simp [ports,h,ih]

private theorem ports_work (rows : Array (CNF.Clause ℕ)) (j : Fin (r+1)) (p : Order 3) (ls : List (Fin 3)) :
    (ports rows j p ls).work≤40*ls.length+1 := by
  induction ls with
  | nil=>rfl
  | cons l ls ih=>by_cases h:readPort rows j l=some (address j (p l)) <;> simp [ports,h] <;> omega

private def seek (rows : Array (CNF.Clause ℕ)) (j : Fin (r+1)) : List (Order 3)→Meter (Option (Order 3))
  | []=>⟨none,1⟩
  | p::ps=>let tried:=ports rows j p (List.finRange 3)
           if tried.value then ⟨some p,tried.work+2⟩ else
             let rest:=seek rows j ps;⟨rest.value,tried.work+rest.work+2⟩

private theorem seek_value (rows : Array (CNF.Clause ℕ)) (j : Fin (r+1)) (ps : List (Order 3)) :
    (seek rows j ps).value=ps.find? (fits rows j) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    have test:(ports rows j p (List.finRange 3)).value=fits rows j p:=ports_value ..
    cases h:fits rows j p <;> simp [seek,test,h,ih,List.find?]

private theorem seek_work (rows : Array (CNF.Clause ℕ)) (j : Fin (r+1)) (ps : List (Order 3)) :
    (seek rows j ps).work≤123*ps.length+1 := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    have cost:=ports_work rows j p (List.finRange 3);simp only [List.length_finRange] at cost
    simp only [seek,List.length_cons];split <;> dsimp only <;> omega

private theorem total_bound (xs : List α) (f : α→ℕ) (h : ∀x∈xs,f x≤b) : (xs.map f).sum≤xs.length*b := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>have a:=h x (by simp);have tail:=ih (fun z hz=>h z (by simp [hz]));simp [Nat.succ_mul];omega

def propose (F : Rows) : Meter (Option Candidate) :=
  let rows:=F.toArray
  match rows.size/36 with
  | 0=>⟨none,2*rows.size+3⟩
  | r+1=>
    let all:=Vector.ofFn (fun j : Fin (r+1)=>seek rows j permutations)
    let table:=all.map (fun m=>m.value.getD 1)
    ⟨some ⟨r,table⟩,2*rows.size+4*(r+1)+(all.toList.map Meter.work).sum+4⟩

private theorem propose_value (F : Rows) : (propose F).value=proposal F := by
  simp only [propose,proposal,List.size_toArray];cases eq:F.length/36 with
  | zero=>rfl
  | succ r=>
    apply congrArg some;apply congrArg (Candidate.mk r);ext i hi;simp [seek_value,pick]

private theorem propose_work (F : Rows) : (propose F).work≤746*(F.length+1) := by
  simp only [propose,List.size_toArray];cases eq:F.length/36 with
  | zero=>dsimp only;omega
  | succ r=>
    have total:=total_bound (Vector.ofFn (fun j : Fin (r+1)=>seek F.toArray j permutations)).toList Meter.work
      (b:=739) (by
        intro q h;simp only [Vector.toList_ofFn,List.mem_ofFn] at h;obtain ⟨j,rfl⟩:=h
        exact seek_work F.toArray j permutations)
    simp only [Vector.length_toList] at total
    dsimp only;omega

private def framed (emit : α→Meter Word) : List α→Meter Word
  | []=>⟨[false],1⟩
  | a::as=>let item:=emit a;let tail:=framed emit as
           ⟨true::(item.value++tail.value),item.work+tail.work+2*item.value.length+3⟩

private theorem framed_value (emit : α→Meter Word) (xs : List α) :
    (framed emit xs).value=frame (fun a=>(emit a).value) xs := by induction xs <;> simp_all [framed,frame]

private theorem framed_work (emit : α→Meter Word) (b : ℕ) (within : ∀a,(emit a).work≤b*(emit a).value.length) (xs : List α) :
    (framed emit xs).work≤(b+3)*(framed emit xs).value.length := by
  induction xs with
  | nil=>simp [framed]
  | cons a xs ih=>have item:=within a;simp only [framed,List.length_cons,List.length_append];nlinarith

private def bit (b : Bool) : Meter Word := ⟨[b],1⟩
private def literal (l : ℕ×Bool) : Meter Word :=
  let ds:=l.1.bits;let body:=framed bit ds
  ⟨l.2::body.value,body.work+2*ds.length+2⟩

private theorem literal_value (l : ℕ×Bool) : (literal l).value=emitLiteral l := by simp [literal,emitLiteral,framed_value,bit]
private theorem literal_work (l : ℕ×Bool) : (literal l).work≤6*(literal l).value.length := by
  have h:=framed_work bit 1 (fun _=>le_rfl) l.1.bits
  have sz:(framed bit l.1.bits).value.length=2*l.1.bits.length+1:=by rw [framed_value];exact framed_bits_length _
  simp only [literal,List.length_cons];omega

private def spelling (F : Rows) := framed (framed literal) F
private theorem spelling_value (F : Rows) : (spelling F).value=emitFormula F := by
  unfold spelling emitFormula;rw [framed_value];congr 1;funext c;rw [framed_value];simp only [literal_value]
private theorem spelling_work (F : Rows) : (spelling F).work≤12*(spelling F).value.length :=
  framed_work _ 9 (framed_work literal 6 literal_work) F

/-- A block creates three triples, twelve ordered rows and 27 literal
records. Each use of the proposed local permutation is a vector access. -/
def render (z : Candidate) : Meter Word :=
  let n:=3*z.parameter+3
  let rows:=(List.finRange n).flatMap (namedBlock (rot n) (Blocks.wires z.table.get))
  let encoded:=spelling rows
  ⟨encoded.value,encoded.work+300*n+5⟩

private theorem render_value (z : Candidate) : (render z).value=z.bytes := by
  change (spelling _).value=_;rw [←named,spelling_value];rfl
private theorem render_work (z : Candidate) : (render z).work≤12*z.bytes.length+300*(3*z.parameter+3)+5 := by
  have bound:=spelling_work (source z.table.get)
  rw [named] at bound
  rw [←render_value];exact Nat.add_le_add_right (Nat.add_le_add_right bound _) _

private def compareBits : Word→Word→Meter Bool
  | [],[]=>⟨true,1⟩
  | a::x,b::y=>if a=b then let rest:=compareBits x y;⟨rest.value,rest.work+2⟩ else ⟨false,2⟩
  | _,_=>⟨false,1⟩
private theorem compare_value (x y : Word) : (compareBits x y).value=(x==y) := by
  induction x generalizing y with
  | nil=>cases y <;> rfl
  | cons a x ih=>cases y with
    | nil=>rfl
    | cons b y=>by_cases eq:a=b <;> simp [compareBits,eq,ih,List.cons_beq_cons]
private theorem compare_work (x y : Word) : (compareBits x y).work≤2*x.length+1 := by
  induction x generalizing y with
  | nil=>cases y <;> rfl
  | cons a x ih=>cases y with
    | nil=>simp [compareBits]
    | cons b y=>have h:=ih y;by_cases eq:a=b <;> simp [compareBits,eq] <;> omega

/-- Read, recover, rebuild, compare, and only then run the finite curve scan. -/
def report (x : Word) : Meter (Option Bool) :=
  let front:=ClauseLocalBlocks.parseNames x
  match front.value with
  | none=>⟨none,front.work+1⟩
  | some F=>
    let prepared:=propose F
    match prepared.value with
    | none=>⟨none,front.work+prepared.work+2⟩
    | some z=>
      let out:=render z;let checked:=compareBits x out.value
      if checked.value then ⟨some (decide (Five.trace (Scan.coefficient x)≠0)),front.work+prepared.work+out.work+checked.work+24*x.length+150⟩
      else ⟨none,front.work+prepared.work+out.work+checked.work+3⟩

theorem value (x : Word) : (report x).value=read x := by
  cases parsed:HistoryCNF.parse x with
  | none=>simp [report,read,recognize,ClauseLocalBlocks.parseNames_value,parsed]
  | some F=>
    cases prop:proposal F with
    | none=>simp [report,read,recognize,validate,ClauseLocalBlocks.parseNames_value,propose_value,parsed,prop]
    | some z=>
      by_cases equal:z.bytes=x
      · simp [report,read,recognize,validate,ClauseLocalBlocks.parseNames_value,propose_value,parsed,prop,
          compare_value,render_value,equal,Option.filter]
      · simp [report,read,recognize,validate,ClauseLocalBlocks.parseNames_value,propose_value,parsed,prop,
          compare_value,render_value,equal,Ne.symm equal,Option.filter]

private theorem parsed_size (x : Word) (F : Rows) (h : HistoryCNF.parse x=some F) : F.length≤x.length := by
  have raw:=SpectralRawFormula.parameter_bounds x (SpectralRawFormula.pack F) (by simp [SpectralRawFormula.parse,h])
  simpa [SpectralRawFormula.pack] using raw.2.1

private theorem sites_le (F : Rows) (z : Candidate) (made : proposal F=some z) : 3*z.parameter+3≤F.length := by
  simp only [proposal,List.size_toArray] at made
  generalize eq:F.length/36=k at made;cases k with
  | zero=>simp at made
  | succ k=>injection made with h;subst z;dsimp only;omega

/-- Includes the metered native-name parse, candidate table, spelling,
complete file comparison and the three phase evaluations on a supported file. -/
def budget (L : ℕ) := 18*(L+1)^3+6000*(L+1)^2

theorem work (x : Word) : (report x).work≤budget x.length := by
  have front:=ClauseLocalBlocks.parseNames_work x
  have nonneg:=Nat.zero_le (x.length*x.length)
  have L:=Nat.zero_le x.length
  cases parsed:HistoryCNF.parse x with
  | none=>simp only [report,ClauseLocalBlocks.parseNames_value,parsed,budget];nlinarith only [front,nonneg,L]
  | some F=>
    have size:=parsed_size x F parsed
    have prepared:=(propose_work F).trans (by omega : 746*(F.length+1)≤746*(x.length+1))
    cases built:proposal F with
    | none=>simp only [report,ClauseLocalBlocks.parseNames_value,parsed,propose_value,built,budget]
            nlinarith only [front,prepared,nonneg,L]
    | some z=>
      have small:=(sites_le F z built).trans size
      have len:z.bytes.length≤1+(8*x.length+3)*(39*x.length):=by
        apply (SharingCircle.polynomial_size (rot _) (Blocks.wires z.table.get)).trans;gcongr
      have encoded:=render_work z;have compared:=compare_work x (render z).value
      simp only [report,ClauseLocalBlocks.parseNames_value,parsed,propose_value,built,budget]
      split <;> try dsimp only
      all_goals nlinarith only [front,prepared,small,len,encoded,compared,nonneg,L]

end PhysicalPnp.WiringCurve.Discovery.Work
