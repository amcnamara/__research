import PhysicalPnp.WiringNineReader
import PhysicalPnp.FiniteObservation
import PhysicalPnp.VerifierMaskHornRecoveryParityNative

/-! One read-only native pass on the canonical numeric layout. The
framing control consumes each raw bit, retaining the clause position
modulo 72, its residue accumulator and the current numeral modulo 24.
The final finite control can test any one of the nine possible codes. -/
namespace PhysicalPnp.WiringNineReader.Native
open Std.Sat
open SharingCircle (Triple)
open BinarySATRaw (code clauseCode digitsCode)
open VerifierMaskSlots (Phase)
open WiringCrossingDefect (Lane)
open WiringNinePhase (weight selected)

abbrev Row := ZMod 72
abbrev Digit := ZMod 24
abbrev Result := ZMod 9
abbrev State := Phase × Row × Result × Digit × Digit

def idle (q : Phase) (p : Row) (z : Result) : State := (q,p,z,0,0)
def gain (p : Row) : Result := if p.val%12=0 then weight ((p.val/12 : ℕ) : Lane) else 0
def bitValue (a : Digit) : Result := (selected ((a.val/4 : ℕ) : Lane)).toNat

def step (s : State) (b : Bool) : State :=
  let (q,p,z,a,d) := s
  match q with
  | .top => idle (if b then .clause else .stop) p z
  | .clause => if b then idle .sign p z else idle .top (p+1) (z+gain p)
  | .sign => (.tag,p,z,0,1)
  | .tag => if b then (.digit,p,z,a,d) else idle .clause p (z-gain p*bitValue a)
  | .digit => (.tag,p,z,if b then a+d else a,d+d)
  | .stop => s

def codeAt (w : Word) : Result := (w.foldl step (idle .top 0 0)).2.2.1

private theorem digits (ds : Word) (p : Row) (z : Result) (a d : Digit) :
    (digitsCode ds).foldl step (.tag,p,z,a,d)=
      idle .clause p (z-gain p*bitValue (a+d*((ds.foldr Nat.bit 0:ℕ):Digit))) := by
  induction ds generalizing a d with
  | nil => simp [digitsCode,idle,step];rfl
  | cons b ds ih =>
    change (digitsCode ds).foldl step (.tag,p,z,if b then a+d else a,d+d)=_
    rw [ih]
    congr 3
    cases b <;> simp [Nat.bit] <;> ring_nf

def literalSum (c : CNF.Clause ℕ) := (c.map (fun l=>bitValue (l.1 : Digit))).sum

private theorem clause (ls : List BinarySATRaw.Literal) (p : Row) (z : Result) :
    (clauseCode ls).foldl step (idle .clause p z)=
    idle .top (p+1) (z+gain p*(1-literalSum (ls.map BinarySATRaw.value))) := by
  induction ls generalizing z with
  | nil => simp [clauseCode,literalSum,idle,step];rfl
  | cons l ls ih =>
    change (digitsCode l.1 ++ clauseCode ls).foldl step (.tag,p,z,0,1)=_
    rw [List.foldl_append,digits,ih]
    simp only [List.map_cons,literalSum,List.sum_cons,BinarySATRaw.value,one_mul,zero_add]
    congr 1
    ring_nf

def sum (p : Row) : CNF ℕ→Result
  | [] => 0
  | c::F => gain p*(1-literalSum c)+sum (p+1) F

private theorem formula (F : BinarySATRaw.Formula) (p : Row) (z : Result) :
    (code F).foldl step (idle .top p z)=idle .stop (p+F.length) (z+sum p (BinarySATRaw.meaning F)) := by
  induction F generalizing p z with
  | nil => simp [BinarySATRaw.meaning,sum,code,idle,step];rfl
  | cons c F ih =>
    change (clauseCode c++code F).foldl step (idle .clause p z)=_
    rw [List.foldl_append,clause,ih]
    simp only [BinarySATRaw.meaning,List.map_cons,sum,List.length_cons,Nat.cast_add,Nat.cast_one]
    congr 1 <;> ring_nf

theorem code_parsed (w : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse w=some F) :
    codeAt w=sum 0 F := by
  obtain ⟨R,rfl,rfl⟩ := (BinarySATRaw.parse_iff ..).mp parsed
  rw [codeAt,formula]
  simp [idle]

def offset (i k : ℕ) : Row := ((12*i+k : ℕ):Row)

private theorem gain_first (i : ℕ) : gain (offset i 0)=weight (i:Lane) := by
  have v : (offset i 0).val=(12*i)%72 := by
    change ((12*i+0 : ℕ):Row).val=_
    rw [Nat.add_zero,ZMod.val_natCast]
  have a : (12*i)%72%12=0 := by omega
  have b : (12*i)%72/12=i%6 := by omega
  simp only [gain,v,a,if_true,b]
  apply congrArg weight
  apply Fin.ext
  simp

private theorem dormant (i k : ℕ) (low : 0<k) (hi : k<12) : gain (offset i k)=0 := by
  have v : (offset i k).val=(12*i+k)%72 := ZMod.val_natCast ..
  have bad : (12*i+k)%72%12≠0 := by omega
  simp only [gain,v,if_neg bad]

private theorem advance (i k : ℕ) : offset i k+1=offset i (k+1) := by simp [offset,add_assoc]
private theorem turn (i : ℕ) : offset i 12=offset (i+1) 0 := by
  unfold offset;rw [show 12*i+12=12*(i+1)+0 by omega]

private theorem skip (i k : ℕ) (cs F : CNF ℕ) (start : 0<k) (bound : k+cs.length≤12) :
    sum (offset i k) (cs++F)=sum (offset i (k+cs.length)) F := by
  induction cs generalizing k with
  | nil => simp
  | cons c cs ih =>
    have lim : k<12 := by simp at bound;omega
    rw [List.cons_append,sum,dormant i k start lim,zero_mul,zero_add,advance,ih _ (by omega) (by simp at bound;omega)]
    congr 2; simp;omega

open WiringCrossingDefect.Reader (Station mounted station formula_eq)

private theorem packet (s : Station ℕ) (F : CNF ℕ) (i : ℕ) : sum (offset i 0) (s.rows++F)=
    weight (i:Lane)*(1-(bitValue (s.window.a:Digit)+bitValue (s.window.b:Digit)+bitValue (s.window.c:Digit)))+
    sum (offset (i+1) 0) F := by
  let tail := s.rows.tail
  have h : tail.length=11 := rfl
  change sum (offset i 0) ([(s.window.a,true),(s.window.b,true),(s.window.c,true)]::(tail++F))=_
  rw [sum,gain_first,advance,skip i 1 tail F (by decide) (by rw [h]),h,turn]
  simp [literalSum,add_assoc]

private theorem code_stations (ss : List (Station ℕ)) (i : ℕ) :
    sum (offset i 0) (mounted ss)=
      ((ss.zipIdx i).map (fun (s,k)=>weight (k:Lane)*(1-sumAt (fun v : ℕ=>bitValue (v:Digit)) s.window))).sum := by
  induction ss generalizing i with
  | nil => rfl
  | cons s ss ih =>
    change sum (offset i 0) (s.rows++mounted ss)=_
    rw [packet,ih]
    rfl

private theorem digit_site (i : Fin (m*6)) (t : Fin 4) :
    bitValue (canonical _ (i,t):Digit)=((selected (WiringCrossingDefect.lane i)).toNat : Result) := by
  have a : (canonical _ (i,t):Digit).val=(t.val+4*i.val)%24 := rfl
  have b : (t.val+4*i.val)%24/4=i.val%6 := by have := t.isLt;omega
  rw [bitValue,a,b]
  have eq : (((i.val%6):ℕ):Lane)=WiringCrossingDefect.lane i := by
    apply Fin.ext
    change i.val%6%6=i.val%6
    omega
  rw [eq]

theorem code_file (j : ℕ) (b : Bool) : codeAt (WiringNinePhase.file j b)=if b then 0 else 3 := by
  rw [code_parsed _ _ (parsed_file j b),formula_eq]
  change sum (offset 0 0) _=_
  rw [code_stations,zip_tab,List.map_ofFn,List.sum_ofFn]
  apply Eq.trans _ (WiringNinePhase.response j b)
  unfold WiringNinePhase.diagnostic WiringNinePhase.mismatch
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,station,sumAt,SharingCircle.data,SharingCircle.copy,digit_site]
  rfl

open private phaseIds from PhysicalPnp.VerifierMaskHornRecoveryParityNative
open private scanMachine scan_prefix scan_result from PhysicalPnp.FiniteObservation

/-- The numerical control encoding is fixed; no array of source positions
or program advice is installed. The all-zero control is the start. -/
private def index : State ≃ Fin 2239488 :=
  (phaseIds.prodCongr (((Equiv.refl (Fin 72)).prodCongr
    (((Equiv.refl (Fin 9)).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv)).trans finProdFinEquiv

private def advanceCode (s : Fin 2239488) (b : Bool) := index (step (index.symm s) b)

/-- Tests a chosen final residue on the native binary tape. -/
def machine (r : Result) := scanMachine (q:=2239487) advanceCode (fun s=>decide ((index.symm s).2.2.1=r))

private theorem control_state (w : Word) :
    index.symm (w.foldl advanceCode 0)=w.foldl step (idle .top 0 0) := by
  have sim (u : Word) (v : State) : u.foldl advanceCode (index v)=index (u.foldl step v) := by
    induction u generalizing v with
    | nil => rfl
    | cons b u ih => simpa only [List.foldl_cons,advanceCode,Equiv.symm_apply_apply] using ih (step v b)
  have first : index (idle .top 0 0)=0 := rfl
  have run := sim w (idle .top 0 0)
  rw [first] at run
  rw [run,Equiv.symm_apply_apply]

def register (q : Fin 2239488) : Result := (index.symm q).2.2.1

set_option maxRecDepth 4096 in
/-- The entire residue occupies a readable field of one live control
after the last input bit, while all original tape symbols survive. -/
theorem stored (w : Word) :
    let M := machine 0
    let c := M.run (M.initial w []) w.length
    ∃ q, c.control=.live q ∧ register q=codeAt w ∧ c.pos=(w.length:ℤ) ∧ c.tape=(M.initial w []).tape := by
  dsimp only
  have ran := scan_prefix (q:=2239487) advanceCode
    (fun s=>decide ((index.symm s).2.2.1=(0:Result))) w w.length (le_refl _)
  change (machine 0).run ((machine 0).initial w []) w.length=_ at ran
  rw [ran,List.take_length]
  exact ⟨_,rfl,congrArg (fun s : State=>s.2.2.1) (control_state w),rfl,rfl⟩

theorem halts (r : Result) (w : Word) : ((machine r).run ((machine r).initial w []) (w.length+1)).control=
    .halt (decide (codeAt w=r)) := by
  apply Eq.trans (scan_result ..)
  rw [control_state]
  rfl

theorem native_file (j : ℕ) (b : Bool) (r : Result) : let w := WiringNinePhase.file j b
    ((machine r).run ((machine r).initial w []) (w.length+1)).control =
      .halt (decide ((if b then 0 else 3)=r)) := by
  dsimp only
  rw [halts,code_file]

end PhysicalPnp.WiringNineReader.Native
