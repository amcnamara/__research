import PhysicalPnp.WiringCrossedNamesRead
import Mathlib.Data.List.FinRange

/-! Operation counts in the numeric-name word model. The two variable-size
searches are explicitly instrumented: each lookup for a local copy target,
and each comparison in the installation-wide distinct-name check. Record
comparison has three fields. The inverse and the validation of each
twelve-entry permutation have fixed size. -/
namespace PhysicalPnp.WiringCrossedNames.Work

open ClauseEnergyPolynomial (Meter)
open WiringResidue (Wiring)
open SharingCircle (Site Order)
open WiringCrossed (pos)

def first (p : α→Bool) : List α→Meter (Option α)
  | []=>⟨none,0⟩
  | a::as=>if p a then ⟨some a,1⟩ else
    let q:=first p as;⟨q.value,q.work+1⟩

theorem first_value (p : α→Bool) (as : List α) : (first p as).value=as.find? p := by
  induction as with | nil=>rfl | cons a as ih=>cases e:p a <;> simp [first,e,ih]

theorem first_work (p : α→Bool) (as : List α) : (first p as).work≤as.length := by
  induction as with
  | nil=>rfl
  | cons a as ih=>cases e:p a <;> simp [first,e];omega

def distinct : List ℕ→Meter Bool
  | []=>⟨true,0⟩
  | a::as=>
    let h:=first (fun v=>v==a) as
    if h.value.isSome then ⟨false,h.work+1⟩ else
      let r:=distinct as;⟨r.value,h.work+r.work+1⟩

theorem distinct_value (xs : List ℕ) : (distinct xs).value=true ↔ xs.Nodup := by
  induction xs with
  | nil=>simp [distinct]
  | cons x xs ih=>
    have has : (xs.find? (fun v=>v==x)).isSome=true ↔ x∈xs := by simp
    by_cases h:x∈xs
    · simp [distinct,first_value,has.mpr h,h]
    · have bad : (xs.find? (fun v=>v==x)).isSome=false := Bool.eq_false_iff.mpr (fun y=>h (has.mp y))
      simp [distinct,first_value,bad,h,ih]

theorem distinct_work (xs : List ℕ) : (distinct xs).work≤(xs.length+1)^2 := by
  induction xs with
  | nil=>simp [distinct]
  | cons x xs ih=>
    have cap:=first_work (fun v=>v==x) xs
    simp only [distinct,List.length_cons]
    split <;> dsimp <;> nlinarith

def collected (r : Registration k) : List ℕ :=
  List.ofFn (fun i : Fin ((12*k)*4)=>r.name (finProdFinEquiv.symm i))

theorem collected_iff (r : Registration k) : (collected r).Nodup ↔ Function.Injective r.name := by
  rw [collected,List.nodup_ofFn]
  constructor
  · intro h x y eq
    have e:=@h (finProdFinEquiv x) (finProdFinEquiv y) (by simpa using eq)
    exact finProdFinEquiv.injective e
  · intro h;exact h.comp finProdFinEquiv.symm.injective

def probe (r : Vector Station (12*k)) (j : Fin k) (i : Fin 12) : Meter (Option (Fin 12)) :=
  first (fun l=>(r.get (pos j l)).copyName==(r.get (pos j i)).reportedCopy) (List.finRange 12)

def infer (r : Vector Station (12*k)) (j : Fin k) : Meter (Order 12) :=
  let found:=Vector.ofFn (probe r j)
  let f:=found.map (fun a=>a.value.getD 0)
  ⟨permutation f.get,700+4*(∑i : Fin 12,(found.get i).work)⟩

private theorem get_map (f : Fin n→α) (g : α→β) (i : Fin n) : ((Vector.ofFn f).map g).get i=g (f i) := by
  simp [Vector.get]

theorem infer_value (r : Vector Station (12*k)) (j : Fin k) :
    (infer r j).value=permutation (forward r j) := by
  have entries : ((Vector.ofFn (probe r j)).map (fun a=>a.value.getD 0)).get=forward r j := by
    funext i;rw [get_map];unfold probe forward;rw [first_value]
  simp only [infer,entries]

theorem infer_work (r : Vector Station (12*k)) (j : Fin k) : (infer r j).work≤1276 := by
  have h (i : Fin 12) : (probe r j i).work≤12:=by
    simpa [probe] using (first_work (fun l=>(r.get (pos j l)).copyName==(r.get (pos j i)).reportedCopy) (List.finRange 12))
  have cap:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i)
  simp [infer,Vector.get] at cap ⊢;omega

def compareRows : Wiring ℕ→Wiring ℕ→Meter Bool
  | [],[]=>⟨true,1⟩
  | a::as,b::bs=>if a=b then let r:=compareRows as bs;⟨r.value,r.work+5⟩ else ⟨false,5⟩
  | _,_=>⟨false,1⟩

theorem compare_value (x y : Wiring ℕ) : (compareRows x y).value=true ↔ x=y := by
  induction x generalizing y with
  | nil=>cases y <;> simp [compareRows]
  | cons a as ih=>cases y with
    | nil=>simp [compareRows]
    | cons b bs=>by_cases h:a=b <;> simp [compareRows,h,ih]

theorem compare_work (x y : Wiring ℕ) : (compareRows x y).work≤5*x.length+1 := by
  induction x generalizing y with
  | nil=>cases y <;> simp [compareRows]
  | cons a as ih=>cases y with
    | nil=>simp [compareRows]
    | cons b bs=>
      have h:=ih bs
      by_cases e:a=b <;> simp [compareRows,e] <;> omega

def registration (k : ℕ) (W : Wiring ℕ) : Meter (Option (Registration k)) :=
  let slots:=table k W
  let parts:=Vector.ofFn (infer slots)
  let reg : Registration k:=⟨slots,parts.map (·.value)⟩
  let names:=distinct (collected reg)
  let check:=compareRows (layout reg.programs.get reg.name) W
  ⟨if names.value && check.value then some reg else none,
    names.work+check.work+(∑i : Fin k,(parts.get i).work)+20*W.length+1200*k+20⟩

private theorem computed (k : ℕ) (W : Wiring ℕ) :
    (⟨table k W,(Vector.ofFn (infer (table k W))).map (·.value)⟩ : Registration k)=recover k W := by
  unfold recover;congr 1;apply Vector.ext;intro i h;simp [infer_value]

private theorem programs (k : ℕ) (W : Wiring ℕ) :
    ((Vector.ofFn (infer (table k W))).map (·.value)).get=(recover k W).programs.get :=
  congrArg (fun (r : Registration k)=>r.programs.get) (computed k W)

theorem registration_value (k : ℕ) (W : Wiring ℕ) : (registration k W).value=registerAt k W := by
  simp only [registration,computed,programs,registerAt,Bool.and_eq_true,distinct_value,collected_iff,compare_value]
  by_cases h:Valid W (recover k W)
  · rw [if_pos h,if_pos ⟨fun {_ _}=>h.1 _ _,h.2⟩]
  · rw [if_neg h,if_neg (fun p=>h ⟨fun _ _ q=>p.1 q,p.2⟩)]

theorem registration_work (k : ℕ) (W : Wiring ℕ) :
    (registration k W).work≤(48*k+1)^2+2700*k+20*W.length+21 := by
  let r:=recover k W
  have names:=distinct_work (collected r)
  have check:=compare_work (layout r.programs.get r.name) W
  have parts:=Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin k) _=>infer_work (table k W) i)
  simp only [registration,computed,programs]
  rw [show (collected r).length=12*k*4 from by simp [collected]] at names
  rw [layout_length] at check
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at parts
  simp [Vector.get] at parts ⊢
  dsimp [r] at names check
  nlinarith

/-- The original named parser is metered. The junction parser requires four
list records, at most nine literals and at most nine numeric comparisons per
successful group. Even a longer malformed row is compared with that fixed
template. The scalar verdict is computed after successful registration. -/
def report (w : Word) : Meter (Option (Σ k,Registration k)) :=
  let raw:=ClauseLocalBlocks.parseNames w
  match raw.value with
  | none=>⟨none,raw.work+1⟩
  | some F=>
    let rows:=WiringTernary.parseRows F
    let front:=raw.work+100*(F.length+1)
    match rows with
    | none=>⟨none,front⟩
    | some W=>
      let k:=W.length/36
      let result:=registration k W
      ⟨result.value.map (Sigma.mk k),front+result.work⟩

theorem report_value (w : Word) : (report w).value=recognize w := by
  cases h:HistoryCNF.parse w with
  | none=>simp [report,recognize,ClauseLocalBlocks.parseNames_value,h]
  | some F=>
    cases t:WiringTernary.parseRows F with
    | none=>simp [report,recognize,ClauseLocalBlocks.parseNames_value,h,t]
    | some W=>simp [report,recognize,ClauseLocalBlocks.parseNames_value,h,t,register,registration_value]

def rawBound (L : ℕ) := 18*(L+1)^3+(48*L+1)^2+3000*(L+1)

private theorem original_size (w : Word) (F : Std.Sat.CNF ℕ) (got : HistoryCNF.parse w=some F) : F.length≤w.length := by
  obtain ⟨f,rfl,rfl⟩:=(BinarySATRaw.parse_iff ..).mp got
  rw [SpectralRawFormula.code_length]
  simp only [BinarySATRaw.meaning,List.length_map];omega

theorem report_work (w : Word) : (report w).work≤rawBound w.length := by
  have source:=ClauseLocalBlocks.parseNames_work w
  cases h:HistoryCNF.parse w with
  | none=>simp only [report,ClauseLocalBlocks.parseNames_value,h,rawBound];omega
  | some F=>
    have size:=original_size w F h
    cases t:WiringTernary.parseRows F with
    | none=>simp only [report,ClauseLocalBlocks.parseNames_value,h,t,rawBound];omega
    | some W=>
      have l (V : Wiring ℕ) : (WiringResidue.formula V).length=4*V.length := by
        induction V with
        | nil=>rfl
        | cons s ss ih=>change (s.rows++WiringResidue.formula ss).length=_
                        simp [ih,SharingCircle.Triple.rows,Nat.mul_succ]
      have small : W.length≤w.length:=by rw [←WiringTernary.parseRows_eq _ _ t,l] at size;omega
      have k : W.length/36≤w.length:=(Nat.div_le_self ..).trans small
      have base:=(registration_work (W.length/36) W)
      have sq : (48*(W.length/36)+1)^2≤(48*w.length+1)^2:=by gcongr
      simp only [report,ClauseLocalBlocks.parseNames_value,h,t,rawBound]
      omega

end PhysicalPnp.WiringCrossedNames.Work
