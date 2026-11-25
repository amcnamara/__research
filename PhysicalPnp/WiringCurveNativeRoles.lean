import PhysicalPnp.WiringCurveNativePairs
import PhysicalPnp.WiringCrossedNamesRead

/-! A finite tagger extracts the four declared numerical names of each
ordered twelve-row station directly from the raw input. Joined to the
all-pairs machine, it checks global injectivity under arbitrary renaming
and arbitrary binary spellings of those names. -/
namespace PhysicalPnp.WiringCurve.Native.Roles

open Std.Sat SharingCircle BinarySATRaw
open BinarySATGrammar (address digits)
open private frame from PhysicalPnp.HistoryCNF

inductive State | top (row : Fin 12) | row (row : Fin 12) (col : Fin 4) | sign (row : Fin 12) (col : Fin 4)
  | tag (row : Fin 12) (col : Fin 4) (first : Bool) | digit (row : Fin 12) (col : Fin 4) | done
  deriving Fintype

def step : State→Bool→State
  | .top r,true=>.row r 0 | .top _,false=>.done
  | .row r c,true=>.sign r c | .row r _,false=>.top (r+1)
  | .sign r c,_=>.tag r c true
  | .tag r c _,true=>.digit r c | .tag r c _,false=>.row r (c+1)
  | .digit r c,_=>.tag r c false
  | .done,_=>.done

def wanted (r : Fin 12) (c : Fin 4) := (r==4 && c.val<3) || (r==8 && c==0)
def marked : State→Bool | .tag r c first=>first && wanted r c | _=>false
def tags : Pairs.Tags State := ⟨.top 0,step,marked⟩

def columns (r : Fin 12) : Fin 4→CNF.Clause ℕ→List ℕ
  | _,[]=>[]
  | c,l::ls=>(if wanted r c then [l.1] else [])++columns r (c+1) ls

def declarations : Fin 12→CNF ℕ→List ℕ
  | _,[]=>[]
  | r,c::F=>columns r 0 c++declarations (r+1) F

private theorem digits_end (ds tail : Word) : digits (digitsCode ds++tail)=ds := by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>change d::digits (digitsCode ds++tail)=d::ds;rw [ih]

private theorem ignore (r : Fin 12) (c : Fin 4) (ds tail : Word) :
    Pairs.labels tags (.tag r c false) (digitsCode ds++tail)=Pairs.labels tags (.row r (c+1)) tail := by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>exact ih

private theorem numeral (r : Fin 12) (c : Fin 4) (ds tail : Word) :
    Pairs.labels tags (.tag r c true) (digitsCode ds++tail)=
      (if wanted r c then [ds.foldr Nat.bit 0] else [])++Pairs.labels tags (.row r (c+1)) tail := by
  have a:address (digitsCode ds++tail)=ds.foldr Nat.bit 0:=by rw [address,digits_end]
  cases ds with
  | nil=>cases h:wanted r c <;> simp [digitsCode,frame,Pairs.labels,tags,marked,step,h,address,digits]
  | cons d ds=>
    change (if true && wanted r c then address (digitsCode (d::ds)++tail)::Pairs.labels tags (.tag r c false) (digitsCode ds++tail)
      else Pairs.labels tags (.tag r c false) (digitsCode ds++tail))=_
    rw [a,ignore];cases wanted r c <;> rfl

private theorem row (r : Fin 12) (c : Fin 4) (ls : List Literal) (tail : Word) :
    Pairs.labels tags (.row r c) (clauseCode ls++tail)=columns r c (ls.map value)++Pairs.labels tags (.top (r+1)) tail := by
  induction ls generalizing c with
  | nil=>rfl
  | cons l ls ih=>
    change Pairs.labels tags (.tag r c true) ((digitsCode l.1++clauseCode ls)++tail)=_
    rw [List.append_assoc,numeral,ih];simp [columns,value,List.append_assoc]

private theorem spelled (r : Fin 12) (F : BinarySATRaw.Formula) :
    Pairs.labels tags (.top r) (code F)=declarations r (meaning F) := by
  induction F generalizing r with
  | nil=>rfl
  | cons c F ih=>change Pairs.labels tags (.row r 0) (clauseCode c++code F)=_
                 rw [row,ih];rfl

theorem parsed (x : Word) (F : CNF ℕ) (ok : HistoryCNF.parse x=some F) :
    Pairs.labels tags tags.start x=declarations 0 F := by
  obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff x F).mp ok;exact spelled 0 R

private def slots (i : Fin n) : List (Site n) := [data i,left i,right i,copy i]

private theorem station_block (e σ : Order n) (name : Site n→ℕ) (i : Fin n) (tail : CNF ℕ) :
    declarations 0 (((SharingCircle.block e σ i).relabel name)++tail)=
      (slots i).map name++declarations 0 tail := by
  rfl

private theorem table (e σ : Order n) (name : Site n→ℕ) :
    declarations 0 ((formula e σ).relabel name)=
      ((List.finRange n).flatMap slots).map name := by
  have all_ (l : List (Fin n)) :
      declarations 0 (l.flatMap (fun i=>(SharingCircle.block e σ i).relabel name))=
        (l.flatMap slots).map name:=by
    induction l with
    | nil=>rfl
    | cons i is ih=>rw [List.flatMap_cons,station_block,ih,List.flatMap_cons,List.map_append]
  simpa [formula,CNF.relabel,List.map_flatMap] using all_ (List.finRange n)

private def rail : Equiv.Perm (Fin 4) where
  toFun:=![0,2,3,1]
  invFun:=![0,3,1,2]
  left_inv:=by decide
  right_inv:=by decide

private theorem numbered (name : Site n→ℕ) :
    ((List.finRange n).flatMap slots).map name=List.ofFn
      (fun i : Fin (n*4)=>name ((finProdFinEquiv.symm i).1,rail (finProdFinEquiv.symm i).2)) := by
  rw [List.ofFn_mul,List.map_flatMap]
  simp only [List.ofFn_eq_map,List.flatMap_def,List.map_map]
  congr 1;apply List.map_congr_left;intro i _
  have here (j : Fin 4) : finProdFinEquiv (i,j)=
      (⟨i.val*4+j.val,by have:=j.isLt;have:=i.isLt;omega⟩ : Fin (n*4)):=Fin.ext (by dsimp [finProdFinEquiv];omega)
  simp_rw [←here,Equiv.symm_apply_apply]
  rfl

/-- This comparison uses the actual spellings and is exact even when two
differently encoded labels collide. No injectivity hypothesis is assumed. -/
theorem layout_iff (ps : WiringCrossed.Program k) (name : Site (12*k)→ℕ) (x : Word)
    (presentation : HistoryCNF.parse x=some ((formula (rot _) (WiringCrossed.wires ps)).relabel name)) :
    Pairs.distinct tags x=true ↔ Function.Injective name := by
  rw [Pairs.distinct,decide_eq_true_eq,parsed _ _ presentation,table,numbered,List.nodup_ofFn]
  let e : Fin ((12*k)*4) ≃ Site (12*k) := finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr rail)
  change Function.Injective (name ∘ e) ↔ Function.Injective name
  constructor
  · intro h a b eq;apply e.symm.injective;apply h;simpa [Function.comp_def] using eq
  · intro h;exact h.comp e.injective

/-- The single-head deadline also applies to malformed files. On parsed
layouts it decides precisely whether the four roles per station are unique. -/
theorem native_runs (x : Word) : let M:=Pairs.machine tags
    (M.run (M.initial x []) (16*(x.length+2)^4)).control=.halt (Pairs.distinct tags x) := by
  simpa [Pairs.clock] using Pairs.native tags x

end PhysicalPnp.WiringCurve.Native.Roles
