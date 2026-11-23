import PhysicalPnp.ClauseLocalAffineBlock
import PhysicalPnp.SpectralRawFormula

/-! Group the original clauses by their exact unordered set of names.
Each retained group has at most three distinct input coordinates and an
eager Boolean table of at most eight rows. Coordinates stay shared
between groups. -/

namespace PhysicalPnp.ClauseLocalBlocks

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalAffine (Block Bits Pass Closed xor3)
open GroundReadoutTernary (Table)
open private restore from PhysicalPnp.GroundReadoutTernary

def scope [DecidableEq α] (c : CNF.Clause α) : Finset α := (c.map Prod.fst).toFinset
def fiber [DecidableEq α] (F : CNF α) (s : Finset α) : CNF α := F.filter (fun c=>decide (scope c=s))
def Narrow (F : Formula n) := ∀ c∈F,(scope c).card≤3

theorem width_three (F : Formula n) (h : ∀c∈F,c.length≤3) : Narrow F := by
  intro c mem
  exact (List.toFinset_card_le _).trans ((List.length_map ..).le.trans (h c mem))

abbrev Tagged (n : ℕ) := Finset (Fin n) × CNF.Clause (Fin n)
def label (F : Formula n) : List (Tagged n) := F.map (fun c=>(scope c,c))
def keys (ts : List (Tagged n)) := (ts.map Prod.fst).dedup
def bucket (ts : List (Tagged n)) (s : Finset (Fin n)) : Formula n :=
  ts.filterMap (fun t=>if t.1=s then some t.2 else none)

theorem bucket_eq (F : Formula n) (s : Finset (Fin n)) : bucket (label F) s=fiber F s := by
  induction F with
  | nil => rfl
  | cons c F ih => by_cases hit : scope c=s <;> simp [bucket,label,fiber,hit] at ih ⊢ <;> exact ih

theorem key_mem (F : Formula n) (s : Finset (Fin n)) : s∈keys (label F) ↔ ∃c∈F,scope c=s := by
  simp [keys,label,List.map_map,Function.comp_def]

private theorem locality (F : Formula n) (s : Finset (Fin n)) (x y : Bits n)
    (same : ∀i∈s,x i=y i) : (fiber F s).eval x=(fiber F s).eval y := by
  apply CNF.eval_congr
  rintro i ⟨c,mem,literal⟩
  have equal := of_decide_eq_true (List.mem_filter.mp mem).2
  apply same i
  rw [←equal]
  apply List.mem_toFinset.mpr
  rcases literal with h|h <;> exact List.mem_map.mpr ⟨_,h,rfl⟩

def build (s : Finset (Fin n)) (small : s.card≤3) (cs : Formula n) : Block n :=
  let a := s.sort (·≤·)
  ⟨a,Finset.sort_nodup _ _,by simpa [a] using small,
    Table.make a.length (fun y=>cs.eval (restore a y))⟩

theorem build_read (F : Formula n) (s : Finset (Fin n)) (small : s.card≤3) (x : Bits n) :
    (build s small (fiber F s)).read x=(fiber F s).eval x :=
  GroundReadoutTernary.record_spec (s.sort (·≤·)) (by simpa using small) ((fiber F s).eval ·)
    (fun a b same=>locality F s a b (fun i mem=>same i (by simpa using mem))) x

def mounted (ts : List (Tagged n)) (s : Finset (Fin n)) : Option (Block n) :=
  if small : s.card≤3 then some (build s small (bucket ts s)) else none

def groups (F : Formula n) : List (Block n) :=
  let labeled := label F
  (keys labeled).filterMap (mounted labeled)

theorem group_mem (F : Formula n) (B : Block n) : B∈groups F ↔
    ∃s∈keys (label F),∃small : s.card≤3,B=build s small (fiber F s) := by
  change _∈(keys (label F)).filterMap _ ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s,mem,hit⟩
    unfold mounted at hit
    split at hit
    · rename_i small
      exact ⟨s,mem,small,(Option.some.inj hit).symm.trans (by rw [bucket_eq])⟩
    · simp at hit
  · rintro ⟨s,mem,small,rfl⟩
    exact ⟨s,mem,by simp [mounted,small,bucket_eq]⟩

theorem exact (F : Formula n) (narrow : Narrow F) (x : Bits n) : Pass (groups F) x ↔ F.eval x=true := by
  change _ ↔ F.all (fun c=>c.eval x)=true
  rw [List.all_eq_true]
  constructor
  · intro pass c hc
    let s := scope c
    have small := narrow c hc
    have present := (group_mem F _).mpr ⟨s,(key_mem F s).mpr ⟨c,hc,rfl⟩,small,rfl⟩
    have hit := (build_read F s small x).symm.trans (pass _ present)
    have self : c∈fiber F s := List.mem_filter.mpr ⟨hc,decide_eq_true rfl⟩
    exact (List.all_eq_true.mp hit) c self
  · intro all B mem
    obtain ⟨s,_,small,rfl⟩ := (group_mem F B).mp mem
    rw [build_read]
    exact List.all_eq_true.mpr (fun c hc=>all c (List.mem_filter.mp hc).1)

/-- An empty fiber accepts all rows. This formulation does not require
knowing the order of the block's three local coordinates. -/
def ByScopeAffine (F : Formula n) := ∀s,Closed (fun x=>(fiber F s).eval x)

private theorem extend_xor (a : List (Fin n)) (x y z : Bits a.length) :
    restore a (xor3 x y z)=xor3 (restore a x) (restore a y) (restore a z) := by
  funext i
  by_cases mem : i∈a <;> simp [restore,xor3,mem]

theorem groups_affine (F : Formula n) (h : ByScopeAffine F) : ∀B∈groups F,B.Affine := by
  intro B mem
  obtain ⟨s,_,small,rfl⟩ := (group_mem F B).mp mem
  intro x y z hx hy hz
  simp only [build,Table.get_make] at hx hy hz ⊢
  rw [extend_xor]
  exact h s _ _ _ hx hy hz

theorem group_count (F : Formula n) : (groups F).length≤F.length := by
  exact (List.length_filterMap_le ..).trans ((List.dedup_sublist _).length_le.trans_eq (by simp [label]))

theorem group_rows (B : Block n) : B.table.leaves≤8 :=
  (Table.count B.table).le.trans (Nat.pow_le_pow_right (by decide) B.small)

def fits (F : Formula n) := F.all (fun c=>decide ((scope c).card≤3))
@[simp] theorem fits_iff (F : Formula n) : fits F=true ↔ Narrow F := by
  simp [fits,Narrow,List.all_eq_true]

inductive Front where
  | malformed
  | wide
  | loaded (p : SpectralRawFormula.Packed) (blocks : List (Block p.names.length))

def parse (w : Word) : Front :=
  match SpectralRawFormula.parse w with
  | none => .malformed
  | some p => if fits p.formula then .loaded p (groups p.formula) else .wide

theorem parse_loaded (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (narrow : Narrow p.formula) : parse w=.loaded p (groups p.formula) := by
  simp [parse,parsed,(fits_iff ..).mpr narrow]

theorem parsed_sat (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (narrow : Narrow p.formula) : HistoryCNF.BinarySAT w ↔ ∃ x,Pass (groups p.formula) x := by
  simp [SpectralRawFormula.parse_sat,parsed,exact p.formula narrow]

end PhysicalPnp.ClauseLocalBlocks
