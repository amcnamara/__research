import PhysicalPnp.TourSwitchTargetRaw
import PhysicalPnp.TourSwitchChartAddress

/-! An input adapter needs only the explicit forward image lists. Row zero
is the target permutation and rows one through k are the optional factors
in travel order. A malformed non-bijection maps to a fixed regular no-file.
The finite types specify the public dimensions and range of each label. -/
namespace PhysicalPnp.TourSwitchTarget

open Equiv Equiv.Perm TourSwitchLayers
open TourSwitchFlagClock (selected)
open TourSwitchChart (checked)

abbrev Images (n k : ℕ) := Vector (Vector (Fin n) n) (k+1)

def decode (ts : Images n k) : Option (Vector (Perm (Fin n)) (k+1)) :=
  let found := ts.map checked
  if (List.finRange (k+1)).all (fun j => (found.get j).isSome)
  then some (found.map (fun o => o.getD 1)) else none

def Stores (ts : Images n k) (ps : Vector (Perm (Fin n)) (k+1)) :=
  ∀ i x, ps.get i x = (ts.get i).get x

private theorem checked_exact (v : Vector (Fin n) n) (p : Perm (Fin n)) :
    checked v = some p ↔ ∀ x,p x=v.get x := by
  constructor
  · intro h x; exact TourSwitchChart.checked_spec v h x
  · intro eq
    have val : p.toFun=TourSwitchChart.imageAt v := funext eq
    obtain ⟨q,hit⟩ := TourSwitchChart.checked_exists v (val ▸ p.bijective)
    have same : q=p := Equiv.ext (fun x => (TourSwitchChart.checked_spec _ hit x).trans (eq x).symm)
    exact same ▸ hit

theorem decode_iff (ts : Images n k) (ps : Vector (Perm (Fin n)) (k+1)) :
    decode ts=some ps ↔ Stores ts ps := by
  constructor
  · unfold decode
    dsimp only
    split
    · rename_i all_
      intro hit; cases hit
      intro i x
      have some_ : (checked (ts.get i)).isSome=true := by
        simpa [Vector.get] using List.all_eq_true.mp all_ i (List.mem_finRange i)
      obtain ⟨p,h⟩ := Option.isSome_iff_exists.mp some_
      have at_ : ((ts.map checked).map (fun o=>o.getD 1)).get i=p := by simpa [Vector.get] using congrArg (fun o : Option (Perm (Fin n)) => o.getD 1) h
      rw [at_]; exact (checked_exact _ _).1 h x
    · simp
  · intro stores
    have every (i) : checked (ts.get i)=some (ps.get i) := (checked_exact _ _).2 (stores i)
    have check : (List.finRange (k+1)).all (fun j => ((ts.map checked).get j).isSome)=true := by
      apply List.all_eq_true.mpr
      intro j _
      simpa [Vector.get] using congrArg Option.isSome (every j)
    unfold decode; rw [if_pos check]
    apply congrArg some
    apply Vector.ext
    intro j h
    simpa [Vector.get] using congrArg (fun o : Option (Perm (Fin n)) => o.getD 1) (every ⟨j,h⟩)

def visit (ts : Images n k) (bits : Fin k → Bool) (x : Fin n) : Fin n :=
  (List.finRange k).foldl (fun y i => if bits i then (ts.get i.succ).get y else y) x

def TableTarget (ts : Images n k) : Prop :=
  (∀ i, Function.Bijective (ts.get i).get) ∧ ∃ bits, ∀ x,visit ts bits x=(ts.get 0).get x

private theorem visit_eq (ts : Images n k) (ps : Vector (Perm (Fin n)) (k+1)) (stored : Stores ts ps)
    (bits : Fin k → Bool) (x) : visit ts bits x = selected (fun i=>ps.get i.succ) bits x := by
  unfold visit selected
  rw [List.ofFn_eq_map]
  generalize List.finRange k = is
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons,List.map_cons,runList,mul_apply,ih]
    cases h : bits i <;> simp [h,stored i.succ x]

private def reject := TourSwitchWord.encode TourSwitchRegularization.no.board

private theorem rejected : (TourSwitchRawBranch.solve reject).isSome=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact TourSwitchRegularization.no_tour ((TourSwitchRawBranch.solve_encode _).1 hit).2

def tableWord (ts : Images n k) : Word :=
  match decode ts with
  | none => reject
  | some ps => word (fun i => ps.get i.succ) (ps.get 0)

theorem tables_iff (ts : Images n k) :
    (TourSwitchRawBranch.solve (tableWord ts)).isSome=true ↔ TableTarget ts := by
  cases h : decode ts with
  | some ps =>
    have stored := (decode_iff ts ps).1 h
    rw [tableWord,h,raw_iff]
    constructor
    · rintro ⟨bits,eq⟩
      refine ⟨fun i=>?_,bits,fun x => ?_⟩
      · have e : (ps.get i).toFun=(ts.get i).get := funext (stored i)
        exact e ▸ (ps.get i).bijective
      · rw [visit_eq ts ps stored,eq,stored]
    · rintro ⟨_,bits,found⟩
      exact ⟨bits,Equiv.ext (fun x => (visit_eq ts ps stored bits x).symm.trans
        ((found x).trans (stored 0 x).symm))⟩
  | none =>
    rw [tableWord,h,rejected]
    apply iff_of_false Bool.false_ne_true
    rintro ⟨valid,_⟩
    choose ps hp using (fun i => TourSwitchChart.checked_exists (ts.get i) (valid i))
    let all_ := Vector.ofFn ps
    have stored : Stores ts all_ := by
      intro i x
      simpa [all_,Vector.get] using (checked_exact _ _).1 (hp i) x
    have yes := (decode_iff ts all_).2 stored
    simp [h] at yes

theorem tables_regular (ts : Images n k) : (TourSwitchWord.decode (tableWord ts)).isSome=true := by
  cases h : decode ts with
  | some ps => rw [tableWord,h]; exact raw_regular _ _
  | none =>
    rw [tableWord,h]
    apply (TourSwitchWord.decode_iff _).mpr
    exact ⟨5,TourSwitchWord.encode_length _,by simpa [reject] using TourSwitchRegularization.no_regular⟩

theorem tables_size (ts : Images n k) : (tableWord ts).length ≤ (max 5 (4*(2*k+5)*n^2))^2 := by
  cases h : decode ts with
  | some ps => simpa [tableWord,h] using raw_size (fun i=>ps.get i.succ) (ps.get 0)
  | none =>
    rw [tableWord,h]
    exact Nat.pow_le_pow_left (le_max_left 5 _) 2

end PhysicalPnp.TourSwitchTarget
