import PhysicalPnp.TourSwitchChartDecision
import PhysicalPnp.TourSwitchThreeRegular
import PhysicalPnp.TourSwitchRawBranch
import PhysicalPnp.TourSwitchSATEmit

/-! Test a layer presentation inferred solely from the raw adjacency bits.
A recognized ring returns an original-label tour or a certified negative.
Other inputs go to the complete switch search. -/
namespace PhysicalPnp.TourSwitchRawChart

open TourSwitchParse (Matrix Regular Perm Cover Board matrix parse)
open TourSwitchWord (side encode)
open TourSwitchChart (Chart Size Raw)
open TourSwitchThree (Local Vertex)
open TourSwitchRawBranch (Hamiltonian destinations)
open TourSwitchMerge (Table)

def depth (bits : Word) := side bits.length / 3 - 1

def recognize (m : ℕ) (bits : Word) : Option (Chart m) := do
  let B ← parse (Size m) bits
  let data := bits.toArray
  TourSwitchChart.discover m B (TourSwitchParse.bytes (Size m) data) 0

theorem recognized {bits : Word} {c : Chart m} (hit : recognize m bits=some c) :
    bits.length=Size m*Size m ∧ Regular (matrix (Size m) bits) ∧
      TourSwitchChart.Exact (matrix (Size m) bits) c := by
  obtain ⟨B,parsed,found⟩ := Option.bind_eq_some.mp hit
  have shape := (TourSwitchParse.parse_isSome _ _).1 (Option.isSome_iff_exists.mpr ⟨B,parsed⟩)
  exact ⟨shape.1,shape.2,(TourSwitchChart.discover_sound B _ _ found).2⟩

theorem presented {A : Matrix (Size m)} {e : Raw m ≃ Vertex m} {f : Fin (m+1) → Local}
    (hm : 0<m) (presentation : TourSwitchPresentation.Presents A e f) :
    ∃ c, recognize m (encode A)=some c := by
  have regular := TourSwitchPresentation.regular hm presentation
  have valid := (TourSwitchParse.parse_isSome (Size m) (encode A)).2 (by simpa using regular)
  obtain ⟨B,parsed⟩ := Option.isSome_iff_exists.mp valid
  have model := TourSwitchParse.parse_spec _ _ B parsed
  rw [TourSwitchWord.matrix_encode] at model
  obtain ⟨bij,h,entries⟩ := TourSwitchPresentation.recover_addresses model e f presentation (0 : Raw m)
  obtain ⟨c,found,_,_⟩ := TourSwitchChart.discover_complete B A 0 bij h entries
  have raw : TourSwitchParse.bytes (Size m) (encode A).toArray = A := TourSwitchWord.matrix_encode A
  exact ⟨c,by simpa [recognize,parsed,raw] using found⟩

@[simp] theorem depth_encoded (A : Matrix (Size m)) : depth (encode A)=m := by
  simp [depth,Size]

/-- The outer option records whether the chart passed every adjacency test. -/
def attempt (m : ℕ) (bits : Word) : Option (Option (Table (Size m))) :=
  (recognize m bits).map (fun c => (TourSwitchChartDecision.solve c).value)

def probe (bits : Word) : Option (Option (List ℕ)) :=
  (attempt (depth bits) bits).map (Option.map destinations)

def solve (bits : Word) : Option (List ℕ) :=
  match probe bits with
  | some answer => answer
  | none => TourSwitchRawBranch.solve bits

theorem probe_recognizes {A : Matrix (Size m)} {e : Raw m ≃ Vertex m} {f : Fin (m+1) → Local}
    (hm : 0<m) (presentation : TourSwitchPresentation.Presents A e f) :
    (probe (encode A)).isSome=true := by
  obtain ⟨c,hit⟩ := presented hm presentation
  unfold probe
  rw [depth_encoded (m := m) A]
  simp [attempt,hit]

theorem probe_result {bits : Word} {ans : Option (List ℕ)} (hit : probe bits=some ans) :
    ans.isSome=(TourSwitchRawBranch.solve bits).isSome := by
  obtain ⟨result,found,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨c,checked,rfl⟩ := Option.map_eq_some'.mp found
  obtain ⟨len,regular,ok⟩ := recognized checked
  have inferred : side bits.length=Size (depth bits) := len ▸ TourSwitchWord.side_square _
  have reference : (TourSwitchRawBranch.solve bits).isSome=true ↔ Hamiltonian (matrix (Size (depth bits)) bits) := by
    rw [TourSwitchRawBranch.solve_isSome, TourSwitchRawBranch.typed, inferred, TourSwitchRawBranch.atSize_complete]
    exact ⟨fun h => h.2.2,fun yes => ⟨len,regular,yes⟩⟩
  have mapped (v : Option (Table (Size (depth bits)))) : (v.map destinations).isSome=v.isSome := by
    cases v <;> rfl
  change ((TourSwitchChartDecision.solve c).value.map destinations).isSome=_
  rw [mapped]
  exact Bool.eq_iff_iff.mpr ((TourSwitchChartDecision.solve_complete ok).trans reference.symm)

theorem solve_complete (bits : Word) : (solve bits).isSome=true ↔
    ∃ n, bits.length=n*n ∧ Regular (matrix n bits) ∧ Hamiltonian (matrix n bits) := by
  rw [←TourSwitchRawBranch.solve_complete]
  cases hit : probe bits with
  | none => simp [solve,hit]
  | some ans => simp [solve,hit,probe_result hit]

def PublicWitness (bits : Word) (out : List ℕ) : Prop :=
  ∃ n, bits.length=n*n ∧ ∃ p : Perm n, out=List.ofFn (fun i => (p i).val) ∧
    Cover (matrix n bits) p ∧ p.IsCycleOn Set.univ

theorem solve_sound {bits : Word} {out : List ℕ} (hit : solve bits=some out) : PublicWitness bits out := by
  cases fast : probe bits with
  | none =>
    have reported : TourSwitchRawBranch.solve bits=some out := by simpa [solve,fast] using hit
    obtain ⟨p,values,ok,cycle⟩ := TourSwitchRawBranch.output_spec _ _ reported
    have yes := (TourSwitchRawBranch.solve_complete bits).1 (Option.isSome_iff_exists.mpr ⟨_,reported⟩)
    obtain ⟨n,len,_⟩ := yes
    have inferred : side bits.length=n := len ▸ TourSwitchWord.side_square n
    exact ⟨_,by rwa [inferred],_,values,ok,cycle⟩
  | some a =>
    have eq : a = some out := by simpa [solve,fast] using hit
    subst a
    obtain ⟨result,found,eq⟩ := Option.map_eq_some'.mp fast
    obtain ⟨w,h,values⟩ := Option.map_eq_some'.mp eq
    obtain ⟨c,checked,rfl⟩ := Option.map_eq_some'.mp found
    obtain ⟨len,_,ok⟩ := recognized checked
    obtain ⟨p,stored,legal,cycle⟩ := TourSwitchChartDecision.solve_sound ok h
    exact ⟨_,len,p,values.symm.trans (congrArg List.ofFn (funext fun i => congrArg Fin.val (stored i))),legal,cycle⟩

theorem attempt_writes_sat {bits : Word} {w : Table (Size m)} (hit : attempt m bits=some (some w)) :
    let A := matrix (Size m) bits
    BinarySATVerifier.accepts (TourSwitchSAT.file A) (TourSwitchSAT.write (TourSwitchSAT.file A) w 0).value=true := by
  obtain ⟨c,checked,found⟩ := Option.map_eq_some'.mp hit
  obtain ⟨p,stored,legal,cycle⟩ := TourSwitchChartDecision.solve_sound (recognized checked).2.2 found
  exact TourSwitchSAT.write_accepts _ w p 0 stored cycle legal

end PhysicalPnp.TourSwitchRawChart
