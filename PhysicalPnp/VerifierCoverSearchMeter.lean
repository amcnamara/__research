import PhysicalPnp.VerifierCoverSearchWork
import PhysicalPnp.VerifierCoverRelax
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! Couple the branch search to the measured minimum-cut computation.
A query materializes its table and performs its flow once. A visited node
also reserves room for the cost comparisons and for following nested pins
during a query. The unit is a numbered operation on bounded integers. -/
namespace PhysicalPnp.VerifierCoverSearch

open VerifierCoverRelax
open ClauseEnergyPolynomial (Meter)
open private empty carry both same choose asBits from PhysicalPnp.VerifierCoverSearch

abbrev Query (n : ℕ) := Pins n → Meter (Option (Half n))

def cutQuery (E : Edges n) (p : Pins n) : Meter (Option (Half n)) :=
  let r := VerifierCoverRelax.report E p
  ⟨r.assignment.map SignedCutFlow.read,r.work⟩

theorem query_value (E : Edges n) (p : Pins n) : (cutQuery E p).value=solve E p := rfl

/-- A pin lookup encounters at most one override per visited vertex.
Allow a full pass over these chains for the query snapshot, five sums of
at most n labels for the comparisons and construction of the pin list. -/
def nodeReserve (n : ℕ) := 12*(n+1)^2

private def meterWalk (Q : Query n) (B : ℕ) :
    List (Fin n) → Pins n → Option (Half n) → Meter (Option (Fin n→Bool))
  | _,_,none => ⟨none,nodeReserve n⟩
  | [],_,some u => ⟨if cost u≤B then some (asBits u) else none,nodeReserve n⟩
  | i::is,p,some u =>
    if cost u≤B then
      let lo := Q (pin p i false)
      let hi := Q (pin p i true)
      let charge := lo.work+hi.work+nodeReserve n
      if same u lo.value then
        let l := meterWalk Q B is (pin p i false) lo.value
        ⟨l.value,l.work+charge⟩
      else if same u hi.value then
        let r := meterWalk Q B is (pin p i true) hi.value
        ⟨r.value,r.work+charge⟩
      else
        let l := meterWalk Q B is (pin p i false) lo.value
        let r := meterWalk Q B is (pin p i true) hi.value
        ⟨l.value.orElse (fun _=>r.value),l.work+r.work+charge⟩
    else ⟨none,nodeReserve n⟩

private theorem meterWalk_value (Q : Query n) (B : ℕ) (is : List (Fin n)) (p : Pins n) (o : Option (Half n)) :
    (meterWalk Q B is p o).value=(walk (fun m=>(Q m).value) B is p o).answer := by
  induction is generalizing p o with
  | nil => cases o with
           | none => rfl
           | some u => by_cases fit : cost u≤B <;> simp [meterWalk,walk,fit,empty]
  | cons i is ih =>
    cases o with
    | none => rfl
    | some u =>
      by_cases fit : cost u≤B
      · cases l : same u (Q (pin p i false)).value <;> cases r : same u (Q (pin p i true)).value <;>
          simp [meterWalk,walk,choose,carry,both,fit,l,r,ih]
      · simp [meterWalk,walk,fit,empty]

private theorem meterWalk_work (Q : Query n) (W : ℕ) (bounded : ∀p,(Q p).work≤W)
    (B : ℕ) (is : List (Fin n)) (p : Pins n) (o : Option (Half n)) :
    (meterWalk Q B is p o).work≤(walk (fun m=>(Q m).value) B is p o).probes*(W+nodeReserve n)+nodeReserve n := by
  induction is generalizing p o with
  | nil => cases o with
           | none => simp [meterWalk,walk,empty]
           | some u => by_cases fit : cost u≤B <;> simp [meterWalk,walk,fit,empty]
  | cons i is ih =>
    cases o with
    | none => simp [meterWalk,walk,empty]
    | some u =>
      by_cases fit : cost u≤B
      · have low := ih (pin p i false) (Q (pin p i false)).value
        have high := ih (pin p i true) (Q (pin p i true)).value
        have priceL := bounded (pin p i false)
        have priceR := bounded (pin p i true)
        cases l : same u (Q (pin p i false)).value <;> cases r : same u (Q (pin p i true)).value <;>
          simp only [meterWalk,walk,choose,fit,l,r,↓reduceIte,Bool.false_eq_true,carry,both,Nat.add_mul] <;> omega
      · simp [meterWalk,walk,fit,empty]

def measured (Q : Query n) (B : ℕ) : Meter (Option (Fin n→Bool)) :=
  let p : Pins n := fun _=>none
  let first := Q p
  let out := meterWalk Q B (List.finRange n) p first.value
  ⟨out.value,out.work+first.work⟩

theorem measured_value (Q : Query n) (B : ℕ) :
    (measured Q B).value=(run (fun p=>(Q p).value) B).answer := meterWalk_value ..

theorem measured_work (Q : Query n) (B W : ℕ) (bounded : ∀p,(Q p).work≤W) :
    (measured Q B).work≤(run (fun p=>(Q p).value) B).probes*(W+nodeReserve n) := by
  let p : Pins n := fun _=>none
  have bound := meterWalk_work Q W bounded B (List.finRange n) p (Q p).value
  have first := bounded p
  simp only [measured,run,Nat.add_mul,Nat.one_mul]
  dsimp only [p] at bound first
  omega

end PhysicalPnp.VerifierCoverSearch
