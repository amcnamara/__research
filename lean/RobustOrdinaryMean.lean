import RobustMGGMean
import RobustEncoder
import FiveRowSignedReindexing

/-! An ordinary clause sampled uniformly from the two complete numbered prints. -/
namespace RobustLift.Positive.Native
open RobustLift
open FiveRow.Thermal (otherSections)

private theorem failed_count (c : FiveRow.Row α) (w : α → Bool) :
    c.loss w = if FiveRow.Thermal.trueCount c w=0 then 1 else 0 := by
  cases a : c.first.truth w <;> cases b : c.second.truth w <;> cases d : c.third.truth w <;>
    simp [FiveRow.Row.loss,FiveRow.miss,FiveRow.Thermal.trueCount,a,b,d]

private theorem failed_product (cs : List (FiveRow.Row α)) (w : α → Bool) :
    IndependentBlockSum.product (cs.map fun row => if FiveRow.Thermal.trueCount row w=0 then 2 else 1)
      = 2^(FiveRow.loss w cs) := by
  induction cs with
  | nil => rfl
  | cons row cs ih =>
    rw [List.map_cons,IndependentBlockSum.product,ih,FiveRow.loss,Nat.pow_add,failed_count]
    split <;> rfl

private theorem quartets_loss (rs : List Signed) (w : Raw) :
    FiveRow.loss w (orClauses rs) = total (fun r => (wrong w r).toNat) rs := by
  have eq := all_orbits (fun j => if j=0 then 2 else 1) w rs
  rw [failed_product] at eq
  change 2^_ = 2^_ * 1^_ at eq
  rw [Nat.one_pow, Nat.mul_one] at eq
  exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq eq))
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq eq.symm))

/-- One false four-corner source clause for each wrong underlying parity row. -/
theorem indexed_source_loss (F : Formula n) (c : Colors n) (w : Raw) :
    FiveRow.loss (fun j : Fin (width F c) => w (j.val+1)) (FiveRow.sourceRows (sourceAt F c)) = H F c w := by
  let cs := orClauses (rows F c)
  have roster : (List.finRange cs.length).map cs.get=cs := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  rw [FiveRow.sourceRows, ←FiveRow.Thermal.source_loss_sum]
  calc
    _ = IndependentBlockSum.sumOn (List.finRange cs.length) (fun i => (cs.get i).loss w) := by
      apply congrArg List.sum; apply List.map_congr_left
      intro i _
      rw [failed_count,failed_count,indexed_truth]
    _ = FiveRow.loss w cs := by rw [FiveRow.Thermal.source_loss_sum,roster]
    _ = H F c w := quartets_loss _ _

def markedAnchor (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (w : Raw) (root : Bool) :=
  FiveRow.Thermal.markedMass (2^256) d (sourceAt F c)
    (fun j : Fin (width F c) => w (j.val+1)) root

def markedAtom (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (w : Raw) :=
  markedAnchor F c d w false + markedAnchor F c d w true

def ordinaryMoment (F : Formula n) (c : Colors n) (d : FiveRow.Printer) :=
  total (fun xs => markedAtom F c d (unpack xs)) (cube (width F c))

theorem fixed_ordinary_atom (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (w : Raw) :
    let r := otherSections d
    let D := 2^256+r
    let s := (rows F c).length
    H F c w*numberedMass F c d w ≤ markedAtom F c d w ∧
    D*markedAtom F c d w ≤ (D*H F c w+(4*s)*r)*numberedMass F c d w := by
  have room : 2*2^256+otherSections d≤2^256*2^256 := by cases d <;> decide
  have givenAnchor (root : Bool) :
      H F c w*numberedAnchor F c d w root ≤ markedAnchor F c d w root ∧
      (2^256+otherSections d)*markedAnchor F c d w root ≤
        ((2^256+otherSections d)*H F c w+(4*(rows F c).length)*otherSections d)*numberedAnchor F c d w root := by
    have h := FiveRow.Thermal.numbered_private_mean (2^256) d (sourceAt F c)
      (fun j : Fin (width F c) => w (j.val+1)) root (by decide) room
    dsimp only at h
    rw [indexed_source_loss] at h
    change H F c w * numberedAnchor F c d w root ≤ markedAnchor F c d w root ∧
      (2^256+otherSections d)*markedAnchor F c d w root ≤
      ((2^256+otherSections d)*H F c w+(orClauses (rows F c)).length*otherSections d)*numberedAnchor F c d w root at h
    simpa only [orbit_length] using h
  obtain ⟨lf,uf⟩ := givenAnchor false
  obtain ⟨lt,ut⟩ := givenAnchor true
  simpa only [numberedMass,markedAtom,Nat.mul_add] using
    And.intro (Nat.add_le_add lf lt) (Nat.add_le_add uf ut)

theorem ordinary_moment_comparison (F : Formula n) (c : Colors n) (d : FiveRow.Printer) :
    let r := otherSections d
    let D := 2^256+r
    let s := (rows F c).length
    let mass := numberedMass F c d
    let z := total (fun xs => mass (unpack xs)) (cube (width F c))
    let p := weightedLoss F c mass
    let m := ordinaryMoment F c d
    p≤m ∧ D*m≤D*p+((4*s)*r)*z := by
  let s := (rows F c).length
  let r := otherSections d
  let D := 2^256+r
  let z := numberedMass F c d
  let xs := cube (width F c)
  have price (w : Raw) :
      D*markedAtom F c d w ≤ D*(z w*H F c w)+((4*s)*r)*z w := by
    have h := (fixed_ordinary_atom F c d w).2
    calc
      _ ≤ (D*H F c w+(4*s)*r)*z w := h
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  constructor
  · apply total_le; intro y _
    simpa only [Nat.mul_comm] using (fixed_ordinary_atom F c d (unpack y)).1
  · change D*total _ xs ≤ D*total _ xs+((4*s)*r)*total _ xs
    rw [←total_mul,←total_mul,←total_mul,←total_add]
    apply total_le; intro y _; exact price _

private theorem parity_scaled (n v g s h z p : Nat)
    (gates : 2*n+3*v≤g) (rows : 4240*g≤s)
    (upper : (1491*2^125)*p ≤ ((1491*h+6*n+8*v)*2^125+1491*s)*z) :
    2^21*p≤(2^21*h+s)*z := by
  let K := 1491*2^125
  let A := (1491*h+6*n+8*v)*2^125+1491*s
  have price : 2^21*A≤K*(2^21*h+s) := by dsimp [A,K]; omega
  apply Nat.le_of_mul_le_mul_left (c := K) _ (by decide)
  calc
    K*(2^21*p) = 2^21*(K*p) := by ac_rfl
    _ ≤ 2^21*(A*z) := Nat.mul_le_mul_left _ upper
    _ = (2^21*A)*z := by ac_rfl
    _ ≤ (K*(2^21*h+s))*z := Nat.mul_le_mul_right z price
    _ = _ := by ac_rfl

private theorem private_scaled (r s z p m : Nat) (small : r≤8191)
    (upper : (2^256+r)*m≤(2^256+r)*p+((4*s)*r)*z) :
    2^27*m≤2^27*p+s*z := by
  let D := 2^256+r
  have cap : 2^27*(4*r)≤D := by dsimp [D]; omega
  apply Nat.le_of_mul_le_mul_left (c := D) _ (by dsimp [D]; omega)
  calc
    D*(2^27*m) = 2^27*(D*m) := by ac_rfl
    _ ≤ 2^27*(D*p+((4*s)*r)*z) := Nat.mul_le_mul_left _ upper
    _ = D*(2^27*p)+(2^27*(4*r))*(s*z) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ D*(2^27*p)+D*(s*z) := Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _
    _ = _ := (Nat.mul_add _ _ _).symm

/-- The denominator is the length of the received ordinary-clause list times its
partition function. At the registered activity the excess above the supplied old
minimum, after the gate offset, is strictly smaller than 2⁻²⁷ per printed clause. -/
theorem numbered_ordinary_mean (radius : MGG.AFPSquaredRadius) (F : Formula n) (c : Colors n)
    (d : FiveRow.Printer) (x0 : Nat → Bool) (hn : 0<n) (minimum : ∀ x, oldLoss F x0≤oldLoss F x) :
    let h := 4*(gates F).length+2*oldLoss F x0
    let N := (FiveRow.numbered d (sourceAt F c)).length
    let z := total (fun xs => numberedMass F c d (unpack xs)) (cube (width F c))
    let m := ordinaryMoment F c d
    0<N ∧ 0<z ∧ h*z≤m ∧ 2^27*m<(2^27*h+N)*z := by
  let s := (rows F c).length
  let h := 4*(gates F).length+2*oldLoss F x0
  let z := total (fun xs => numberedMass F c d (unpack xs)) (cube (width F c))
  let p := weightedLoss F c (numberedMass F c d)
  let m := ordinaryMoment F c d
  let N := (FiveRow.numbered d (sourceAt F c)).length
  obtain ⟨sp,zp,plow,ptop,_⟩ := numbered_interval_of_afp radius F c d x0 hn minimum
  obtain ⟨eg,es,_⟩ := numbered_interval_sizes F c x0 minimum
  obtain ⟨mlow,mtop⟩ := ordinary_moment_comparison F c d
  have raw : 2^21*p≤(2^21*h+s)*z := parity_scaled _ _ _ _ _ _ _ eg es ptop
  have privateCost : 2^27*m≤2^27*p+s*z :=
    private_scaled _ _ _ _ _ (by cases d <;> decide) mtop
  have more : 65*s<N := by
    change 65*(rows F c).length < (FiveRow.numbered d (sourceAt F c)).length
    rw [FiveRow.numbered,List.length_map,FiveRow.printed_length,orbit_length]
    cases d <;> simp only [ite_true,ite_false,reduceCtorEq] <;> omega
  refine ⟨by omega,zp,Nat.le_trans plow mlow,?_⟩
  calc
    2^27*m ≤ 2^27*p+s*z := privateCost
    _ = 64*(2^21*p)+s*z := by ac_rfl
    _ ≤ 64*((2^21*h+s)*z)+s*z := Nat.add_le_add_right (Nat.mul_le_mul_left 64 raw) _
    _ = (2^27*h+65*s)*z := by
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_add]
      simp only [Nat.mul_assoc]; omega
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left more _) zp

theorem minimum_of_numbered_clauses (radius : MGG.AFPSquaredRadius) (F : Formula n)
    (c : Colors n) (d : FiveRow.Printer) (x0 : Nat → Bool) (minimum : ∀ x, oldLoss F x0≤oldLoss F x) :
    let h := 4*(gates F).length+2*oldLoss F x0
    let cs := FiveRow.numbered d (sourceAt F c)
    (∀ w, h≤FiveRow.loss w cs) ∧ (∃ w, FiveRow.loss w cs=h) := by
  constructor
  · intro w
    let x := fun j : Fin (width F c) => w (j.val+1)
    let root := w ((width F c)+1)
    have physical := (FiveRow.numberedPointwiseMinimum d (sourceAt F c) x root).1 w
      (show FiveRow.fixed w x root from ⟨fun _ => rfl,rfl⟩)
    rw [indexed_source_loss] at physical
    have decodes := decoder_additive (MGG.gap_of_afp radius) F c w
    have optimal := minimum (dec F c w)
    exact Nat.le_trans (by omega) physical
  · let raw := enc F c x0 false
    let x := fun j : Fin (width F c) => raw (j.val+1)
    refine ⟨FiveRow.optimalWord d (sourceAt F c) x false,?_⟩
    have attained := (FiveRow.numberedPointwiseMinimum d (sourceAt F c) x false).2.2
    exact attained.trans ((indexed_source_loss F c raw).trans (encoder_attains F c x0 false))

private theorem has_minimum (cost : α → Nat) (seed : α) : ∃ a, ∀ b, cost a≤cost b := by
  classical
  have descend (k : Nat) : ∀ a, cost a=k → ∃ c, ∀ b, cost c≤cost b := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a hk
      by_cases best : ∀ b, cost a≤cost b
      · exact ⟨a,best⟩
      · have lower : ∃ b, cost b<k := by
          apply Classical.byContradiction
          intro none
          exact best (fun b => by
            have := show ¬cost b<k from fun lt => none ⟨b,lt⟩
            omega)
        obtain ⟨b,lt⟩ := lower
        exact ih (cost b) lt b rfl
  exact descend (cost seed) seed rfl

/-- The caller needs only the minimum total cost of its numbered ordinary clauses. -/
theorem ordinary_mean_from_printed_minimum (radius : MGG.AFPSquaredRadius) (F : Formula n)
    (c : Colors n) (d : FiveRow.Printer) (hn : 0<n) (v : Nat)
    (best : (∀ w, v≤FiveRow.loss w (FiveRow.numbered d (sourceAt F c))) ∧
      ∃ w, FiveRow.loss w (FiveRow.numbered d (sourceAt F c))=v) :
    let N := (FiveRow.numbered d (sourceAt F c)).length
    let z := total (fun xs => numberedMass F c d (unpack xs)) (cube (width F c))
    let m := ordinaryMoment F c d
    0<N ∧ 0<z ∧ v*z≤m ∧ 2^27*m<(2^27*v+N)*z := by
  obtain ⟨x,minimal⟩ := has_minimum (oldLoss F) (fun _ => false)
  obtain ⟨lower,w,hit⟩ := minimum_of_numbered_clauses radius F c d x minimal
  obtain ⟨w',hit'⟩ := best.2
  have a := lower w'
  have b := best.1 w
  have same : v=4*(gates F).length+2*oldLoss F x := by omega
  rw [same]
  exact numbered_ordinary_mean radius F c d x hn minimal

def receivedAnchor (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (r : FiveRow.SignedRename)
    (ds : List (FiveRow.Row Nat)) (raw : Raw) (root mark : Bool) :=
  let count := (orClauses (rows F c)).length
  IndependentBlockSum.sumOn (IndependentBlockSum.tuples (fun _ => FiveRow.Thermal.sections d)
    (List.finRange count)) fun v =>
      let x := FiveRow.Thermal.numberedWord (fun j : Fin (width F c) => raw (j.val+1)) root
        (FiveRow.Thermal.readTuple (s := count) v)
      let y := r.push x
      FiveRow.Thermal.rowsWeight 1 (2^256) y ds * (if mark then FiveRow.loss y ds else 1)

def receivedSum (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (r : FiveRow.SignedRename)
    (ds : List (FiveRow.Row Nat)) (mark : Bool) :=
  total (fun xs => receivedAnchor F c d r ds (unpack xs) false mark +
    receivedAnchor F c d r ds (unpack xs) true mark) (cube (width F c))

theorem received_sums_eq (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (r : FiveRow.SignedRename)
    (ds : List (FiveRow.Row Nat)) (layout : r.reprints (FiveRow.numbered d (sourceAt F c)) ds) :
    receivedSum F c d r ds false =
        total (fun xs => numberedMass F c d (unpack xs)) (cube (width F c)) ∧
      receivedSum F c d r ds true=ordinaryMoment F c d := by
  have atoms (w : Raw) (root : Bool) :
      receivedAnchor F c d r ds w root false=numberedAnchor F c d w root ∧
      receivedAnchor F c d r ds w root true=markedAnchor F c d w root := by
    let s := (orClauses (rows F c)).length
    let labels := IndependentBlockSum.tuples (fun _ => FiveRow.Thermal.sections d) (List.finRange s)
    let word := fun (v : List (FiveRow.Aux d → Bool)) => FiveRow.Thermal.numberedWord (fun j : Fin (width F c) => w (j.val+1))
      root (FiveRow.Thermal.readTuple (s := s) v)
    have eq := r.marked_sums layout 1 (2^256) labels word
    simpa only [receivedAnchor, Bool.false_eq_true, if_false, if_true, Nat.mul_one]
      using eq
  constructor <;> apply total_congr <;> intro x _
  · exact congr (congrArg Nat.add (atoms (unpack x) false).1) (atoms (unpack x) true).1
  · exact congr (congrArg Nat.add (atoms (unpack x) false).2) (atoms (unpack x) true).2

/-- The numerator uses the failed clauses of each received word and the denominator
uses its Gibbs mass and the actual received list length. The minimum is specified
entirely on that same list, even after independent literal orders and gauge changes. -/
theorem received_ordinary_mean (radius : MGG.AFPSquaredRadius) (F : Formula n) (c : Colors n)
    (d : FiveRow.Printer) (r : FiveRow.SignedRename) (ds : List (FiveRow.Row Nat))
    (layout : r.reprints (FiveRow.numbered d (sourceAt F c)) ds) (hn : 0<n) (v : Nat)
    (minimum : (∀ w, v≤FiveRow.loss w ds) ∧ ∃ w, FiveRow.loss w ds=v) :
    let z := receivedSum F c d r ds false
    let m := receivedSum F c d r ds true
    0<ds.length ∧ 0<z ∧ v*z≤m ∧ 2^27*m<(2^27*v+ds.length)*z := by
  have truth : ∀ i, r.push (fun _ => false) (r.name i)=(false ^^ r.flip i) := by
    intro i; simp [FiveRow.SignedRename.push,r.inverse_name]
  have len := (r.loss_eq _ _ layout truth).2
  have eq := received_sums_eq F c d r ds layout
  dsimp only
  rw [eq.1,eq.2,len]
  exact ordinary_mean_from_printed_minimum radius F c d hn v ((r.minimum_iff layout v).mp minimum)

end RobustLift.Positive.Native
