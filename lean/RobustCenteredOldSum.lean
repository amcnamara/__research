import RobustClauseRoster

/-! Eliminate exactly the printed private wires before applying the original minimum. -/
namespace RobustLift.Positive
open RobustLift
set_option exponentiation.threshold 512
set_option maxRecDepth 16384
open IndependentBlockSum (product)

def privateRead (i : Fin n) (c : Clause) (w : WireValues n) : ClausePrivate :=
  (if c.1.negative then false else w (.negated i 0),
   if c.2.1.negative then false else w (.negated i 1),
   if c.2.2.negative then false else w (.negated i 2),w (.both i))

def clauseAtom (i : Fin n) (c : Clause) (x : Nat → Bool) (p q : Nat) (w : WireValues n) :=
  homogeneous p q (clauseGateCount c) (optionLoss c x (privateRead i c w))

private theorem read_cost (F : Formula n) (i : Fin n) (w : WireValues n) (root : w .zero=false) :
    total (fun j => gateLoss (atGate F (i,j)) w) (nodes (F i))=
      optionLoss (F i) (fun s => w (.input s)) (privateRead i (F i) w) := by
  rw [program_cost F i w root]
  cases a : (F i).1.negative <;> cases b : (F i).2.1.negative <;> cases c : (F i).2.2.negative <;>
    simp [optionLoss,privateRead,privateLoss,localCost,a,b,c]

private theorem local_atom (i : Fin n) (c : Clause) (x : Nat → Bool) (p q : Nat) :
    DependsOn (privateKeys i c) (clauseAtom i c x p q) := by
  intro u v agree
  have first (h : c.1.negative=false) := agree (.negated i 0) (by simp [privateKeys,h])
  have second (h : c.2.1.negative=false) := agree (.negated i 1) (by simp [privateKeys,h])
  have third (h : c.2.2.negative=false) := agree (.negated i 2) (by simp [privateKeys,h])
  have carry := agree (.both i) (by simp [privateKeys])
  cases a : c.1.negative <;> cases b : c.2.1.negative <;> cases d : c.2.2.negative <;>
    simp [clauseAtom,privateRead,a,b,d,first,second,third,carry]

private theorem private_sum (i : Fin n) (c : Clause) (f : ClausePrivate → Nat) :
    namedSum (privateKeys i c) (fun _ => false) (fun w => f (privateRead i c w))=
      total f (options c) := by
  cases a : c.1.negative <;> cases b : c.2.1.negative <;> cases d : c.2.2.negative <;>
    simp [namedSum,false_overlay,privateKeys,privateRead,options,privateWords,a,b,d,cube,lookupTable,total]

private theorem centered_gate_atoms (F : Formula n) (a b : Nat) (w : WireValues n) (root : w .zero=false) :
    gateFactors F a b w=listProd (List.finRange n) (fun i => clauseAtom i (F i)
      (fun s => w (.input s)) (gatePolynomial a b true) (gatePolynomial a b false) w) := by
  let p := gatePolynomial a b true
  let q := gatePolynomial a b false
  let err := fun g => gateLoss (atGate F g) w
  let e := fun i => optionLoss (F i) (fun s => w (.input s)) (privateRead i (F i) w)
  have flag : ∀ h : Bool, gatePolynomial a b h=homogeneous p q 1 h.toNat := by
    intro h; cases h <;> simp [homogeneous,p,q]
  have single (g : GateID n) (_ : g ∈ gates F) : err g≤1 := by
    exact (by decide : ∀ h : Bool,h.toNat≤1) _
  have eq : gateFactors F a b w=product ((gates F).map (fun g => homogeneous p q 1 (err g))) := by
    apply congrArg product; apply List.map_congr_left; intro g _
    simpa only [relative,root,Bool.xor_false,err,gateLoss] using
      flag (gateError (w (atGate F g).x) (w (atGate F g).y) (w (atGate F g).z) (atGate F g).inverted)
  have totalErr : total err (gates F)=total e (List.finRange n) := by
    rw [gates,total_flatMap]
    apply total_congr; intro i _
    rw [total_map]
    exact read_cost F i w root
  have cap (i : Fin n) (_ : i ∈ List.finRange n) : e i≤clauseGateCount (F i) := by
    rw [show e i=total (fun j => gateLoss (atGate F (i,j)) w) (nodes (F i)) from (read_cost F i w root).symm]
    have le := total_le (nodes (F i)) (fun j => gateLoss (atGate F (i,j)) w) (fun _ => 1)
      (fun j _ => (by decide : ∀ h : Bool,h.toNat≤1) _)
    simpa only [total_const,Nat.one_mul,node_count] using le
  rw [eq,homogeneous_product p q 1 _ _ single,Nat.one_mul,totalErr,←printed_gate_total]
  exact (listProd_hom (List.finRange n) p q _ e cap).symm

private theorem sum_auxiliary (F : Formula n) (a b : Nat) (u : WireValues n) :
    namedSum (auxiliaryKeys F) u (fun w => if w .zero then 0 else gateFactors F a b w)=
      if u .zero then 0 else listProd (List.finRange n) (fun i =>
        clauseMass (F i) (fun s => u (.input s)) (gatePolynomial a b true) (gatePolynomial a b false)) := by
  let ks := auxiliaryKeys F
  let x := fun s => u (.input s)
  let p := gatePolynomial a b true
  let q := gatePolynomial a b false
  have root (bs : List Bool) : overlay u ks bs .zero=u .zero := by
    simp [ks,overlay,(aux_separate F 0).1]
  have orig (bs : List Bool) : (fun s => overlay u ks bs (.input s))=x := by
    funext s; simp [ks,x,overlay,(aux_separate F s).2]
  cases h : u .zero with
  | true =>
    simp only [ite_true]
    change total (fun bs => if overlay u ks bs .zero then 0 else _) _=0
    simp only [root,h,ite_true,total_const,Nat.zero_mul]
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    calc
      _ = namedSum ks u (fun w => listProd (List.finRange n) (fun i => clauseAtom i (F i) x p q w)) := by
        apply total_congr; intro bs _
        have zero := (root bs).trans h
        change (if overlay u ks bs .zero then 0 else gateFactors F a b (overlay u ks bs))=_
        rw [zero]
        simp only [Bool.false_eq_true,ite_false]
        rw [centered_gate_atoms F a b _ zero,orig]
      _ = listProd (List.finRange n) (fun i => namedSum (privateKeys i (F i))
            (fun _ => false) (clauseAtom i (F i) x p q)) :=
        named_product _ _ _ u (private_disjoint F) (fun i _ => local_atom i (F i) x p q)
      _ = _ := by
        apply congrArg IndependentBlockSum.product
        apply List.map_congr_left; intro i _
        exact private_sum i (F i) (fun v => homogeneous p q (clauseGateCount (F i)) (optionLoss (F i) x v))

private theorem read_input_names (sites : List Nat) (bs : List Bool) (s : Nat) :
    lookupTable false (sites.map (@Wire.input n)) bs (.input s)=lookupTable false sites bs s := by
  induction sites generalizing bs with
  | nil => cases bs <;> rfl
  | cons k ks ih =>
    cases bs with
    | nil => rfl
    | cons b bs => by_cases eq : s=k <;> simp [lookupTable,eq,ih]

private theorem sum_source (F : Formula n) (sites : List Nat) (f : (Nat → Bool) → Nat) :
    namedSum (sourceKeys F sites) (fun _ => false) (fun u => if u .zero then 0 else f (fun s => u (.input s)))=
      total (fun bs => f (lookupTable false sites bs)) (cube sites.length) := by
  simp [namedSum,false_overlay,sourceKeys,cube,total_append,total_map,lookupTable,read_input_names,total_const]

/-- The two actual centered partition sums count every shared original bit once
and sum only the private wires that the printed program uses. -/
theorem centered_factored (F : Formula n) (x0 : Nat → Bool) (d : FiveRow.Printer) (warm : Bool) (hn : 0<n) :
    let a := Native.bad (Native.activityTable d)
    let b := Native.good (Native.activityTable d)
    centeredSum F (if warm then 2*a else a) b=factoredSum F (minRoster F x0 (freeNames F x0)) d warm := by
  let sites := minRoster F x0 (freeNames F x0)
  let a := if warm then 2*Native.bad (Native.activityTable d) else Native.bad (Native.activityTable d)
  let b := Native.good (Native.activityTable d)
  let f := fun w : WireValues n => if w .zero then 0 else gateFactors F a b w
  obtain ⟨nodup,same⟩ := complete_roster F x0 hn
  change centeredSum F a b=factoredSum F sites d warm
  calc
    _ = namedSum (wires F) (fun _ => false) f := by
      simp only [namedSum,false_overlay,centeredSum,wireWords,readWires,f]
    _ = namedSum (sourceKeys F sites++auxiliaryKeys F) (fun _ => false) f :=
      reorder_named _ _ (wires_nodup F) nodup same _ _
    _ = namedSum (sourceKeys F sites) (fun _ => false) (fun u => namedSum (auxiliaryKeys F) u f) :=
      append_named _ _ _ _ (source_aux_disjoint F sites)
    _ = namedSum (sourceKeys F sites) (fun _ => false)
          (fun u => if u .zero then 0 else oldWordMass F (fun s => u (.input s)) d warm) := by
      apply total_congr; intro bs _; exact sum_auxiliary F a b _
    _ = _ := sum_source F sites (fun x => oldWordMass F x d warm)

private theorem transport_bound (warm cold factoredWarm factoredCold scale step cost overhead : Nat)
    (hw : warm=factoredWarm) (hc : cold=factoredCold)
    (h : scale*factoredWarm^249≤((step*factoredCold)^249*cost)*overhead) :
    scale*warm^249≤((step*cold)^249*cost)*overhead := by rw [hw,hc]; exact h

private theorem cold_value (F : Formula n) (a b t : Nat)
    (h : centeredSum F (if false then 2*a else a) b=t) : centeredSum F a b=t := h

private theorem warm_value (F : Formula n) (a b t : Nat)
    (h : centeredSum F (if true then 2*a else a) b=t) : centeredSum F (2*a) b=t := h

/-- The actual numbered logical wire sum meets the minimizing-subcube budget for
every minimizing assignment of a nonempty signed source. -/
theorem centered_minimum_bound (F : Formula n) (x0 : Nat → Bool) (d : FiveRow.Printer)
    (hn : 0<n) (minimum : ∀ x, oldLoss F x0≤oldLoss F x) :
    let v := oldLoss F x0
    let g := (gates F).length
    let a := Native.bad (Native.activityTable d)
    let b := Native.good (Native.activityTable d)
    pressureScale^(1495*n)*(centeredSum F (2*a) b)^249≤
      ((2^(4*g+2*v)*centeredSum F a b)^249*(2^(n-v)*5^v))*(pressureScale+1)^(1495*n) := by
  let a := Native.bad (Native.activityTable d)
  let b := Native.good (Native.activityTable d)
  let sites := minRoster F x0 (freeNames F x0)
  let v := oldLoss F x0
  let g := (gates F).length
  exact transport_bound (centeredSum F (2*a) b) (centeredSum F a b)
    (factoredSum F sites d true) (factoredSum F sites d false)
    (pressureScale^(1495*n)) (2^(4*g+2*v)) (2^(n-v)*5^v) ((pressureScale+1)^(1495*n))
    (warm_value F a b _ (centered_factored F x0 d true hn))
    (cold_value F a b _ (centered_factored F x0 d false hn))
    (factored_minimum_bound F x0 d minimum (freeNames F x0))

/-- The physical thermal mean bound with the minimizing-subcube hypothesis discharged. -/
theorem numbered_mean_of_original_minimum (gap : MGGGap) (F : Formula n) (c : Colors n)
    (d : FiveRow.Printer) (x0 : Nat → Bool) (hn : 0<n) (minimum : ∀ x, oldLoss F x0≤oldLoss F x) :
    let v := oldLoss F x0
    let h := 4*(gates F).length+2*v
    let mass := Native.numberedMass F c d
    (1491*2^125)*Native.weightedLoss F c mass ≤
      ((1491*h+6*n+8*v)*2^125+(cleanRows F c).length*1491)*
        total (fun xs => mass (unpack xs)) (cube (width F c)) :=
  numbered_mean_of_original_budget gap F c d _ hn (budget_sizes F x0).1
    (centered_minimum_bound F x0 d hn minimum)

end RobustLift.Positive
