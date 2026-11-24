import PhysicalPnp.ClauseFrontierForestSearch

/-! Each attempted parent is tested on every remaining clause. This eager
variant gives the same first acceptable parent as the short-circuit reader.
A counted intersection uses one Gaussian fit. -/
namespace PhysicalPnp.ClauseFrontierForest.Work

open Std.Sat (CNF)
open ClauseLocalAffine (Equation)
open ClauseFrontierFlatCount (failureCount failureReport failureBound)

abbrev Row (n : ℕ) := CNF.Clause (Fin n)

structure Job (α : Type*) where
  value : α
  fits : ℕ
  work : ℕ

private def batch (f : α→Job β) : List α→Job (List β)
  | [] => ⟨[],0,1⟩
  | a::xs =>
    let v := f a
    let tail := batch f xs
    ⟨v.value::tail.value,v.fits+tail.fits,v.work+tail.work+3⟩

private theorem batch_value (f : α→Job β) (xs : List α) : (batch f xs).value=xs.map (fun a=>(f a).value) := by
  induction xs with | nil => rfl | cons a xs ih => simp [batch,ih]

private theorem batch_bound (f : α→Job β) (xs : List α) (K C : ℕ)
    (cap : ∀a∈xs,(f a).fits≤K ∧ (f a).work≤C) :
    (batch f xs).fits≤xs.length*K ∧ (batch f xs).work≤1+xs.length*(C+3) := by
  induction xs with
  | nil => simp [batch]
  | cons a xs ih =>
    obtain ⟨hf,hw⟩ := cap a List.mem_cons_self
    obtain ⟨tf,tw⟩ := ih (fun b hb=>cap b (List.mem_cons_of_mem _ hb))
    simp only [batch,List.length_cons,Nat.succ_mul]
    omega

/-- Maximum work of one query on at most k failed clauses of width w.
Repeated clause or literal occurrences are charged separately. -/
def queryCost (n e w k : ℕ) := failureBound n e k (k*w)

private theorem fail_mono (n : ℕ) {e E c C a A : ℕ} (eqs : e≤E) (rows : c≤C) (lits : a≤A) :
    failureBound n e c a≤failureBound n E C A := by
  unfold failureBound ClauseFrontierFlatCount.Rank.bound ClauseLocalAffineWork.pivotBound
  gcongr

private theorem query_work (es : List (Equation n)) (cs : List (Row n)) (w k : ℕ)
    (count : cs.length≤k) (width : ∀c∈cs,c.length≤w) : (failureReport es cs).work≤queryCost n es.length w k := by
  have size : (cs.map List.length).sum≤cs.length*w := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have ht := ih (by simp_all; omega) (fun d hd=>width d (List.mem_cons_of_mem _ hd))
      have hc := width c List.mem_cons_self
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact (ClauseFrontierFlatCount.failure_report es cs).2.2.trans
    (fail_mono n le_rfl count (size.trans (Nat.mul_le_mul_right _ count)))

private def compare (es : List (Equation n)) (a p j : Row n) : Job Bool :=
  let pair := failureReport es [a,j]
  let triple := failureReport es [a,j,p]
  ⟨decide (pair.value=triple.value),pair.fits+triple.fits,pair.work+triple.work+n+10⟩

private def earReport (es : List (Equation n)) (a p : Row n) (rest : List (Row n)) : Job Bool :=
  let trials := batch (compare es a p) rest
  ⟨trials.value.all id,trials.fits,trials.work+2*rest.length+3⟩

private theorem ear_value (es : List (Equation n)) (a p : Row n) (rest : List (Row n)) :
    (earReport es a p rest).value=ear (failureCount es) a p rest := by
  simp [earReport,ear,batch_value,compare,List.all_map,Function.comp_def,
    (ClauseFrontierFlatCount.failure_report ..).1]

private def earCost (m n e w : ℕ) := 4+m*(2*queryCost n e w 3+n+15)

private theorem ear_bound (es : List (Equation n)) (a p : Row n) (rs : List (Row n)) (w : ℕ)
    (ha:a.length≤w) (hp:p.length≤w) (width:∀c∈rs,c.length≤w) :
    (earReport es a p rs).fits≤2*rs.length ∧ (earReport es a p rs).work≤earCost rs.length n es.length w := by
  let Q := queryCost n es.length w 3
  have b := batch_bound (compare es a p) rs 2 (2*Q+n+10) (fun j hj=>by
    have h := width j hj
    have p2 := query_work es [a,j] w 3 (by simp) (by simp [ha,h])
    have p3 := query_work es [a,j,p] w 3 (by simp) (by simp [ha,h,hp])
    have f2 := (ClauseFrontierFlatCount.failure_report es [a,j]).2.1
    have f3 := (ClauseFrontierFlatCount.failure_report es [a,j,p]).2.1
    change (failureReport es [a,j]).fits+(failureReport es [a,j,p]).fits≤2 ∧ _≤_
    change _ ∧ (failureReport es [a,j]).work+(failureReport es [a,j,p]).work+n+10≤_
    dsimp only [Q]
    omega)
  constructor
  · simpa only [earReport,Nat.mul_comm 2] using b.1
  · change (batch (compare es a p) rs).work+2*rs.length+3≤_
    unfold earCost
    dsimp only [Q] at b
    nlinarith only [b.2]

private def first : List (α×Bool)→Option α
  | [] => none
  | (a,yes)::xs => if yes then some a else first xs

private theorem first_map (f : α→Bool) (xs : List α) :
    first (xs.map (fun x=>(x,f x)))=xs.find? f := by
  induction xs with | nil => rfl | cons x xs ih => cases e:f x <;> simp [first,e,ih]

private def candidate (es : List (Equation n)) (a : Row n) (rs : List (Row n)) (p : Row n) :=
  let t := earReport es a p rs
  Job.mk (p,t.value) t.fits (t.work+1)

private def parents (es : List (Equation n)) (a : Row n) (rs : List (Row n)) : Job (Option (Row n)) :=
  let tests := batch (candidate es a rs) rs
  ⟨first tests.value,tests.fits,tests.work+3*rs.length+3⟩

private theorem parents_value (es : List (Equation n)) (a : Row n) (rs : List (Row n)) :
    (parents es a rs).value=parent (failureCount es) a rs := by
  simp only [parents,batch_value,candidate,ear_value,first_map,parent]

private def parentCost (m n e w : ℕ) := 4+m*(earCost m n e w+7)

private theorem parent_bound (es : List (Equation n)) (a : Row n) (rs : List (Row n)) (w : ℕ)
    (ha:a.length≤w) (width:∀c∈rs,c.length≤w) :
    (parents es a rs).fits≤2*rs.length^2 ∧ (parents es a rs).work≤parentCost rs.length n es.length w := by
  have b := batch_bound (candidate es a rs) rs (2*rs.length) (earCost rs.length n es.length w+1)
    (fun p hp=>by
      obtain ⟨f,c⟩ := ear_bound es a p rs w ha (width p hp) width
      exact ⟨f,Nat.add_le_add_right c 1⟩)
  constructor
  · change (batch _ rs).fits≤_
    exact b.1.trans_eq (by ring)
  · change (batch _ rs).work+3*rs.length+3≤_
    unfold parentCost
    nlinarith only [b.2]

def prepareReport (es : List (Equation n)) : List (Row n)→Job (Plan (Row n))
  | [] => ⟨⟨[],true⟩,0,1⟩
  | a::rs =>
    let tail := prepareReport es rs
    let p := parents es a rs
    ⟨⟨(a,p.value)::tail.value.links,(rs.isEmpty || p.value.isSome) && tail.value.certified⟩,
      tail.fits+p.fits,tail.work+p.work+7⟩

theorem prepare_value (es : List (Equation n)) (cs : List (Row n)) :
    (prepareReport es cs).value=prepare (failureCount es) cs := by
  induction cs with | nil => rfl | cons c cs ih => simp only [prepareReport,prepare,parents_value,ih]

def prepareCost (m n e w : ℕ) := 1+m*(parentCost m n e w+7)

theorem prepare_budget (es : List (Equation n)) (cs : List (Row n)) (w : ℕ) (width : ∀c∈cs,c.length≤w) :
    (prepareReport es cs).fits≤2*cs.length^3 ∧ (prepareReport es cs).work≤prepareCost cs.length n es.length w := by
  have aux (m : ℕ) (rs : List (Row n)) (len : rs.length≤m) (small : ∀c∈rs,c.length≤w) :
      (prepareReport es rs).fits≤rs.length*(2*m^2) ∧
      (prepareReport es rs).work≤1+rs.length*(parentCost m n es.length w+7) := by
    induction rs with
    | nil => simp [prepareReport]
    | cons a rs ih =>
      have fit : rs.length≤m := (Nat.le_succ _).trans len
      have narrow := fun c hc=>small c (List.mem_cons_of_mem a hc)
      obtain ⟨tf,tw⟩ := ih fit narrow
      obtain ⟨pf,pw⟩ := parent_bound es a rs w (small a List.mem_cons_self) narrow
      have pf' := pf.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left fit 2))
      have pw' := pw.trans (show parentCost rs.length n es.length w≤parentCost m n es.length w by
        unfold parentCost earCost; gcongr)
      simp only [prepareReport,List.length_cons,Nat.add_mul,one_mul]
      omega
  obtain ⟨f,c⟩ := aux cs.length cs le_rfl width
  exact ⟨f.trans_eq (by ring),c⟩

def Width (links : List (Row n × Option (Row n))) (w : ℕ) : Prop :=
  ∀l∈links,l.1.length≤w ∧ ∀p,l.2=some p → p.length≤w

theorem plan_size (es : List (Equation n)) (cs : List (Row n)) :
    (prepare (failureCount es) cs).links.length=cs.length := by
  induction cs with | nil => rfl | cons a rs ih => simp [prepare,ih]

theorem plan_width (es : List (Equation n)) (cs : List (Row n)) (w : ℕ) (width : ∀c∈cs,c.length≤w) :
    Width (prepare (failureCount es) cs).links w := by
  induction cs with
  | nil => intro l h; cases h
  | cons a rs ih =>
    have ht := fun c hc=>width c (List.mem_cons_of_mem a hc)
    intro l mem
    obtain rfl|tail := List.mem_cons.mp mem
    · exact ⟨width _ List.mem_cons_self,fun p hp=>ht p (parent_spec _ _ _ _ hp).1⟩
    · exact ih ht l tail

private def mass (es : List (Equation n)) (l : Row n × Option (Row n)) : Job ℕ :=
  let one := failureReport es [l.1]
  match l.2 with
  | none => ⟨one.value,one.fits,one.work+3⟩
  | some p =>
    let two := failureReport es [l.1,p]
    ⟨one.value-two.value,one.fits+two.fits,one.work+two.work+n+7⟩

private theorem mass_value (es : List (Equation n)) (a : Row n) (p : Option (Row n)) :
    (mass es (a,p)).value=failureCount es [a] - p.elim 0 (fun b=>failureCount es [a,b]) := by
  cases p <;> simp [mass,(ClauseFrontierFlatCount.failure_report ..).1]

theorem volume_max (es : List (Equation n)) (ls : List (Row n × Option (Row n))) :
    volume (failureCount es) ls≤ls.length*2^n := by
  induction ls with
  | nil => simp [volume]
  | cons l ls ih =>
    have cap : failureCount es [l.1]≤2^n := ClauseFrontierFlatCount.affineCount_le _
    obtain ⟨a,p⟩ := l
    change _+(_-_)≤(ls.length+1)*2^n
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add ih ((Nat.sub_le ..).trans cap)

theorem volume_bits (es : List (Equation n)) (ls : List (Row n × Option (Row n))) :
    (volume (failureCount es) ls).size≤ls.length+n := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (volume_max es ls).trans_lt (Nat.mul_lt_mul_of_pos_right ls.length.lt_two_pow_self (by positivity))

/-- The summation charge covers even an uncertified plan that overcounts
by a factor of its length. Every partial sum fits in n+length bits. -/
def volumeReport (es : List (Equation n)) (ls : List (Row n × Option (Row n))) : Job ℕ :=
  let masses := batch (mass es) ls
  ⟨masses.value.sum,masses.fits,masses.work+(n+ls.length+4)*(2*ls.length+2)⟩

theorem volume_value (es : List (Equation n)) (ls : List (Row n × Option (Row n))) :
    (volumeReport es ls).value=volume (failureCount es) ls := by
  simp only [volumeReport,batch_value]
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨a,p⟩ := l
    simp only [List.map_cons,List.sum_cons,mass_value,volume,ih]
    exact Nat.add_comm ..

def volumeCost (m n e w : ℕ) :=
  1+m*(2*queryCost n e w 2+n+10)+(n+m+4)*(2*m+2)

theorem volume_budget (es : List (Equation n)) (ls : List (Row n × Option (Row n))) (w : ℕ)
    (ok : Width ls w) :
    (volumeReport es ls).fits≤2*ls.length ∧ (volumeReport es ls).work≤volumeCost ls.length n es.length w := by
  let Q := queryCost n es.length w 2
  have cap := batch_bound (mass es) ls 2 (2*Q+n+7) (fun l hl=>by
    obtain ⟨a,p⟩ := l
    obtain ⟨ha,hp⟩ := ok (a,p) hl
    have oh := query_work es [a] w 2 (by simp) (by simpa using ha)
    have ofit := (ClauseFrontierFlatCount.failure_report es [a]).2.1
    cases p with
    | none =>
      change (failureReport es [a]).fits≤2 ∧ (failureReport es [a]).work+3≤_
      dsimp only [Q]; omega
    | some b =>
      have hb := hp b rfl
      have th := query_work es [a,b] w 2 (by simp) (by simp [ha,hb])
      have tfit := (ClauseFrontierFlatCount.failure_report es [a,b]).2.1
      change (failureReport es [a]).fits+(failureReport es [a,b]).fits≤2 ∧
        (failureReport es [a]).work+(failureReport es [a,b]).work+n+7≤_
      dsimp only [Q]; omega)
  exact ⟨cap.1.trans_eq (Nat.mul_comm ..),Nat.add_le_add_right cap.2 _⟩

def lowerReport (P : Plan (Row n)) (es : List (Equation n)) : Job ℕ :=
  let all := failureReport es []
  let bad := volumeReport es P.links
  ⟨all.value-bad.value,all.fits+bad.fits,all.work+bad.work+n+2*P.links.length+8⟩

theorem lower_value (P : Plan (Row n)) (es : List (Equation n)) :
    (lowerReport P es).value=lower P es := by
  simp [lowerReport,lower,volume_value,(ClauseFrontierFlatCount.failure_report ..).1,
    failureCount,ClauseFrontierFlatCount.failedPins,ClauseFrontierFlatCount.pinned]

def lowerCost (m n e w : ℕ) := queryCost n e w 0+volumeCost m n e w+n+2*m+8

theorem lower_budget (P : Plan (Row n)) (es : List (Equation n)) (w : ℕ) (ok : Width P.links w) :
    (lowerReport P es).fits≤1+2*P.links.length ∧ (lowerReport P es).work≤lowerCost P.links.length n es.length w := by
  have all := query_work es [] w 0 (by simp) (by simp)
  have one := (ClauseFrontierFlatCount.failure_report es []).2.1
  obtain ⟨v,c⟩ := volume_budget es P.links w ok
  simp only [lowerReport,lowerCost]
  omega

private theorem fit_length (es : List (Equation n)) (i : Fin n) (b : Bool) : (fit es i b).length=es.length+1 := by
  simp [fit,ClauseFrontierFlatCount.pinned]

private theorem lower_mono (m n w : ℕ) {e E : ℕ} (grow : e≤E) :
    lowerCost m n e w≤lowerCost m n E w := by
  unfold lowerCost volumeCost queryCost failureBound ClauseFrontierFlatCount.Rank.bound ClauseLocalAffineWork.pivotBound
  gcongr

def walkReport (P : Plan (Row n)) : List (Fin n)→List (Equation n)→Job (Option (ClauseFrontierAffine.Data n))
  | [],es =>
    let last := ClauseLocalAffineWork.candidateReport es
    ⟨last.value,1,last.work+1⟩
  | i::ks,es =>
    let left := fit es i false
    let check := lowerReport P left
    let child := walkReport P ks (if 0<check.value then left else fit es i true)
    ⟨child.value,check.fits+child.fits,check.work+child.work+4*es.length+12⟩

theorem walk_value (P : Plan (Row n)) (ks : List (Fin n)) (es : List (Equation n)) :
    (walkReport P ks es).value=walk P ks es := by
  induction ks generalizing es with
  | nil => rfl
  | cons i ks ih =>
    by_cases yes : 0<lower P (fit es i false) <;> simp [walkReport,walk,ih,lower_value,yes]

def walkCost (m n E w k : ℕ) := ClauseLocalAffineWork.gaussianBound n E+1+k*(lowerCost m n E w+4*E+12)

theorem walk_budget (P : Plan (Row n)) (ks : List (Fin n)) (es : List (Equation n)) (w E : ℕ)
    (width : Width P.links w) (size : es.length+ks.length≤E) :
    (walkReport P ks es).fits≤1+ks.length*(1+2*P.links.length) ∧
    (walkReport P ks es).work≤walkCost P.links.length n E w ks.length := by
  induction ks generalizing es with
  | nil =>
    have g := (ClauseLocalAffineWork.gaussian_work es).trans (ClauseLocalAffineWork.gaussian_mono n (by simpa using size))
    simpa [walkReport,walkCost] using g
  | cons i ks ih =>
    let left := fit es i false
    let next := if 0<(lowerReport P left).value then left else fit es i true
    have len : next.length=es.length+1 := by dsimp only [next,left]; split <;> apply fit_length
    have lim : es.length+1+ks.length≤E := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using size
    obtain ⟨cf,cw⟩ := ih next (by rw [len]; exact lim)
    obtain ⟨pf,pw⟩ := lower_budget P left w width
    have maxRow : left.length≤E := by rw [show left.length=es.length+1 from fit_length ..]; omega
    have cost := pw.trans (lower_mono _ _ w maxRow)
    change (lowerReport P left).fits+(walkReport P ks next).fits≤1+(ks.length+1)*(1+2*P.links.length) ∧
      (lowerReport P left).work+(walkReport P ks next).work+4*es.length+12≤walkCost _ _ _ _ (ks.length+1)
    unfold walkCost at cw ⊢
    simp only [Nat.add_mul,one_mul]
    omega

/-- The count-only part of the classifier: a positive lower reading triggers
the greedy walk, while zero yields no candidate. Certification makes the
latter conclusive and makes this result agree with the full solver. -/
def certifiedReport (es : List (Equation n)) (cs : List (Row n)) : Job (Option (ClauseFrontierAffine.Data n)) :=
  let plan := prepareReport es cs
  let check := lowerReport plan.value es
  if 0<check.value then
    let child := walkReport plan.value (List.finRange n) es
    ⟨child.value,plan.fits+check.fits+child.fits,plan.work+check.work+child.work+4*n+6⟩
  else ⟨none,plan.fits+check.fits,plan.work+check.work+3⟩

theorem certified_value (F : CNF (Fin n)) (ok : (plan F).certified=true) :
    (certifiedReport (ClauseFrontierAffine.constraints F) (ClauseFrontierAffine.residual F)).value=solve F := by
  unfold plan at ok
  simp only [certifiedReport,prepare_value,lower_value,solve,plan]
  split <;> simp [walk_value,ok]

def certifiedCost (m n e w : ℕ) :=
  prepareCost m n e w+lowerCost m n e w+walkCost m n (e+n) w n+4*n+6

/-- After the initial classification, each greedy coordinate uses one
one-sided conditional lower reading. The final Gaussian fit emits the
assignment. The bounds start at the extracted equations and residual CNF. -/
theorem certified_budget (es : List (Equation n)) (cs : List (Row n)) (w : ℕ) (width : ∀c∈cs,c.length≤w) :
    (certifiedReport es cs).fits≤2*cs.length^3+(n+1)*(1+2*cs.length)+1 ∧
      (certifiedReport es cs).work≤certifiedCost cs.length n es.length w := by
  let P := (prepareReport es cs).value
  have len : P.links.length=cs.length := by simp only [P,prepare_value,plan_size]
  have good : Width P.links w := by
    rw [show P=prepare (failureCount es) cs from prepare_value es cs]
    exact plan_width es cs w width
  obtain ⟨pf,pw⟩ := prepare_budget es cs w width
  obtain ⟨lf,lw⟩ := lower_budget P es w good
  obtain ⟨cf,cw⟩ := walk_budget P (List.finRange n) es w (es.length+n) good (by simp)
  rw [len] at lf lw
  simp only [len,List.length_finRange] at cf cw
  unfold certifiedCost
  have hP : (prepareReport es cs).value=P := rfl
  simp only [certifiedReport,hP]
  split <;> simp only [Nat.add_mul,one_mul] <;> omega

theorem certified_solver (F : CNF (Fin n)) (ok : (plan F).certified=true) (w : ℕ)
    (width : ∀c∈ClauseFrontierAffine.residual F,c.length≤w) :
    let es := ClauseFrontierAffine.constraints F
    let cs := ClauseFrontierAffine.residual F
    let run := certifiedReport es cs
    run.value=solve F ∧ run.fits≤2*cs.length^3+(n+1)*(1+2*cs.length)+1 ∧
      run.work≤certifiedCost cs.length n es.length w :=
  ⟨certified_value F ok,certified_budget _ _ w width⟩

end PhysicalPnp.ClauseFrontierForest.Work
