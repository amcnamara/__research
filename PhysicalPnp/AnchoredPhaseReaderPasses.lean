import PhysicalPnp.AnchoredPhaseReaderSearch

/-! Instrumented list traversals used by the phase reader. Comparisons,
Boolean tests and list constructors have unit indexed cost. Identifier
comparisons are comparisons of decoded numeric names. -/
namespace PhysicalPnp.AnchoredPhaseReader.Work
open ClauseEnergyPolynomial (Meter)
open Std.Sat (CNF)

def anyM (f : α→Meter Bool) : List α→Meter Bool
  | [] => ⟨false,1⟩
  | x::xs => let first:=f x
             if first.value then ⟨true,first.work+2⟩ else
               let tail:=anyM f xs; ⟨tail.value,first.work+tail.work+2⟩

theorem any_value (f : α→Meter Bool) (xs : List α) : (anyM f xs).value=xs.any (fun x=>(f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (f x).value <;> simp [anyM,h,ih]

theorem any_work (f : α→Meter Bool) (xs : List α) (p : ℕ) (cap : ∀x∈xs,(f x).work≤p) :
    (anyM f xs).work≤1+xs.length*(p+2) := by
  induction xs with
  | nil => simp [anyM]
  | cons x xs ih =>
    have a := cap x (by simp)
    have b := ih fun y hy => cap y (by simp [hy])
    cases h : (f x).value <;> simp [anyM,h,Nat.add_mul] <;> omega

def collect (f : α→Meter (Option β)) : List α→Meter (List β)
  | [] => ⟨[],1⟩
  | x::xs => let one:=f x; let rest:=collect f xs
             ⟨match one.value with | none=>rest.value | some y=>y::rest.value,one.work+rest.work+2⟩

theorem collect_value (f : α→Meter (Option β)) (xs : List α) :
    (collect f xs).value=xs.filterMap (fun x=>(f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (f x).value <;> simp [collect,h,ih]

theorem collect_work (f : α→Meter (Option β)) (xs : List α) (p : ℕ) (cap : ∀x∈xs,(f x).work≤p) :
    (collect f xs).work≤1+xs.length*(p+2) := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    have a := cap x (by simp)
    have b := ih fun y hy => cap y (by simp [hy])
    simp [collect,Nat.add_mul]; omega

def joined : List (List α)→Meter (List α)
  | [] => ⟨[],1⟩
  | c::cs => let t:=joined cs; ⟨c++t.value,2*c.length+t.work+2⟩

theorem joined_value (F : List (List α)) : (joined F).value=F.flatten := by
  induction F with | nil => rfl | cons c F ih => simp [joined,ih]

theorem joined_work (F : CNF α) : (joined F).work=2*LocalCNF.records F+1 := by
  induction F with
  | nil => rfl
  | cons c F ih => change 2*c.length+(joined F).work+2=2*(1+c.length+LocalCNF.records F)+1; omega

def member [DecidableEq α] (x : α) (xs : List α) := anyM (fun y => ⟨decide (x=y),1⟩) xs

theorem member_value [DecidableEq α] (x : α) (xs : List α) : (member x xs).value=xs.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp [member,any_value,List.any_eq_true]

theorem member_work [DecidableEq α] (x : α) (xs : List α) : (member x xs).work≤1+xs.length*3 :=
  any_work _ _ 1 (fun _ _ => le_rfl)

def unitList (F : CNF α) := collect (fun c => ⟨match c with | [l]=>some l | _=>none,3⟩) F

theorem unit_value (F : CNF α) : (unitList F).value=singles F := collect_value _ _

def positives (ls : List (Lit α)) := collect (fun l => ⟨if l.2 then some l.1 else none,2⟩) ls

theorem pos_value (ls : List (Lit α)) : (positives ls).value=trueNames ls := collect_value _ _

def keepRow [DecidableEq α] (ps : List (Lit α)) (c : CNF.Clause α) : Meter (Option (CNF.Clause α)) :=
  let hit:=anyM (fun l=>member l ps) c
  if hit.value then ⟨none,hit.work+1⟩ else
    let rest:=collect (fun l=> let seen:=member (opposite l) ps
                               ⟨if seen.value then none else some l,seen.work+2⟩) c
    ⟨some rest.value,hit.work+rest.work+2⟩

theorem keep_value [DecidableEq α] (ps : List (Lit α)) (c : CNF.Clause α) : (keepRow ps c).value=reduceRow ps c := by
  have read : (anyM (fun l=>member l ps) c).value=c.any ps.contains := by
    apply Bool.eq_iff_iff.mpr
    simp [any_value,member_value,List.any_eq_true]
  simp only [keepRow,reduceRow,read]
  cases seen : c.any ps.contains with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,if_false,collect_value,member_value,Option.some.injEq]
    rw [←List.filterMap_eq_filter]
    apply congrArg (fun f : Lit α→Option (Lit α) => c.filterMap f)
    funext l
    cases h : ps.contains (opposite l) <;> simp [Option.guard,h]

theorem keep_work [DecidableEq α] (ps : List (Lit α)) (c : CNF.Clause α) (L : ℕ) (pins : ps.length≤L) (width : c.length≤L) :
    (keepRow ps c).work≤10*(L+1)^2 := by
  have scan (l : Lit α) : (member l ps).work≤1+L*3 := (member_work ..).trans (by omega)
  have d := any_work (fun l=>member l ps) c (1+L*3) fun l _=>scan l
  have e := collect_work (fun l=> let h:=member (opposite l) ps; ⟨if h.value then none else some l,h.work+2⟩) c
      (3+L*3) fun l _=>by have a:=scan (opposite l); dsimp; omega
  have d' := Nat.mul_le_mul_right ((1+L*3)+2) width
  have e' := Nat.mul_le_mul_right ((3+L*3)+2) width
  simp only [keepRow]; split <;> dsimp <;> nlinarith

theorem sizes (F : CNF α) (h : LocalCNF.records F≤L) : F.length≤L ∧ F.flatten.length≤L ∧ ∀c∈F,c.length≤L := by
  have pair:=LocalCNF.counts_le_records F
  have flat : F.flatten.length≤L := by simpa only [List.length_flatten] using pair.2.trans h
  refine ⟨pair.1.trans h,flat,?_⟩
  intro c mem
  exact (List.Sublist.length_le (List.sublist_flatten_of_mem mem)).trans flat

theorem reduce_records [DecidableEq α] (F : CNF α) : LocalCNF.records (reduce F)≤LocalCNF.records F := by
  have go (ps : List (Lit α)) (G : CNF α) : LocalCNF.records (G.filterMap (reduceRow ps))≤LocalCNF.records G := by
    induction G with
    | nil => rfl
    | cons c G ih =>
      cases k : reduceRow ps c with
      | none => simp only [List.filterMap_cons,k] at *; change _≤1+c.length+LocalCNF.records G; omega
      | some d =>
        have wd : d.length≤c.length := by
          unfold reduceRow at k
          split at k
          · contradiction
          · cases k; apply List.length_filter_le
        simp only [List.filterMap_cons,k] at *
        change 1+d.length+LocalCNF.records (List.filterMap (reduceRow ps) G)≤1+c.length+LocalCNF.records G
        omega
  exact go _ _

def verify [DecidableEq α] (xs : List α) (F : CNF α) : Meter Bool :=
  let fail:=anyM (fun c => let hit:=anyM (fun l=> let h:=member l.1 xs; ⟨h.value==l.2,h.work+1⟩) c
                          ⟨!hit.value,hit.work+1⟩) F
  ⟨!fail.value,fail.work+1⟩

theorem verify_value [DecidableEq α] (xs : List α) (F : CNF α) : (verify xs F).value=F.eval (assignment xs) := by
  simp only [verify,any_value,member_value,assignment,CNF.eval,CNF.Clause.eval]
  exact List.all_eq_not_any_not.symm

theorem verify_work [DecidableEq α] (xs : List α) (F : CNF α) (h : LocalCNF.records F≤L) (w : xs.length≤2*L) :
    (verify xs F).work≤15*(L+1)^3 := by
  have z:=sizes F h
  let read (l : Lit α) : Meter Bool := let p:=member l.1 xs; ⟨p.value==l.2,p.work+1⟩
  have line (c : CNF.Clause α) (mem : c∈F) : (anyM read c).work≤1+L*(6*L+4) :=
    (any_work read c (6*L+2) (fun l _=>by have := member_work l.1 xs; dsimp [read]; omega)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (z.2.2 _ mem)) _)
  have all := any_work (fun c=>let p:=anyM read c; ⟨!p.value,p.work+1⟩) F (2+L*(6*L+4))
    (fun c mem=>by have := line c mem; dsimp; omega)
  have extend:=Nat.mul_le_mul_right ((2+L*(6*L+4))+2) z.1
  change _+1≤_
  nlinarith

end PhysicalPnp.AnchoredPhaseReader.Work
