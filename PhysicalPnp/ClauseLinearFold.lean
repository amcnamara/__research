import PhysicalPnp.ClauseLinearCover

/-! A local inverse to the six-row gadget in section 6 of Scheder,
https://arxiv.org/abs/0708.2336. Check the clauses touching four private
names against the six signed rows. All other clauses are preserved, and a
model of the shortened formula extends by changing only those private bits. -/
namespace PhysicalPnp.ClauseLinearFold

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLinearForcer (Name)

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := CNF.Clause (Fin n)

structure Pattern (n : ℕ) where
  external : Fin 3 → Lit n
  hidden : Fin 4 → Fin n

def WellFormed (p : Pattern n) : Prop := (∀i j,p.hidden i=p.hidden j → i=j) ∧
  ∀i j,(p.external i).1≠p.hidden j

instance (p : Pattern n) : Decidable (WellFormed p) := by unfold WellFormed; infer_instance

def site (p : Pattern n) : Name → Fin n := Sum.elim (fun j=>(p.external j).1) p.hidden

def sign (p : Pattern n) (j : Fin 3) := (p.external j).2

def rows (p : Pattern n) : Formula n := (ClauseLinearForcer.formula (sign p)).relabel (site p)
def replacement (p : Pattern n) : Clause n := List.ofFn p.external

def privateIndex (p : Pattern n) (v : Fin n) := (List.finRange 4).find? (fun i=>p.hidden i==v)
def touches (p : Pattern n) (c : Clause n) := c.any (fun l=>(privateIndex p l.1).isSome)
def inside (p : Pattern n) (F : Formula n) : Formula n := F.filter (touches p)
def outside (p : Pattern n) (F : Formula n) : Formula n := F.filter (fun c=> !(touches p c))
def fold (p : Pattern n) (F : Formula n) : Formula n := replacement p :: outside p F

def sameRow (c d : Clause n) := (c.length==3) && (d.length==3) && decide (c.Perm d)
def represented (F G : Formula n) := F.all (fun c=>G.any (sameRow c))

def check (F : Formula n) (p : Pattern n) : Bool :=
  let near := inside p F
  let expected := rows p
  decide (WellFormed p) && ((near.length==6) && (represented expected near && represented near expected))

theorem check_iff (F : Formula n) (p : Pattern n) : check F p=true ↔
    WellFormed p ∧ (inside p F).length=6 ∧ (∀c∈rows p,∃d∈inside p F,sameRow c d=true) ∧
      ∀d∈inside p F,∃c∈rows p,sameRow d c=true := by
  simp only [check,represented,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]

theorem sameRow_perm {c d : Clause n} (h : sameRow c d=true) : c.Perm d :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

private theorem eval_perm {c d : Clause n} (order : c.Perm d) (x : Fin n→Bool) : c.eval x=d.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.Clause.eval,List.any_eq_true]
  exact ⟨fun ⟨l,hl,ok⟩=>⟨l,order.mem_iff.mp hl,ok⟩,fun ⟨l,hl,ok⟩=>⟨l,order.mem_iff.mpr hl,ok⟩⟩

private theorem same_eval (F : Formula n) (p : Pattern n) (found : check F p=true) (x : Fin n→Bool) :
    (inside p F).eval x=(rows p).eval x := by
  obtain ⟨_,_,left,right⟩ := (check_iff ..).mp found
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro pass
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨d,hd,match_⟩ := left c hc
    exact (eval_perm (sameRow_perm match_) x).trans (List.all_eq_true.mp pass d hd)
  · intro pass
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨c,hc,match_⟩ := right d hd
    exact (eval_perm (sameRow_perm match_) x).trans (List.all_eq_true.mp pass c hc)

private theorem split_eval (F : Formula n) (p : Pattern n) (x : Fin n→Bool) :
    F.eval x=true ↔ (inside p F).eval x=true ∧ (outside p F).eval x=true := by
  simp only [CNF.eval,List.all_eq_true]
  constructor
  · intro h
    exact ⟨fun c hc=>h c (List.mem_filter.mp hc).1,fun c hc=>h c (List.mem_filter.mp hc).1⟩
  · rintro ⟨a,b⟩ c hc
    cases eq : touches p c with
    | false => exact b c (List.mem_filter.mpr ⟨hc,by simp [eq]⟩)
    | true => exact a c (List.mem_filter.mpr ⟨hc,eq⟩)

def dataWord (p : Pattern n) (x : Fin n→Bool) (j : Fin 3) := x (p.external j).1

private theorem replacement_eval (p : Pattern n) (x : Fin n→Bool) :
    (replacement p).eval x=ClauseLinearForcer.allowed (sign p) (dataWord p x) := by
  simp only [replacement,List.ofFn_eq_map,CNF.Clause.eval,List.any_map,ClauseLinearForcer.allowed]
  rfl

theorem project (F : Formula n) (p : Pattern n) (found : check F p=true) (x : Fin n→Bool) (pass : F.eval x=true) :
    (fold p F).eval x=true := by
  obtain ⟨inner,outer⟩ := (split_eval ..).mp pass
  rw [same_eval F p found,rows,CNF.eval_relabel] at inner
  have source := ClauseLinearForcer.project_ok _ _ inner
  change ((replacement p).eval x && (outside p F).eval x)=true
  rw [replacement_eval]
  exact Bool.and_eq_true_iff.mpr ⟨source,outer⟩

def restore (p : Pattern n) (x : Fin n→Bool) (v : Fin n) :=
  match privateIndex p v with
  | none => x v
  | some j => ClauseLinearForcer.privateBits (fun i=>dataWord p x i==sign p i) j

private theorem index_hit (p : Pattern n) (formed : WellFormed p) (j : Fin 4) :
    privateIndex p (p.hidden j)=some j := by
  have hit : (privateIndex p (p.hidden j)).isSome := List.find?_isSome.mpr ⟨j,List.mem_finRange j,by simp⟩
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hit
  have eq : p.hidden i=p.hidden j := beq_iff_eq.mp (List.find?_some (p:=fun t=>p.hidden t==p.hidden j) hi)
  exact (formed.1 i j eq) ▸ hi

private theorem index_miss (p : Pattern n) (formed : WellFormed p) (j : Fin 3) :
    privateIndex p (p.external j).1=none := by
  cases hi : privateIndex p (p.external j).1 with
  | none => rfl
  | some i => exact (formed.2 j i (beq_iff_eq.mp (List.find?_some (p:=fun t=>p.hidden t==(p.external j).1) hi)).symm).elim

private theorem filled (p : Pattern n) (formed : WellFormed p) (x : Fin n→Bool) :
    restore p x ∘ site p=ClauseLinearForcer.fill (sign p) (dataWord p x) := by
  funext t
  cases t with
  | inl j => simp [restore,site,index_miss p formed,ClauseLinearForcer.fill,dataWord,Function.comp_def]
  | inr j => simp [restore,site,index_hit p formed,ClauseLinearForcer.fill,Function.comp_def]

private theorem outside_read (p : Pattern n) (F : Formula n) (x : Fin n→Bool) :
    (outside p F).eval (restore p x)=(outside p F).eval x := by
  have entry {c : Clause n} (hc : c∈outside p F) (l : Lit n) (hl : l∈c) : restore p x l.1=x l.1 := by
    have off := (List.mem_filter.mp hc).2
    obtain absent|⟨i,here⟩ := Option.eq_none_or_eq_some (privateIndex p l.1)
    · simp [restore,absent]
    · have active : touches p c=true := List.any_eq_true.mpr ⟨l,hl,by simp [here]⟩
      simp [active] at off
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval,List.all_eq_true,CNF.Clause.eval,List.any_eq_true]
  exact ⟨fun pass c hc=>by obtain ⟨l,hl,ok⟩ := pass c hc; exact ⟨l,hl,by simpa only [entry hc l hl] using ok⟩,
         fun pass c hc=>by obtain ⟨l,hl,ok⟩ := pass c hc; exact ⟨l,hl,by simpa only [entry hc l hl] using ok⟩⟩

theorem lift (F : Formula n) (p : Pattern n) (found : check F p=true) (x : Fin n→Bool)
    (pass : (fold p F).eval x=true) : F.eval (restore p x)=true := by
  have formed := ((check_iff ..).mp found).1
  obtain ⟨new,far⟩ := Bool.and_eq_true_iff.mp pass
  apply (split_eval ..).mpr
  rw [same_eval F p found,rows,CNF.eval_relabel,filled p formed,ClauseLinearForcer.lift_ok,←replacement_eval,
    outside_read]
  exact ⟨new,far⟩

theorem equivalent (F : Formula n) (p : Pattern n) (found : check F p=true) :
    (∃x,(fold p F).eval x=true) ↔ ∃x,F.eval x=true :=
  ⟨fun ⟨x,h⟩=>⟨_,lift F p found x h⟩,fun ⟨x,h⟩=>⟨x,project F p found x h⟩⟩

theorem smaller (F : Formula n) (p : Pattern n) (found : check F p=true) : (fold p F).length+5=F.length := by
  have total := F.length_eq_length_filter_add (touches p)
  have six := ((check_iff ..).mp found).2.1
  change F.length=(inside p F).length+(outside p F).length at total
  change (outside p F).length+1+5=F.length
  omega

end PhysicalPnp.ClauseLinearFold
