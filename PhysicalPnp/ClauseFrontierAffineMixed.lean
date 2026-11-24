import PhysicalPnp.ClauseFrontierAffineProjection
import PhysicalPnp.ClauseOverlapLadderAffine

/-! A growing signed-XOR core shares a free input bit across every pair of
data sites. An ordinary four-site residual distinguishes two verdicts. Its
truth table is nonlinear on both members of the family. -/
namespace PhysicalPnp.ClauseFrontierAffine

open ClauseLocalAffine
open ClauseLocalBlocks (scope fiber)
open LocalReferenceSpin (Formula)
open Std.Sat (CNF)

/-- If every narrow group of a core is affine and all added clauses are wide,
the public table tests remove the whole core and preserve every added row. -/
theorem residual_append (core tail : Formula n)
    (narrow : ClauseLocalBlocks.Narrow core) (affine : ClauseLocalBlocks.ByScopeAffine core)
    (wide : ∀ c∈tail,3<(scope c).card) : residual (core++tail)=tail := by
  have good (c : CNF.Clause (Fin n)) (hc : c∈core) : known (core++tail) (scope c)=true := by
    let s := scope c
    have small : s.card≤3 := narrow c hc
    have clean : fiber tail s=[] := List.filter_eq_nil_iff.mpr (by
      intro d hd; have h := wide d hd
      simp only [decide_eq_true_eq]; intro eq; rw [eq] at h; omega)
    have same : fiber (core++tail) s=fiber core s := by
      change List.filter _ (core++tail)=_
      rw [List.filter_append,show tail.filter (fun d=>decide (scope d=s))=[] from clean,List.append_nil]; rfl
    have bm := (ClauseLocalBlocks.group_mem core _).mpr
      ⟨s,(ClauseLocalBlocks.key_mem ..).mpr ⟨c,hc,rfl⟩,small,rfl⟩
    have yes := ClauseLocalBlocks.groups_affine core affine _ bm
    change known _ s=true
    rw [known,dif_pos small]
    exact (affineTest_iff _).mpr (same.symm ▸ yes)
  have no (c : CNF.Clause (Fin n)) (hc : c∈tail) : known (core++tail) (scope c)=false := by
    simp [known,Nat.not_le.mpr (wide c hc)]
  let pred := fun c=>!(covered (core++tail)).contains (scope c)
  have rule (c : CNF.Clause (Fin n)) (hc : c∈core++tail) : pred c=true ↔ known (core++tail) (scope c)=false := by
    have h := residual_mem (core++tail) c
    change c∈(core++tail).filter pred ↔ _ at h
    simpa only [List.mem_filter,hc,true_and] using h
  change (core++tail).filter pred=tail
  rw [List.filter_append,List.filter_eq_nil_iff.mpr (fun c h hc=>by
    have k := (rule c (List.mem_append_left _ h)).mp hc
    rw [good c h] at k; contradiction),List.nil_append]
  exact List.filter_eq_self.mpr (fun c h=>(rule c (List.mem_append_right _ h)).mpr (no c h))

namespace Mixed

def width (n : ℕ) := 2*(n+2)+1
def numbering (n : ℕ) : (Fin (2*(n+2)) ⊕ Fin 1) ≃ Fin (width n) := finSumFinEquiv
def pairNumber (n : ℕ) : Fin 2 × Fin (n+2) ≃ Fin (2*(n+2)) := finProdFinEquiv

def side (p : Fin 2) (i : Fin (n+2)) : Fin (width n) := numbering n (.inl (pairNumber n (p,i)))
def common (n : ℕ) : Fin (width n) := numbering n (.inr 0)

@[simp] theorem side_eq (p q : Fin 2) (i j : Fin (n+2)) :
    side p i=side q j ↔ p=q ∧ i=j := by simp [side,Prod.ext_iff]
@[simp] theorem side_ne_common (p : Fin 2) (i : Fin (n+2)) : side p i≠common n := by simp [side,common]

def gate (i : Fin (n+2)) : ClauseOverlapLadder.Group (width n) :=
  ⟨side 0 i,common n,side 1 i,.xorEdge false⟩
def gates (n : ℕ) := (List.finRange (n+2)).map gate
def core (n : ℕ) := ClauseOverlapLadder.compile (gates n)

theorem core_eval (n : ℕ) (x : Bits (width n)) :
    (core n).eval x=true ↔ ∀i : Fin (n+2),x (side 1 i)=(x (side 0 i) ^^ x (common n)) := by
  simp [core,ClauseOverlapLadder.compile_iff,gates,ClauseOverlapLadder.Group.Holds,gate,
    ClauseOverlapLadder.Rule.output,ClauseOverlapLadder.next]

def ports (n : ℕ) : List (Fin (width n)) :=
  [side 0 (0 : Fin (n+2)),side 1 (0 : Fin (n+2)),side 0 (1 : Fin (n+2)),side 1 (1 : Fin (n+2))]

private theorem port_distinct (n : ℕ) : (ports n).Nodup := by simp [ports]

def port (n : ℕ) (i : Fin 4) := (ports n).get i

def block (n : ℕ) (u : Bits 4) : CNF.Clause (Fin (width n)) := List.ofFn (fun i=>(port n i,!u i))

def allowed (answer : Bool) (u : Bits 4) : Bool :=
  (u 0 || u 2) && (((u 0 ^^ u 1) == (u 2 ^^ u 3)) == answer)

def tail (n : ℕ) (answer : Bool) : Formula (width n) :=
  ((Transmission.assignments 4).filter (fun u=>!(allowed answer u))).map (block n)

def formula (n : ℕ) (answer : Bool) := core n ++ tail n answer

theorem block_names (n : ℕ) (u : Bits 4) : (block n u).map Prod.fst=ports n := by
  rw [block,List.map_ofFn]
  change List.ofFn (ports n).get=ports n
  exact List.ofFn_get _

private theorem block_eval (n : ℕ) (u : Bits 4) (x : Bits (width n)) :
    (block n u).eval x=true ↔ (fun i=>x (port n i))≠u := by
  simp only [CNF.Clause.eval,List.any_eq_true,block,List.mem_ofFn]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,ok⟩ eq
    have hi := congrFun eq i
    change (x (port n i) == !u i)=true at ok
    simp [hi] at ok
  · intro neq; obtain ⟨i,hi⟩ := Function.ne_iff.mp neq
    refine ⟨_,⟨i,rfl⟩,?_⟩
    change (x (port n i) == !u i)=true
    change x (port n i)≠u i at hi
    cases h : x (port n i) <;> cases e : u i <;> simp_all

theorem tail_eval (n : ℕ) (ans : Bool) (x : Bits (width n)) :
    (tail n ans).eval x=true ↔ allowed ans (fun i=>x (port n i))=true := by
  change (tail n ans).all _=true ↔ _
  simp only [List.all_eq_true,tail,List.mem_map,List.mem_filter,Transmission.mem_assignments,
    true_and,Bool.not_eq_true',forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,block_eval]
  constructor
  · intro all_; cases e : allowed ans (fun i=>x (port n i)) with
    | true => rfl
    | false => exact (all_ _ e rfl).elim
  · intro yes u no same; rw [←same,yes] at no; contradiction

theorem gate_scope (n : ℕ) (c : CNF.Clause (Fin (width n))) (hc : c∈core n) : c.length=3 := by
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hc
  simp only [ClauseOverlapLadder.Group.emit,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem residual_eq (n : ℕ) (ans : Bool) : residual (formula n ans)=tail n ans := by
  apply residual_append
  · exact ClauseLocalBlocks.width_three _ (fun c h=>(gate_scope n c h).le)
  · exact ClauseOverlapLadder.compile_by_scope _
  · intro c h; obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    rw [scope,block_names,List.toFinset_card_of_nodup (port_distinct n)]
    exact Nat.lt_succ_self 3

theorem exposed_length (n : ℕ) (ans : Bool) : (exposed (formula n ans)).length≤4 := by
  have nd : (exposed (formula n ans)).Nodup := List.nodup_dedup _
  rw [←List.toFinset_card_of_nodup nd]
  have sub : (exposed (formula n ans)).toFinset⊆(ports n).toFinset := by
    intro j hj
    simp only [List.mem_toFinset,exposed,List.mem_dedup,residual_eq,List.mem_flatMap] at hj
    obtain ⟨c,hc,where_⟩ := hj
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hc
    simpa [block_names] using where_
  exact (Finset.card_le_card sub).trans_eq (List.toFinset_card_of_nodup (port_distinct n))

theorem leaf_bound (n : ℕ) (ans : Bool) : (projected (formula n ans)).tested≤16 :=
  (exposed_budget _).trans (Nat.pow_le_pow_right (by decide) (exposed_length n ans))

theorem models (n : ℕ) (ans : Bool) (x : Bits (width n)) :
    (formula n ans).eval x=true ↔
      (∀i : Fin (n+2),x (side 1 i)=(x (side 0 i) ^^ x (common n))) ∧
      (x (side 0 (0 : Fin (n+2))) || x (side 0 (1 : Fin (n+2))))=true ∧ ans=true := by
  rw [formula,CNF.eval_append,Bool.and_eq_true,core_eval,tail_eval]
  apply and_congr_right
  intro eq
  change ((_ || _) && (((x (side 0 (0 : Fin (n+2))) ^^ x (side 1 (0 : Fin (n+2)))) ==
    (x (side 0 (1 : Fin (n+2))) ^^ x (side 1 (1 : Fin (n+2))))) == ans)) = true ↔ _
  rw [eq,eq]
  simp [port,ports]

def store (n : ℕ) (a : Bits (n+2)) (z : Bool) : Bits (width n) := fun j=>
  match (numbering n).symm j with
  | .inr _ => z
  | .inl k =>
    let pos := (pairNumber n).symm k
    if pos.1=0 then a pos.2 else a pos.2 ^^ z

@[simp] theorem store_zero (a : Bits (n+2)) (z : Bool) (i : Fin (n+2)) :
    store n a z (side 0 i)=a i := by simp [store,side]
@[simp] theorem store_one (a : Bits (n+2)) (z : Bool) (i : Fin (n+2)) :
    store n a z (side 1 i)=(a i ^^ z) := by simp [store,side]
@[simp] theorem store_common (a : Bits (n+2)) (z : Bool) : store n a z (common n)=z := by simp [store,common]

theorem exists_iff (n : ℕ) (ans : Bool) : (∃x,(formula n ans).eval x=true) ↔ ans=true := by
  constructor
  · rintro ⟨x,h⟩; exact ((models ..).mp h).2.2
  · rintro rfl; exact ⟨store n (fun _=>true) false,(models ..).mpr (by simp)⟩

theorem verdict (n : ℕ) (ans : Bool) : (projected (formula n ans)).result.isSome=ans := by
  rw [Bool.eq_iff_iff,projected_verdict,exists_iff]

theorem raw (n : ℕ) (ans : Bool) : read (HistoryCNF.serialize (formula n ans))=ans := by
  rw [Bool.eq_iff_iff,read_iff,HistoryCNF.serialize_sat_iff,exists_iff]

theorem sizes (n : ℕ) (ans : Bool) :
    (formula n ans).length=4*(n+2)+10 ∧ LocalCNF.records (formula n ans)=16*(n+2)+50 := by
  have coreLen (gs : List (ClauseOverlapLadder.Group (width n))) :
      (ClauseOverlapLadder.compile gs).length=4*gs.length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      change (g.emit ++ ClauseOverlapLadder.compile gs).length=_
      rw [List.length_append,ih]; change 4+4*gs.length=4*(gs.length+1); omega
  have publicSize : (core n).length=4*(n+2) := by simpa [core,gates] using coreLen (gates n)
  have tailSize : (tail n ans).length=10 := by
    change (List.map _ _).length=10
    rw [List.length_map]
    cases ans <;> decide +kernel
  have records (cs : Formula (width n)) (k : ℕ) (same : ∀c∈cs,c.length=k) :
      LocalCNF.records cs=(k+1)*cs.length := by
    induction cs with
    | nil => simp [LocalCNF.records]
    | cons c cs ih =>
      have h := same c List.mem_cons_self
      have t := ih (fun c h=>same c (List.mem_cons_of_mem _ h))
      change 1+c.length+LocalCNF.records cs=(k+1)*(cs.length+1)
      rw [h,t,Nat.mul_succ]; omega
  have tailRecords := records (tail n ans) 4 (by intro c hc; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hc
                                                 simp [block])
  have append (a b : Formula (width n)) : LocalCNF.records (a++b)=LocalCNF.records a+LocalCNF.records b := by
    simp [LocalCNF.records,List.map_append,List.sum_append]
  constructor
  · simp only [formula,List.length_append,publicSize,tailSize]
  · change LocalCNF.records (core n++tail n ans)=_
    rw [append,records (core n) 3 (gate_scope n),tailRecords,publicSize,tailSize]
    omega

/-- Neither programmed four-site residual is itself affine. -/
theorem nonlinear (ans : Bool) : ¬Closed (allowed ans) := by
  have test : ∀ b : Bool, ∃ p q r : Fin 4→Bool, allowed b p=true ∧ allowed b q=true ∧
      allowed b r=true ∧ allowed b (xor3 p q r)=false := by decide +kernel
  obtain ⟨p,q,r,hp,hq,hr,bad⟩ := test ans
  intro closed; have h := closed p q r hp hq hr
  rw [bad] at h; contradiction

end Mixed
end PhysicalPnp.ClauseFrontierAffine
