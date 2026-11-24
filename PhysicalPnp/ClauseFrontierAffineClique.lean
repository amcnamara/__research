import PhysicalPnp.ClauseFrontierAffineRaw
import PhysicalPnp.ClauseFrontierOrderSearch

/-! All pairwise XOR reports on the free sources, plus a nonlinear condition
on three sources and one of those reports. On the positive input the residual
still rules out a nonempty set of otherwise valid source assignments. -/
namespace PhysicalPnp.ClauseFrontierAffine.Clique

open Std.Sat (CNF)
open ClauseFrontierOrder hiding residual
open ClauseLocalAffine (Bits Closed xor3)
open LocalReferenceSpin (Formula)

def sources (m : ℕ) := 2*(m+2)
abbrev sites (m : ℕ) := Parity.width (sources m)
def a (m : ℕ) : Fin (sources m) := ⟨0,by unfold sources; omega⟩
def b (m : ℕ) : Fin (sources m) := ⟨1,by unfold sources; omega⟩
def c (m : ℕ) : Fin (sources m) := ⟨2,by unfold sources; omega⟩
theorem a_ne_b (m : ℕ) : a m≠b m := by simp [a,b,Fin.ext_iff]

def ports (m : ℕ) : List (Fin (sites m)) :=
  [Parity.data (a m),Parity.data (b m),Parity.parity (Parity.pair (a m) (b m) (a_ne_b m)),Parity.data (c m)]
def port (m : ℕ) : Fin 4→Fin (sites m) := (ports m).get

theorem distinct (m : ℕ) : (ports m).Nodup := by
  have ac : a m≠c m := by simp [a,c,Fin.ext_iff]
  have bc : b m≠c m := by simp [b,c,Fin.ext_iff]
  simp [ports,a_ne_b,ac,bc,Ne.symm (Parity.data_ne_parity _ _)]

def permitted (ans : Bool) (u : Bits 4) :=
  (u 0 || u 1 || u 3) && (((u 0 ^^ u 1) == u 2) == ans)

def row (m : ℕ) (u : Bits 4) : CNF.Clause (Fin (sites m)) := List.ofFn (fun i=>(port m i,!u i))
def nonlinearRows (m : ℕ) (ans : Bool) : Formula (sites m) :=
  ((Transmission.assignments 4).filter (fun u=>!(permitted ans u))).map (row m)
def formula (m : ℕ) (ans : Bool) : Formula (sites m) := Parity.formula (sources m) ++ nonlinearRows m ans

theorem row_names (m : ℕ) (u : Bits 4) : (row m u).map Prod.fst=ports m := by
  rw [row,List.map_ofFn]; change List.ofFn (ports m).get=ports m; exact List.ofFn_get _

private theorem row_eval (m : ℕ) (u : Bits 4) (x : Bits (sites m)) :
    (row m u).eval x=true ↔ (fun i=>x (port m i))≠u := by
  simp only [CNF.Clause.eval,List.any_eq_true,row,List.mem_ofFn]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,ok⟩ eq
    have hi := congrFun eq i
    change (x (port m i) == !u i)=true at ok; simp [hi] at ok
  · intro ne; obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    refine ⟨_,⟨i,rfl⟩,?_⟩
    change (x (port m i) == !u i)=true
    change x (port m i)≠u i at h
    cases e : x (port m i) <;> cases v : u i <;> simp_all

theorem nonlinear_eval (m : ℕ) (ans : Bool) (x : Bits (sites m)) :
    (nonlinearRows m ans).eval x=true ↔ permitted ans (fun i=>x (port m i))=true := by
  change (nonlinearRows m ans).all _=true ↔ _
  simp only [List.all_eq_true,nonlinearRows,List.mem_map,List.mem_filter,Transmission.mem_assignments,
    true_and,Bool.not_eq_true',forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,row_eval]
  constructor
  · intro all_; cases e : permitted ans (fun i=>x (port m i)) with
    | true => rfl
    | false => exact (all_ _ e rfl).elim
  · intro yes u no eq; rw [←eq,yes] at no; contradiction

def anySource (m : ℕ) (x : Bits (sites m)) :=
  x (Parity.data (a m)) || x (Parity.data (b m)) || x (Parity.data (c m))

theorem models (m : ℕ) (ans : Bool) (x : Bits (sites m)) :
    (formula m ans).eval x=true ↔ (Parity.formula (sources m)).eval x=true ∧ anySource m x=true ∧ ans=true := by
  rw [formula,CNF.eval_append,Bool.and_eq_true,nonlinear_eval]
  apply and_congr_right
  intro core
  have eq := Parity.equation core (a m) (b m) (a_ne_b m)
  change (anySource m x && (((x (Parity.data (a m)) ^^ x (Parity.data (b m))) ==
    x (Parity.parity (Parity.pair (a m) (b m) (a_ne_b m)))) == ans))=true ↔ _
  rw [eq]; simp

theorem genuine (m : ℕ) : ∃x,(Parity.formula (sources m)).eval x=true ∧ (formula m true).eval x=false := by
  refine ⟨fun _=>false,Parity.all_false _,?_⟩
  cases eq : (formula m true).eval (fun _=>false) with
  | false => rfl
  | true => have h := ((models ..).mp eq).2.1; simp [anySource] at h

theorem exists_iff (m : ℕ) (ans : Bool) : (∃x,(formula m ans).eval x=true) ↔ ans=true := by
  constructor
  · rintro ⟨x,h⟩; exact ((models ..).mp h).2.2
  · rintro rfl; exact ⟨Parity.extend (fun _=>true),(models ..).mpr ⟨Parity.extend_valid _,by simp [anySource]⟩⟩

theorem both_nonlinear (ans : Bool) : ¬Closed (permitted ans) := by
  have test : ∀ b : Bool, ∃p q r : Bits 4, permitted b p=true ∧ permitted b q=true ∧
      permitted b r=true ∧ permitted b (xor3 p q r)=false := by decide +kernel
  obtain ⟨p,q,r,hp,hq,hr,bad⟩ := test ans
  intro h; have ok := h p q r hp hq hr; rw [bad] at ok; contradiction

/-- On independent source assignments the positive file implements the
three-input OR even after the affine core is substituted. -/
theorem restricted (m : ℕ) (d : Bits (sources m)) :
    (formula m true).eval (Parity.extend d)=(d (a m) || d (b m) || d (c m)) := by
  rw [Bool.eq_iff_iff,models]; simp [anySource,Parity.extend_valid]

theorem raw_verdict (m : ℕ) (ans : Bool) : read (HistoryCNF.serialize (formula m ans))=ans := by
  rw [Bool.eq_iff_iff,read_iff,HistoryCNF.serialize_sat_iff,exists_iff]

theorem remaining (m : ℕ) (ans : Bool) (e : Fin (sites m) ↪ Fin k) :
    residual ((formula m ans).relabel e)=(nonlinearRows m ans).relabel e := by
  change residual ((Parity.formula (sources m) ++ nonlinearRows m ans).map (CNF.Clause.relabel e))=_
  rw [List.map_append]
  apply residual_append ((Parity.formula (sources m)).relabel e) ((nonlinearRows m ans).relabel e)
  · apply (ClauseLocalBlocks.small_rename e _).mpr
    exact ClauseLocalBlocks.width_three _ (fun cl h=>(Parity.proper cl h).1.le)
  · exact (ClauseLocalBlocks.affine_rename e _).mpr (ClauseOverlapLadder.compile_by_scope _)
  · intro cl hc; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hd
    rw [ClauseLocalBlocks.scope_relabel,Finset.card_map,ClauseLocalBlocks.scope,row_names,
      List.toFinset_card_of_nodup (distinct m)]
    exact Nat.lt_succ_self 3

theorem exposed_count (m : ℕ) (ans : Bool) (e : Fin (sites m) ↪ Fin k) :
    (exposed ((formula m ans).relabel e)).length≤4 := by
  let F := (formula m ans).relabel e
  have nd : (exposed F).Nodup := List.nodup_dedup _
  rw [←List.toFinset_card_of_nodup nd]
  have sub : (exposed F).toFinset⊆(ports m).toFinset.map e := by
    intro j h
    simp only [List.mem_toFinset,exposed,List.mem_dedup,F,remaining,List.mem_flatMap] at h
    obtain ⟨cl,hc,mem⟩ := h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hd
    have eq : ClauseLocalBlocks.scope ((row m u).relabel e)=(ports m).toFinset.map e := by
      rw [ClauseLocalBlocks.scope_relabel,ClauseLocalBlocks.scope,row_names]
    exact eq ▸ List.mem_toFinset.mpr mem
  exact (Finset.card_le_card sub).trans (by rw [Finset.card_map]; exact List.toFinset_card_le _)

theorem controls (m : ℕ) (ans : Bool) : (projected (formula m ans)).tested≤16 ∧
    (Work.evaluate (formula m ans)).gaussianCalls≤5 := by
  have cap := exposed_count m ans (Function.Embedding.refl _)
  have id (F : Formula (sites m)) : F.relabel (Function.Embedding.refl _)=F := by
    exact CNF.relabel_id
  rw [id] at cap
  exact ⟨(exposed_budget _).trans (Nat.pow_le_pow_right (by decide) cap),
    (Work.search_budget _ _ _).1.trans (Nat.add_le_add_right cap 1)⟩

end PhysicalPnp.ClauseFrontierAffine.Clique
