import PhysicalPnp.ClauseFrontierOrderCuts
import PhysicalPnp.ClauseFrontierSearch

/-! With the disjunctive merge disabled, the public search keeps actual
single-prefix residual CNFs, retaining every success on every suffix.
The private-suffix family therefore forces a large *executed* frontier. -/
namespace PhysicalPnp.ClauseFrontierOrder
open Std.Sat
open ClauseFrontier (Frontier step accepts pruneBy insertBy alternatives children)
variable {V : Type} [DecidableEq V]

private theorem prune_subset (covers : A→A→Bool) (xs : List A) : pruneBy covers xs⊆xs := by
  induction xs with
  | nil => exact fun _ h=>h
  | cons y ys ih =>
    intro z h
    change z∈insertBy covers y (pruneBy covers ys) at h
    unfold insertBy at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl|mem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (List.mem_filter.mp mem).1)

private theorem no_join (A B C : CNF V) (mem : C∈alternatives none A B) : C=A ∨ C=B := by
  unfold alternatives at mem
  split at mem
  · exact .inl (List.mem_singleton.mp mem)
  · split at mem
    · exact .inr (List.mem_singleton.mp mem)
    · simpa using mem

private theorem single_parent (v : V) (fs : Frontier V) (G : CNF V) (mem : G∈step none v fs) :
    ∃ F∈fs,∃ b : Bool,G=ClausePairBlindRestriction.restrict F v b := by
  obtain ⟨F,inF,child⟩ := List.mem_flatMap.mp (List.mem_filter.mp (prune_subset _ _ mem)).1
  rcases no_join _ _ G child with eq|eq
  · exact ⟨F,inF,false,eq⟩
  · exact ⟨F,inF,true,eq⟩

def executed (F : CNF V) (ks : List V) : Frontier V := ks.foldl (fun fs i=>step none i fs) [F]

private theorem over_snoc (ks : List V) (v : V) (fresh : v∉ks) (x y : V→Bool) (b : Bool) :
    mix (ks++[v]).toFinset (Function.update x v b) y=mix ks.toFinset x (Function.update y v b) := by
  funext i
  by_cases eq : i=v
  · subst i; simp [mix,fresh]
  · by_cases mem : i∈ks <;> simp [mix,eq,mem]

/-- Each retained alternative is a residual of one concrete original prefix. -/
theorem original_branch (F : CNF V) (ks : List V) (nd : ks.Nodup) (G : CNF V) (mem : G∈executed F ks) :
    ∃ x,∀ y,G.eval y=decision F ks.toFinset x y := by
  induction ks using List.reverseRecOn generalizing G with
  | nil =>
    obtain rfl : G=F := List.mem_singleton.mp mem
    exact ⟨fun _=>false,fun y => by change G.eval y=G.eval (mix ∅ (fun _=>false) y); congr 1⟩
  | append_singleton ks v ih =>
    obtain ⟨H,prev,b,rfl⟩ := single_parent v (executed F ks) G (by simpa [executed,List.foldl_append] using mem)
    obtain ⟨x,summary⟩ := ih ((List.nodup_append.mp nd).1) H prev
    have fresh : v∉ks := fun hv=>(List.nodup_append.mp nd).2.2 hv List.mem_cons_self
    exact ⟨Function.update x v b,fun y => by rw [ClausePairBlindRestriction.eval_restrict,summary,decision,decision,over_snoc ks v fresh]⟩

/-- An accepting prefix/suffix pair leaves at least one accepting member
of the actual frontier. No assumption about readout of a final model. -/
theorem retains (F : CNF V) (ks : List V) (nd : ks.Nodup) (x y : V→Bool)
    (ok : decision F ks.toFinset x y=true) : accepts (executed F ks) y=true := by
  induction ks using List.reverseRecOn generalizing y with
  | nil => simpa [executed,accepts,decision,mix] using ok
  | append_singleton ks v ih =>
    have fresh : v∉ks := fun hv=>(List.nodup_append.mp nd).2.2 hv List.mem_cons_self
    have self_ : Function.update x v (x v)=x := Function.update_eq_self ..
    have composed := over_snoc ks v fresh x y (x v)
    rw [self_] at composed
    have prior := ih ((List.nodup_append.mp nd).1) (Function.update y v (x v)) (by
      simpa only [decision,←composed] using ok)
    rw [executed,List.foldl_append,List.foldl_cons,List.foldl_nil,ClauseFrontier.step_exact,Bool.or_eq_true]
    cases flag : x v
    · exact .inl (flag ▸ prior)
    · exact .inr (flag ▸ prior)

def keys (order : Equiv.Perm (Fin n)) (time : ℕ) : List (Fin n) :=
  ((List.finRange n).filter (fun i=>decide (i.val<time))).map order

theorem keys_nodup (order : Equiv.Perm (Fin n)) (t : ℕ) : (keys order t).Nodup :=
  ((List.nodup_finRange _).filter _).map order.injective

theorem keys_set (order : Equiv.Perm (Fin n)) (t : ℕ) : (keys order t).toFinset=inspected order t := by
  ext i
  simp only [keys,List.mem_toFinset,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
    mem_inspected]
  exact ⟨fun ⟨j,h,eq⟩=>eq ▸ (by simpa using h : (order.symm (order j)).val<t),
    fun h=>⟨order.symm i,h,order.apply_symm_apply i⟩⟩

theorem Parity.executed_lower (m : ℕ) (order : Equiv.Perm (Fin (Parity.width (2*m)))) :
    ∃ t≤Parity.width (2*m),2^m≤(executed (Parity.formula (2*m)) (keys order t)).length := by
  classical
  obtain ⟨t,le_,half⟩ := Parity.middle m order
  obtain ⟨seed,yes,only⟩ := Parity.private_suffixes m _ half
  let ks := keys order t
  let F := Parity.formula (2*m)
  let fs := executed F ks
  have agree : ks.toFinset=inspected order t := keys_set ..
  have positive (u : Parity.Digits m) : ∃G∈fs,G.eval (seed u)=true :=
    List.any_eq_true.mp (retains F ks (keys_nodup ..) _ _ (agree.symm ▸ yes u))
  choose out mem hit using positive
  let index (u : Parity.Digits m) : ↥fs.toFinset := ⟨out u,List.mem_toFinset.mpr (mem u)⟩
  have inject : Function.Injective index := by
    intro u v eq
    have same : out u=out v := congrArg Subtype.val eq
    obtain ⟨x,h⟩ := original_branch F ks (keys_nodup ..) _ (mem u)
    apply only x
    · rw [←agree]
      exact (h (seed u)).symm.trans (hit u)
    · rw [←agree]
      exact (h (seed v)).symm.trans (same.symm ▸ hit v)
  have count := Fintype.card_le_of_injective index inject
  simp only [Parity.Digits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe] at count
  exact ⟨t,le_,count.trans (List.toFinset_card_le fs)⟩

end PhysicalPnp.ClauseFrontierOrder
