import PhysicalPnp.TourSwitchFrontierTables

/-! A public list of triples can be bound to any numbered permutation by
checking its selected arrows. The dense frontier computation then gives the
tour indicator. Every comparison uses the original vertex numbers. -/
namespace PhysicalPnp.TourSwitchFrontier
open TourSwitchBasis (dot follow)
open TourSwitchCutParity (Color Consistent paint weight)

def target (r : Row n) (b : Bool) := if b then r.2.2 else r.2.1

def Arrow (steps : List (Group n × Bool)) (i j : Fin (n+1)) : Prop :=
  ∃ p∈steps,∃ r∈p.1.rows,r.1=i ∧ target r p.2=j

def Realizes (steps : List (Group n × Bool)) (p : Equiv.Perm (Fin (n+1))) : Prop :=
  ∀i j,Arrow steps i j ↔ j=p i

theorem Realizes.all_sites {steps : List (Group n × Bool)} {p : Equiv.Perm (Fin (n+1))}
    (realizes : Realizes steps p) : sites (steps.map Prod.fst)=Finset.univ := by
  have member (gs : List (Group n)) (i : Fin n) : i∈sites gs ↔ ∃g∈gs,i∈g.scope := by
    induction gs with
    | nil => simp [sites]
    | cons g gs ih => simp [sites,ih]
  apply Finset.eq_univ_of_forall
  intro i
  obtain ⟨z,hz,r,hr,src,_⟩ := (realizes i.succ _).mpr rfl
  exact (member _ i).mpr ⟨z.1,List.mem_map_of_mem hz,(z.1.scope_iff i).mpr ⟨r,hr,Or.inl src⟩⟩

def colors (n : ℕ) : Region n ≃ Color n where
  toFun a i := decide (i∈a)
  invFun c := Finset.univ.filter (fun i=>c i=true)
  left_inv x := by ext; simp
  right_inv c := by funext i; simp

theorem paint_colors (a : Region n) (i : Fin (n+1)) : paint (colors n a) i=tint a i :=
  Fin.cases rfl (fun _=>rfl) i

private theorem product_pass (steps : List (Group n × Bool)) (a : Region n) :
    product steps a=(if steps.all (fun z=>z.1.keep z.2 a) then 1 else 0) := by
  induction steps with
  | nil => simp [product]
  | cons p steps ih =>
    change p.1.weight p.2 a * product steps a=_
    rw [ih]
    cases first : p.1.keep p.2 a <;> cases more : steps.all (fun z=>z.1.keep z.2 a) <;>
      simp [Group.weight,first,more]

theorem product_weight (steps : List (Group n × Bool)) (p : Equiv.Perm (Fin (n+1)))
    (realizes : Realizes steps p) (a : Region n) : product steps a=weight p (colors n a) := by
  have all : steps.all (fun z=>z.1.keep z.2 a)=true ↔ Consistent p (colors n a) := by
    simp only [List.all_eq_true,Group.keep,beq_iff_eq,Consistent,paint_colors]
    constructor
    · intro check i
      obtain ⟨z,hz,r,hr,src,dst⟩ := (realizes i _).mpr rfl
      rw [←dst,←src]
      exact (check z hz r hr).symm
    · intro check z hz r hr
      have h := (realizes r.1 (target r z.2)).mp ⟨z,hz,r,hr,rfl,rfl⟩
      exact (h ▸ check r.1).symm
  simp only [product_pass,weight,all]

open Classical in
theorem tour (steps : List (Group n × Bool)) (p : Equiv.Perm (Fin (n+1))) (realizes : Realizes steps p) :
    (follow (unit _) (layers (steps.map Prod.fst)) (steps.map Prod.snd)).map (dot (unit _)) =
      some (if p.IsCycleOn Set.univ then (1 : ZMod 2) else 0) := by
  rw [transfer,realizes.all_sites,Finset.powerset_univ,←TourSwitchCutParity.tour_parity]
  congr 1
  simp only [product_weight _ p realizes]
  exact (colors n).sum_comp (weight p)

end PhysicalPnp.TourSwitchFrontier
