import PhysicalPnp.ClauseFrontierAffineSearch

/-! Only independent directions visible to a remaining nonlinear clause
need to be searched. A representative still assigns every original variable.
The scope tests are computed from the input clauses. -/
namespace PhysicalPnp.ClauseFrontierAffine

open Std.Sat (CNF)
open ClauseLocalAffine
open ClauseLocalBlocks (scope fiber)
open LocalReferenceSpin (Formula)

def agrees (sites : List (Fin n)) (x y : Data n) := ∀i∈sites,x.get i=y.get i

/-- Project a homogeneous solution space onto inspected sites, keeping an
original globally consistent representative of every projected assignment. -/
theorem projected_basis (rows : List (Scope n)) (todo : List (Fin n)) :
    let xs := span (directions rows todo)
    (∀y∈xs,Kernel rows y) ∧ ∀x,Kernel rows x→∃y∈xs,agrees todo y x := by
  induction todo generalizing rows with
  | nil =>
    simp only [directions,span,List.mem_singleton,forall_eq]
    exact ⟨by intro s _; simp [ClauseWalsh.parity],fun _ _=>⟨_,rfl,by simp [agrees]⟩⟩
  | cons i todo ih =>
    let next := span (directions ({i}::rows) todo)
    obtain ⟨correct,rep⟩ := ih ({i}::rows)
    change ∀y∈next,Kernel ({i}::rows) y at correct
    change ∀x,Kernel ({i}::rows) x→∃y∈next,agrees todo y x at rep
    have facts (y : Data n) (hy : y∈next) := (pin_zero i rows y).mp (correct y hy)
    cases e : gaussian (probeRows rows i) with
    | none =>
      simp only [directions,e]
      refine ⟨fun y h=>(facts y h).2,?_⟩
      intro x hx
      have bit : x.get i=false := by
        cases h : x.get i with
        | false => rfl
        | true =>
          have sat : Satisfies (probeRows rows i) x.get := by
            simpa [Satisfies,probeRows,holds,Kernel] using And.intro h hx
          obtain ⟨_,hit⟩ := gaussian_complete sat
          rw [e] at hit; contradiction
      obtain ⟨y,hy,ok⟩ := rep x ((pin_zero ..).mpr ⟨bit,hx⟩)
      exact ⟨y,hy,fun j hj=>by rcases List.mem_cons.mp hj with rfl|inTail
                               · exact (facts y hy).1.trans bit.symm
                               · exact ok j inTail⟩
    | some g =>
      have val := gaussian_sound e
      have info : g.get i=true ∧ Kernel rows g := by
        simpa [Satisfies,probeRows,holds,Kernel] using val
      simp only [directions,e,span]
      change (∀y∈next ++ next.map (plus g),Kernel rows y) ∧ _
      constructor
      · intro y h
        rcases List.mem_append.mp h with plain|moved
        · exact (facts y plain).2
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp moved
          intro s hs; simp [parity_plus,info.2 s hs,(facts u hu).2 s hs]
      · intro x hx
        change ∃y∈next ++ next.map (plus g),_
        cases bit : x.get i with
        | false =>
          obtain ⟨y,hy,ok⟩ := rep x ((pin_zero ..).mpr ⟨bit,hx⟩)
          exact ⟨y,List.mem_append_left _ hy,fun j hj=>by
            rcases List.mem_cons.mp hj with rfl|hj
            · exact (facts y hy).1.trans bit.symm
            · exact ok j hj⟩
        | true =>
          have hk : Kernel ({i}::rows) (plus g x) := (pin_zero ..).mpr
            ⟨by simp [info.1,bit],fun s hs=>by simp [parity_plus,info.2 s hs,hx s hs]⟩
          obtain ⟨y,hy,ok⟩ := rep (plus g x) hk
          refine ⟨plus g y,List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩),fun j hj=>?_⟩
          rcases List.mem_cons.mp hj with rfl|inTail
          · simp [info.1,(facts y hy).1,bit]
          · simp [ok j inTail]

def known (F : Formula n) (s : Scope n) : Bool :=
  if h : s.card≤3 then affineTest (ClauseLocalBlocks.build s h (fiber F s)).table else false

def covered (F : Formula n) := (ClauseLocalBlocks.keys (ClauseLocalBlocks.label F)).filter (known F)

def residual (F : Formula n) : Formula n :=
  let solved := covered F
  F.filter (fun c=>!(solved.contains (scope c)))

def exposed (F : Formula n) := ((residual F).flatMap (List.map Prod.fst)).dedup

theorem residual_mem (F : Formula n) (c : CNF.Clause (Fin n)) :
    c∈residual F ↔ c∈F ∧ known F (scope c)=false := by
  have yes (h : c∈F) := (ClauseLocalBlocks.key_mem F (scope c)).mpr ⟨c,h,rfl⟩
  simp only [residual,List.mem_filter,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not,covered]
  constructor
  · rintro ⟨h,off⟩; refine ⟨h,?_⟩
    cases e : known F (scope c) <;> simp_all
  · rintro ⟨h,off⟩; exact ⟨h,by simp [off]⟩

theorem substitution (F : Formula n) (x : Bits n) (sol : Satisfies (constraints F) x) :
    F.eval x=(residual F).eval x := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h; exact List.all_eq_true.mpr (fun c hc=>(List.all_eq_true.mp h) c ((residual_mem F c).mp hc).1)
  · intro h; apply List.all_eq_true.mpr; intro c hc
    let s := scope c
    cases e : known F s with
    | false => exact (List.all_eq_true.mp h) c ((residual_mem F c).mpr ⟨hc,e⟩)
    | true =>
      by_cases small : s.card≤3
      · let B := ClauseLocalBlocks.build s small (fiber F s)
        have bm := (ClauseLocalBlocks.group_mem F B).mpr
          ⟨s,(ClauseLocalBlocks.key_mem F s).mpr ⟨c,hc,rfl⟩,small,rfl⟩
        have hHull := (system_iff _ x).mp sol B bm
        have affine : B.Affine := (affineTest_iff B.table).mp (by simpa [known,small,B] using e)
        have read := ((exact_iff_closed B.table.get).mpr affine (B.localWord x)).mp hHull
        have sat := (ClauseLocalBlocks.build_read F s small x).symm.trans read
        exact (List.all_eq_true.mp sat) c (List.mem_filter.mpr ⟨hc,by simp [s]⟩)
      · simp [known,small] at e

theorem residual_agrees (F : Formula n) (x y : Data n) (same : agrees (exposed F) x y) :
    (residual F).eval x.get=(residual F).eval y.get := by
  apply CNF.eval_congr
  rintro i ⟨c,hc,slot⟩
  apply same
  apply List.mem_dedup.mpr
  apply List.mem_flatMap.mpr
  refine ⟨c,hc,?_⟩
  rcases slot with h|h <;> exact List.mem_map.mpr ⟨_,h,rfl⟩

/-- Construct only the pivots seen by the nonlinear residual, yet validate
the returned assignment on the complete public formula. -/
def projected (F : Formula n) : Report n :=
  let es := constraints F
  match gaussian es with
  | none => ⟨none,0⟩
  | some o => scan F (directions (lhs es) (exposed F)) o

theorem projected_sound (F : Formula n) (x : Data n) (hit : (projected F).result=some x) :
    F.eval x.get=true := by
  unfold projected at hit; dsimp only at hit; split at hit
  · contradiction
  · exact scan_sound _ _ _ _ hit

theorem projected_complete (F : Formula n) (x : Bits n) (model : F.eval x=true) :
    ∃w,(projected F).result=some w := by
  let w := Vector.ofFn x
  have eq : w.get=x := by funext i; simp [w,Vector.get]
  have sol := needed F x model
  obtain ⟨o,ho⟩ := gaussian_complete sol
  have base := gaussian_sound ho
  have hK := (translate _ o w base).mpr (eq ▸ sol)
  obtain ⟨valid,rep⟩ := projected_basis (lhs (constraints F)) (exposed F)
  obtain ⟨y,hy,agree⟩ := rep _ hK
  have rhs : Satisfies (constraints F) (plus o y).get := (translate _ o _ base).mp
    (by simpa using valid y hy)
  have same : agrees (exposed F) (plus o y) w := fun i h=>by simp [agree i h]
  have good : F.eval (plus o y).get=true := by
    rw [substitution F _ rhs,residual_agrees F _ _ same,eq,←substitution F x sol,model]
  rw [projected,ho]; exact (scan_iff ..).mpr ⟨y,hy,good⟩

theorem projected_verdict (F : Formula n) : (projected F).result.isSome=true ↔ ∃x,F.eval x=true := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨x,h⟩=>⟨x.get,projected_sound F x h⟩,fun ⟨x,h⟩=>projected_complete F x h⟩

theorem projected_budget (F : Formula n) :
    (projected F).tested≤2^(directions (lhs (constraints F)) (exposed F)).length :=
  by unfold projected; dsimp only; split <;> first | exact Nat.zero_le _ | exact scan_budget ..

theorem exposed_budget (F : Formula n) : (projected F).tested≤2^(exposed F).length :=
  (projected_budget F).trans (Nat.pow_le_pow_right (by decide) (directions_length ..))

def read (w : Word) := (SpectralRawFormula.parse w).any (fun p=>(projected p.formula).result.isSome)

theorem read_iff (w : Word) : read w=true ↔ HistoryCNF.BinarySAT w := by
  rw [SpectralRawFormula.parse_sat]; cases h : SpectralRawFormula.parse w <;> simp [read,h,projected_verdict]

end PhysicalPnp.ClauseFrontierAffine
