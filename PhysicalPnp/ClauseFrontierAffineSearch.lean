import PhysicalPnp.ClauseFrontierAffine

/-! Substitute the recovered affine directions and perform a depth-first search
on the independent parameters. Only the checked original word is returned.
The list of all parameter assignments occurs in proofs, outside the solver. -/
namespace PhysicalPnp.ClauseFrontierAffine

open ClauseLocalAffine
open LocalReferenceSpin (Formula)

def constraints (F : Formula n) : List (Equation n) := equations (ClauseLocalBlocks.groups F)

theorem needed (F : Formula n) (x : Bits n) (model : F.eval x=true) : Satisfies (constraints F) x := by
  apply necessary
  intro B mem
  obtain ⟨s,_,small,rfl⟩ := (ClauseLocalBlocks.group_mem F B).mp mem
  rw [ClauseLocalBlocks.build_read]
  exact List.all_eq_true.mpr (fun c hc=>(List.all_eq_true.mp model) c (List.mem_filter.mp hc).1)

theorem constraints_size (F : Formula n) : (constraints F).length≤8*F.length :=
  (row_budget _).trans (Nat.mul_le_mul_left 8 (ClauseLocalBlocks.group_count F))

@[simp] theorem plus_zero (x : Data n) : plus x (zero n)=x := by
  apply Vector.ext; intro j hj
  change (plus x (zero n)).get ⟨j,hj⟩=x.get ⟨j,hj⟩
  simp

theorem plus_assoc (x y z : Data n) : plus (plus x y) z=plus x (plus y z) := by
  apply Vector.ext; intro j hj
  change (plus (plus x y) z).get ⟨j,hj⟩=(plus x (plus y z)).get ⟨j,hj⟩
  simp [Bool.xor_assoc]

theorem translate (es : List (Equation n)) (o x : Data n) (base : Satisfies es o.get) :
    Kernel (lhs es) (plus o x) ↔ Satisfies es x.get := by
  constructor
  · intro ker e he
    have h := ker e.1 (List.mem_map.mpr ⟨e,he,rfl⟩)
    have ho := base e he
    change ClauseWalsh.parity e.1 o.get=e.2 at ho
    rw [parity_plus,ho] at h
    simpa using (show e.2=ClauseWalsh.parity e.1 x.get by simpa using h).symm
  · intro sol s hs
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    have h := sol e he
    have ho := base e he
    simp only [holds] at h ho
    simp [parity_plus,h,ho]

structure Chart (n : ℕ) where
  origin : Data n
  generators : List (Data n)

def chart (es : List (Equation n)) : Option (Chart n) :=
  (gaussian es).map (fun o=>⟨o,directions (lhs es) (List.finRange n)⟩)

def Chart.rows (c : Chart n) : List (Data n) := (span c.generators).map (plus c.origin)

theorem chart_rows {es : List (Equation n)} {c : Chart n} (hit : chart es=some c) :
    c.rows.Nodup ∧ ∀x,x∈c.rows ↔ Satisfies es x.get := by
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨nd,mem⟩ := basis (lhs es) (List.finRange n) (by simp)
  have base := gaussian_sound ho
  constructor
  · exact nd.map (fun a b h=>by simpa using congrArg (plus o) h)
  · intro x
    change x∈List.map (plus o) _ ↔ _
    rw [List.mem_map,←translate es o x base]
    constructor
    · rintro ⟨y,hy,rfl⟩; simpa using (mem y).mp hy
    · intro h; exact ⟨plus o x,(mem _).mpr h,plus_twice ..⟩

theorem chart_complete (es : List (Equation n)) (x : Bits n) (h : Satisfies es x) : ∃c,chart es=some c := by
  obtain ⟨o,hit⟩ := gaussian_complete h
  exact ⟨⟨o,directions (lhs es) (List.finRange n)⟩,by simp [chart,hit]⟩

@[simp] theorem Chart.rows_length (c : Chart n) : c.rows.length=2^c.generators.length := by simp [rows]

structure Report (n : ℕ) where
  result : Option (Data n)
  tested : ℕ

/-- Each leaf reads the public original CNF. The second branch is evaluated
only when the first returns no model. -/
def scan (F : Formula n) : List (Data n) → Data n → Report n
  | [],x => ⟨if F.eval x.get then some x else none,1⟩
  | g::gs,x =>
    let no := scan F gs x
    match no.result with
    | some _ => no
    | none =>
      let yes := scan F gs (plus x g)
      ⟨yes.result,no.tested+yes.tested⟩

theorem scan_sound (F : Formula n) (gs : List (Data n)) (x w : Data n)
    (hit : (scan F gs x).result=some w) : F.eval w.get=true := by
  induction gs generalizing x with
  | nil => simp only [scan] at hit; split at hit <;> simp_all
  | cons g gs ih =>
    simp only [scan] at hit
    split at hit
    · exact ih _ hit
    · exact ih _ hit

theorem scan_iff (F : Formula n) (gs : List (Data n)) (x : Data n) :
    (∃w,(scan F gs x).result=some w) ↔ ∃v∈span gs,F.eval (plus x v).get=true := by
  induction gs generalizing x with
  | nil => simp [scan,span]
  | cons g gs ih =>
    have branch : (∃w,(scan F (g::gs) x).result=some w) ↔
        (∃w,(scan F gs x).result=some w) ∨ (∃w,(scan F gs (plus x g)).result=some w) := by
      cases eq : (scan F gs x).result with
      | none => simp [scan,eq]
      | some u => simp [scan,eq]
    rw [branch,ih,ih]
    simp only [span,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨v,hv,ok⟩|⟨v,hv,ok⟩)
      · exact ⟨v,Or.inl hv,ok⟩
      · exact ⟨_,Or.inr ⟨v,hv,rfl⟩,by rwa [←plus_assoc]⟩
    · rintro ⟨v,(hv|⟨w,hw,rfl⟩),ok⟩
      · exact Or.inl ⟨_,hv,ok⟩
      · exact Or.inr ⟨w,hw,by rwa [plus_assoc]⟩

theorem scan_budget (F : Formula n) (gs : List (Data n)) (x : Data n) :
    (scan F gs x).tested≤2^gs.length := by
  induction gs generalizing x with
  | nil => simp [scan]
  | cons g gs ih =>
    have h := ih x
    have g' := ih (plus x g)
    simp only [scan,List.length_cons,pow_succ]
    split <;> (try dsimp only) <;> omega

def run (F : Formula n) : Report n :=
  match chart (constraints F) with
  | none => ⟨none,0⟩
  | some c => scan F c.generators c.origin

theorem sound (F : Formula n) (x : Data n) (hit : (run F).result=some x) : F.eval x.get=true := by
  simp only [run] at hit; split at hit
  · contradiction
  · exact scan_sound _ _ _ _ hit

theorem complete (F : Formula n) (x : Bits n) (model : F.eval x=true) :
    ∃w,(run F).result=some w := by
  obtain ⟨c,hc⟩ := chart_complete _ x (needed F x model)
  let w := Vector.ofFn x
  have eq : w.get=x := by funext i; simp [w,Vector.get]
  have inRows := ((chart_rows hc).2 w).mpr (by rw [eq]; exact needed F x model)
  obtain ⟨v,hv,hw⟩ := List.mem_map.mp inRows
  rw [run,hc]
  exact (scan_iff ..).mpr ⟨v,hv,by rw [hw,eq]; exact model⟩

theorem verdict (F : Formula n) : (run F).result.isSome=true ↔ ∃x,F.eval x=true := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨x,h⟩=>⟨x.get,sound F x h⟩,fun ⟨x,h⟩=>complete F x h⟩

/-- The parser accepts ordinary binary numeric names and densifies the names
that actually occur. Malformed inputs return false. -/
def raw (w : Word) : Bool :=
  match SpectralRawFormula.parse w with
  | none => false
  | some p => (run p.formula).result.isSome

theorem raw_correct (w : Word) : raw w=true ↔ HistoryCNF.BinarySAT w := by
  rw [SpectralRawFormula.parse_sat]
  cases h : SpectralRawFormula.parse w <;> simp [raw,h,verdict]

end PhysicalPnp.ClauseFrontierAffine
