import PhysicalPnp.SpectralRawFormula

/-! Unit propagation on a CNF whose satisfying valuation is unique on the
occurring names and makes precisely one literal occurrence true in each row.
A global flip forces a unit to exist at each nonempty residual formula. -/
namespace PhysicalPnp.VerifierMaskPropagation

open Std.Sat

abbrev Lit := Literal ℕ

/-- Keep scanning rows until an actual one-occurrence clause is found. -/
def firstUnit : CNF ℕ → Option Lit
  | [] => none
  | [l] :: _ => some l
  | _ :: cs => firstUnit cs

/-- Remove satisfied clauses and delete all occurrences of the selected
variable in each surviving clause. This treats repeated literals individually. -/
def residual (F : CNF ℕ) (l : Lit) : CNF ℕ :=
  (F.filter (fun c => !c.contains l)).map (fun c => c.filter (fun k => k.1 != l.1))

def propagate : ℕ → CNF ℕ → Option (List Lit)
  | _, [] => some []
  | 0, _ :: _ => none
  | t+1, c :: cs => do
    let l ← firstUnit (c :: cs)
    let tail ← propagate t (residual (c :: cs) l)
    return l :: tail

def solve (F : CNF ℕ) : Option (List Lit) := propagate F.length F

def valuation : List Lit → ℕ → Bool
  | [], _ => false
  | l :: tail, i => if i=l.1 then l.2 else valuation tail i

structure Rigid (F : CNF ℕ) (v : ℕ → Bool) : Prop where
  one : ∀ c ∈ F, c.countP (fun l => v l.1 == l.2) = 1
  unique : ∀ u, F.eval u = true → ∀ i ∈ SpectralRawFormula.names F, u i = v i

private theorem models (F : CNF ℕ) (v : ℕ → Bool) :
    F.eval v = true ↔ ∀ c ∈ F, ∃ l ∈ c, v l.1 = l.2 := by
  simp [CNF.eval,CNF.Clause.eval,List.all_eq_true,List.any_eq_true]

private theorem name_iff (F : CNF ℕ) (i : ℕ) :
    i ∈ SpectralRawFormula.names F ↔ ∃ c ∈ F, ∃ b, (i,b) ∈ c := by
  unfold SpectralRawFormula.names SpectralRawFormula.occurrences
  simp only [List.mem_dedup,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨c,hc,⟨j,b⟩,hl,rfl⟩
    exact ⟨c,hc,b,hl⟩
  · rintro ⟨c,hc,b,hb⟩
    exact ⟨c,hc,(i,b),hb,rfl⟩

private theorem unit_mem {F : CNF ℕ} {l : Lit} (picked : firstUnit F = some l) : [l] ∈ F := by
  induction F with
  | nil => simp [firstUnit] at picked
  | cons c cs ih =>
    rcases c with _ | ⟨k,tail⟩
    · exact List.mem_cons_of_mem _ (ih picked)
    · cases tail with
      | nil => simp [firstUnit] at picked; simp [picked]
      | cons k' tail => exact List.mem_cons_of_mem _ (ih picked)

private theorem no_unit {F : CNF ℕ} (h : firstUnit F = none) (l : Lit) : [l] ∉ F := by
  induction F with
  | nil => simp
  | cons c cs ih =>
    rcases c with _ | ⟨k,tail⟩
    · simp [ih h]
    · cases tail with
      | nil => simp [firstUnit] at h
      | cons k' tail => simp [ih h]

private theorem residual_mem (F : CNF ℕ) (l : Lit) (d : CNF.Clause ℕ) :
    d ∈ residual F l ↔ ∃ c ∈ F, l ∉ c ∧ c.filter (fun k => k.1 != l.1) = d := by
  simp [residual,and_assoc]

private theorem lift_model {F : CNF ℕ} {l : Lit} {u : ℕ → Bool}
    (h : (residual F l).eval u = true) :
    F.eval (fun i => if i=l.1 then l.2 else u i) = true := by
  apply (models ..).mpr
  intro c hc
  by_cases hl : l ∈ c
  · exact ⟨l,hl,by simp⟩
  · have mem := (residual_mem F l _).mpr ⟨c,hc,hl,rfl⟩
    obtain ⟨k,hk,eq⟩ := (models ..).mp h _ mem
    obtain ⟨inClause,ne⟩ := List.mem_filter.mp hk
    exact ⟨k,inClause,by simpa [show k.1 ≠ l.1 by simpa using ne] using eq⟩

theorem sound {t : ℕ} {F : CNF ℕ} {ls : List Lit} (h : propagate t F = some ls) :
    F.eval (valuation ls) = true := by
  induction t generalizing F ls with
  | zero => cases F with
    | nil => rfl
    | cons c cs => simp [propagate] at h
  | succ t ih =>
    cases F with
    | nil => rfl
    | cons c cs =>
      cases picked : firstUnit (c::cs) with
      | none => simp [propagate,picked] at h
      | some l =>
        cases rest : propagate t (residual (c::cs) l) with
        | none => simp [propagate,picked,rest] at h
        | some tail =>
          have eq : l::tail=ls := by simpa [propagate,picked,rest] using h
          subst ls
          exact lift_model (ih rest)

theorem rigid_model {F : CNF ℕ} {v : ℕ → Bool} (R : Rigid F v) : F.eval v = true := by
  apply (models ..).mpr
  intro c hc
  have pos : 0<c.countP (fun l => v l.1 == l.2) := by rw [R.one c hc]; decide
  simpa using List.countP_pos_iff.mp pos

/-- If a nonempty rigid formula had no units, every clause would contain
a false occurrence. Flipping all variables would satisfy every clause. -/
theorem forced_unit {F : CNF ℕ} {v : ℕ → Bool} (R : Rigid F v) (nonempty : F ≠ []) :
    ∃ l, firstUnit F = some l := by
  cases picked : firstUnit F with
  | some l => exact ⟨l,rfl⟩
  | none =>
    have flipSat : F.eval (fun i => !v i) = true := by
      apply (models ..).mpr
      intro c hc
      have width : c.length ≠ 1 := by
        intro eq
        obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp eq
        exact no_unit picked l hc
      have falseLit : ∃ l ∈ c, v l.1 ≠ l.2 := by
        by_contra! every
        have full := List.countP_eq_length.mpr (show ∀ l ∈ c, (v l.1 == l.2) = true by simpa using every)
        exact width (full.symm.trans (R.one c hc))
      obtain ⟨l,hl,opposite⟩ := falseLit
      refine ⟨l,hl,?_⟩
      cases hv : v l.1 <;> cases hb : l.2 <;> simp_all
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil F nonempty
    obtain ⟨l,hl,_⟩ := (models ..).mp (rigid_model R) c hc
    have eq := R.unique _ flipSat l.1 (SpectralRawFormula.member F c l hc hl)
    exact (Bool.not_eq_self _ |>.mp eq).elim

theorem residual_shorter {F : CNF ℕ} {l : Lit} (picked : firstUnit F = some l) :
    (residual F l).length < F.length := by
  simp only [residual,List.length_map]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨[l],unit_mem picked,by simp⟩

theorem residual_rigid {F : CNF ℕ} {v : ℕ → Bool} (R : Rigid F v) {l : Lit}
    (picked : firstUnit F = some l) : Rigid (residual F l) v := by
  obtain ⟨k,hk,agrees⟩ := (models ..).mp (rigid_model R) [l] (unit_mem picked)
  have only : k = l := by simpa using hk
  subst k
  constructor
  · intro d hd
    obtain ⟨c,hc,miss,rfl⟩ := (residual_mem ..).mp hd
    rw [List.countP_filter,← R.one c hc]
    apply List.countP_congr
    intro k hk
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    constructor
    · exact And.left
    · intro litTrue
      refine ⟨litTrue,?_⟩
      intro same
      have eq : k=l := Prod.ext same (by rw [←litTrue,same,agrees])
      exact miss (eq ▸ hk)
  · intro u hu i hi
    obtain ⟨d,hd,b,hb⟩ := (name_iff ..).mp hi
    obtain ⟨c,hc,_,rfl⟩ := (residual_mem ..).mp hd
    obtain ⟨inClause,different⟩ := List.mem_filter.mp hb
    have source := SpectralRawFormula.member F c (i,b) hc inClause
    have eq := R.unique _ (lift_model hu) i source
    simpa [show i ≠ l.1 by simpa using different] using eq

theorem complete {t : ℕ} {F : CNF ℕ} {v : ℕ → Bool} (budget : F.length ≤ t) (R : Rigid F v) :
    ∃ ls, propagate t F = some ls := by
  induction t generalizing F with
  | zero =>
    have : F=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst F
    exact ⟨[],rfl⟩
  | succ t ih =>
    cases F with
    | nil => exact ⟨[],rfl⟩
    | cons c cs =>
      obtain ⟨l,picked⟩ := forced_unit R (by simp)
      have shorter := residual_shorter picked
      obtain ⟨tail,ht⟩ := ih (by omega) (residual_rigid R picked)
      exact ⟨l::tail,by simp [propagate,picked,ht]⟩

theorem solves_rigid {F : CNF ℕ} {v : ℕ → Bool} (R : Rigid F v) :
    ∃ ls, solve F = some ls ∧ F.eval (valuation ls) = true := by
  obtain ⟨ls,h⟩ := complete (Nat.le_refl F.length) R
  exact ⟨ls,h,sound h⟩

end PhysicalPnp.VerifierMaskPropagation
