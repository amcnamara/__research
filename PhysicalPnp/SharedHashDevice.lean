import PhysicalPnp.PhysicalHashQueries
import PhysicalPnp.IsingPinnedClamps

/-! One fixed CNF carries the complete bank of modular prefix computations.
Each experiment addresses a terminal flag and, optionally, one source bit. -/

namespace PhysicalPnp.SharedHashDevice

open Std.Sat LocalCNF
open FiniteFilterCNF (Filter path tag)
open PinHashSearch (Test hash accepts bitTest responses)
open IsingPinnedFeasibility (Matches)

private def mutex (d m : ℕ) : CNF (FiniteFilterCNF.Var d m) :=
  each fun q : Fin m => each fun r : Fin m =>
    if q < r then [[(tag (Fin.last d) q,false), (tag (Fin.last d) r,false)]] else []

private theorem mutex_spec (y : FiniteFilterCNF.Var d m → Bool) :
    (mutex d m).eval y = true ↔ ∀ q r : Fin m, q < r →
      y (tag (Fin.last d) q) = true → y (tag (Fin.last d) r) = false := by
  simp only [mutex, eval_each]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro r
  by_cases h : q < r
  · cases hq : y (tag (Fin.last d) q) <;> cases hr : y (tag (Fin.last d) r) <;>
      simp [h, hq, hr, CNF.eval_cons, CNF.Clause.eval_cons]
  · simp [h]

/-- The reached state must be marked. Exclusivity is only required at the last layer. -/
def track (M : Filter d m) : CNF (FiniteFilterCNF.Var d m) :=
  [[(tag 0 M.start,true)]] ++ FiniteFilterCNF.transitions M ++ mutex d m

private theorem track_spec (M : Filter d m) (y : FiniteFilterCNF.Var d m → Bool) :
    (track M).eval y = true ↔
      (y (tag 0 M.start) = true ∧
        ∀ i q, y (tag i.castSucc q) = true → y (tag i.succ (M.next i q (y (.inl i)))) = true) ∧
      ∀ q r : Fin m, q < r → y (tag (Fin.last d) q) = true → y (tag (Fin.last d) r) = false := by
  simp only [track, CNF.eval_append, Bool.and_eq_true, FiniteFilterCNF.rules, mutex_spec,
    CNF.eval_cons, CNF.Clause.eval_cons, CNF.Clause.eval_nil, Bool.or_false, CNF.eval_nil,
    Bool.and_true, beq_iff_eq]

theorem path_flag (M : Filter d m) (y : FiniteFilterCNF.Var d m → Bool)
    (ok : (track M).eval y = true) (i : Fin (d+1)) : y (tag i (path M (y ∘ Sum.inl) i)) = true := by
  obtain ⟨⟨first,step⟩,_⟩ := (track_spec M y).mp ok
  induction i using Fin.induction with
  | zero => exact first
  | succ i ih => exact step i _ ih

theorem last_flag (M : Filter d m) (y : FiniteFilterCNF.Var d m → Bool)
    (ok : (track M).eval y = true) (q : Fin m) :
    y (tag (Fin.last d) q) = true ↔ q = path M (y ∘ Sum.inl) (Fin.last d) := by
  have unique := ((track_spec M y).mp ok).2
  have reached := path_flag M y ok
  constructor
  · intro marked
    by_contra ne
    rcases lt_or_gt_of_ne ne with less|more
    · exact Bool.noConfusion ((reached (Fin.last d)).symm.trans (unique _ _ less marked))
    · exact Bool.noConfusion (marked.symm.trans (unique _ _ more (reached _)))
  · rintro rfl
    exact reached _

theorem track_extend (M : Filter d m) (x : Fin d → Bool) :
    (track M).eval (FiniteFilterCNF.extend M x) = true := by
  apply (track_spec M _).mpr
  refine ⟨⟨by simp [FiniteFilterCNF.extend,tag],?_⟩,?_⟩
  · intro i q marked
    have h : q = path M x i.castSucc := of_decide_eq_true marked
    simp [FiniteFilterCNF.extend,tag,h]
  · intro q r less marked
    have h : q = path M x (Fin.last d) := of_decide_eq_true marked
    exact decide_eq_false (fun e => less.ne (h.trans e.symm))

theorem track_records (M : Filter d m) : records (track M) ≤ 2+d*(m*8)+m*(m*3) := by
  have last : records (mutex d m) ≤ m*(m*3) := by
    apply records_each
    intro q
    apply records_each
    intro r
    by_cases h : q < r <;> simp [h,records]
  simp only [track, records_append]
  exact Nat.add_le_add (Nat.add_le_add_left (FiniteFilterCNF.transition_records M) 2) last

abbrev Var (d p : ℕ) := Fin d ⊕ (Fin p × (Fin (d+1) × Fin p))
def arity (d p : ℕ) := d + p*((d+1)*p)

def numbering (d p : ℕ) : Var d p ≃ Fin (arity d p) :=
  ((Equiv.refl (Fin d)).sumCongr (((Equiv.refl (Fin p)).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

def includeTrack (point : Fin p) : FiniteFilterCNF.Var d p → Var d p :=
  Sum.map id (fun v => (point,v))

def machine (d : ℕ) {p : ℕ} [NeZero p] (point : Fin p) : Filter d p :=
  PhysicalHashQueries.accumulator d (ZMod.finEquiv p point) 0

def named (p : ℕ) [NeZero p] (F : CNF (Fin d)) : CNF (Var d p) :=
  F.relabel Sum.inl ++ each fun a : Fin p => (track (machine d a)).relabel (includeTrack a)

def formula (p : ℕ) [NeZero p] (F : CNF (Fin d)) : CNF (Fin (arity d p)) :=
  (named p F).relabel (numbering d p)

private theorem named_spec {p : ℕ} [NeZero p] (F : CNF (Fin d)) (y : Var d p → Bool) :
    (named p F).eval y = true ↔ F.eval (y ∘ Sum.inl) = true ∧
      ∀ a : Fin p, (track (machine d a)).eval (y ∘ includeTrack a) = true := by
  simp only [named,CNF.eval_append,Bool.and_eq_true,eval_each,CNF.eval_relabel]

def extend {p : ℕ} [NeZero p] (x : Fin d → Bool) : Var d p → Bool :=
  Sum.elim x fun v => decide (v.2.2 = path (machine d v.1) x v.2.1)

theorem named_extend {p : ℕ} [NeZero p] (F : CNF (Fin d)) (x : Fin d → Bool) (ok : F.eval x = true) :
    (named p F).eval (extend x) = true := by
  apply (named_spec F _).mpr
  refine ⟨ok,fun a => ?_⟩
  have agree : extend x ∘ includeTrack a = FiniteFilterCNF.extend (machine d a) x := by
    funext v
    cases v <;> rfl
  rw [agree]
  exact track_extend _ _

theorem description (p : ℕ) [NeZero p] (F : CNF (Fin d)) :
    records (formula p F) ≤ records F + p*(2 + d*(p*8) + p*(p*3)) := by
  simp only [formula,named,records_relabel,records_append]
  apply Nat.add_le_add_left
  apply records_each
  intro point
  rw [records_relabel]
  exact track_records _

def residueVar (d : ℕ) {p : ℕ} [NeZero p] (c : PinHashSearch.Bucket p) : Var d p :=
  .inr ((ZMod.finEquiv p).symm c.1,Fin.last d,(ZMod.finEquiv p).symm c.2)

theorem residue_correct {p : ℕ} [NeZero p] (F : CNF (Fin d)) (y : Var d p → Bool)
    (ok : (named p F).eval y = true) (c : PinHashSearch.Bucket p) :
    y (residueVar d c) = true ↔ hash c.1 (y ∘ Sum.inl) = c.2 := by
  let a := (ZMod.finEquiv p).symm c.1
  have proof := last_flag (machine d a) (y ∘ includeTrack a) (((named_spec F y).mp ok).2 a) ((ZMod.finEquiv p).symm c.2)
  change y (residueVar d c) = true ↔ (ZMod.finEquiv p).symm c.2 = path (machine d a) (y ∘ Sum.inl) (Fin.last d) at proof
  have finish : (ZMod.finEquiv p) (path (machine d a) (y ∘ Sum.inl) (Fin.last d)) = hash c.1 (y ∘ Sum.inl) := by
    simp only [machine,a,(ZMod.finEquiv p).apply_symm_apply,PhysicalHashQueries.path_value]
    rfl
  rw [proof]
  constructor
  · intro same
    rw [← finish,← same,(ZMod.finEquiv p).apply_symm_apply]
  · intro same
    apply (ZMod.finEquiv p).injective
    rw [(ZMod.finEquiv p).apply_symm_apply,finish,same]

def ordinary (p : ℕ) (i : Fin d) := numbering d p (.inl i)
def terminal (d : ℕ) {p : ℕ} [NeZero p] (c : PinHashSearch.Bucket p) := numbering d p (residueVar d c)

theorem terminal_ne_ordinary {p : ℕ} [NeZero p] (c : PinHashSearch.Bucket p) (i : Fin d) :
    terminal d c ≠ ordinary p i := by simp [terminal,ordinary,residueVar]

def bitPins (p : ℕ) : Option (Fin d × Bool) → Fin (arity d p) → Option Bool
  | none => fun _ => none
  | some (i,b) => fun k => if k = ordinary p i then some b else none

def pins {p : ℕ} [NeZero p] (key : Test d p) (k : Fin (arity d p)) : Option Bool :=
  if k = terminal d key.1 then some true else bitPins p key.2 k

private theorem matches_put (i : Fin n) (b : Bool) (requests : Fin n → Option Bool)
    (free : requests i = none) (y : Fin n → Bool) :
    Matches (fun j => if j=i then some b else requests j) y ↔ y i=b ∧ Matches requests y := by
  constructor
  · intro ok
    refine ⟨ok i b (if_pos rfl),?_⟩
    intro j c hj
    have other : j ≠ i := by rintro rfl; rw [free] at hj; contradiction
    exact ok j c ((if_neg other).trans hj)
  · rintro ⟨hi,rest⟩ j c hj
    by_cases same : j = i
    · subst j
      exact hi.trans (Option.some.inj (by simpa only [if_pos rfl] using hj))
    · exact rest j c (by simpa only [if_neg same] using hj)

private theorem bitPins_matches (p : ℕ) (key : Option (Fin d × Bool)) (y : Fin (arity d p) → Bool) :
    Matches (bitPins p key) y ↔ bitTest key (y ∘ ordinary p) = true := by
  cases key with
  | none => simp [bitPins,bitTest,Matches]
  | some v =>
    obtain ⟨i,b⟩ := v
    rw [bitPins,matches_put _ _ (fun _ => none) rfl]
    simp [bitTest,Matches]

theorem pins_match {p : ℕ} [NeZero p] (key : Test d p) (y : Fin (arity d p) → Bool) :
    Matches (pins key) y ↔ y (terminal d key.1)=true ∧ bitTest key.2 (y ∘ ordinary p)=true := by
  have free : bitPins p key.2 (terminal d key.1) = none := by
    cases k : key.2 with
    | none => rfl
    | some v => obtain ⟨i,b⟩ := v; simp [bitPins,terminal_ne_ordinary]
  exact (matches_put _ _ _ free y).trans (and_congr_right' (bitPins_matches p key.2 y))

theorem models_iff {p : ℕ} [NeZero p] (F : CNF (Fin d)) (key : Test d p) :
    (∃ a : ParsimoniousCNF.Models (formula p F), Matches (pins key) a.val) ↔
      ∃ x, F.eval x = true ∧ accepts key x = true := by
  constructor
  · rintro ⟨⟨y,ok⟩,matchBits⟩
    let s := y ∘ numbering d p
    have good : (named p F).eval s = true := by simpa only [formula,CNF.eval_relabel] using ok
    have out := (pins_match key y).mp matchBits
    have hashOK := (residue_correct F s good key.1).mp out.1
    refine ⟨s ∘ Sum.inl,((named_spec F s).mp good).1,?_⟩
    simpa only [accepts,Bool.and_eq_true,decide_eq_true_eq] using And.intro hashOK out.2
  · rintro ⟨x,ok,test⟩
    let s := extend (p:=p) x
    let y := s ∘ (numbering d p).symm
    have good : (named p F).eval s = true := named_extend F x ok
    have back : y ∘ numbering d p = s := by funext v; simp [y]
    have base : y ∘ ordinary p = x := by funext i; simp [y,s,ordinary,extend]
    have raw : (formula p F).eval y = true := by simpa only [formula,CNF.eval_relabel,back] using good
    have pair : hash key.1.1 x = key.1.2 ∧ bitTest key.2 x = true := by
      simpa only [accepts,Bool.and_eq_true,decide_eq_true_eq] using test
    obtain ⟨hashOK,bit⟩ := pair
    have last := (residue_correct F s good key.1).mpr hashOK
    refine ⟨⟨y,raw⟩,(pins_match _ y).mpr ⟨?_,?_⟩⟩
    · simpa only [y,terminal,Function.comp_apply,Equiv.symm_apply_apply] using last
    · rwa [base]

def reply {p : ℕ} [NeZero p] (F : CNF (Fin d)) (key : Test d p) : Bool :=
  IsingPinnedFeasibility.query (formula p F) (pins key)

private theorem response_iff {p : ℕ} [NeZero p] (F : CNF (Fin d)) (key : Test d p) :
    responses (PhysicalHashQueries.modelPool F) key = true ↔ ∃ x, F.eval x = true ∧ accepts key x = true := by
  simp [responses,PinBatchSearch.reply,Finset.Nonempty,PinHashSearch.mask,PhysicalHashQueries.modelPool]

theorem reply_eq {p : ℕ} [NeZero p] (F : CNF (Fin d)) (key : Test d p) :
    reply F key = responses (PhysicalHashQueries.modelPool F) key := by
  apply Bool.eq_iff_iff.mpr
  rw [reply,IsingPinnedFeasibility.query_iff,models_iff,response_iff]

/-- Either fixed polarity of the physical gauge gives the same full bank of answers. -/
theorem clamped_iff {p : ℕ} [NeZero p] (F : CNF (Fin d)) (key : Test d p) (gauge : Bool) :
    IsingPinnedClamps.Feasible (formula p F) (pins key) gauge ↔ responses (PhysicalHashQueries.modelPool F) key = true := by
  rw [IsingPinnedClamps.feasible_iff,models_iff,response_iff]

/-- The gauge and selector are always addressed, in addition to these formula coordinates. -/
def addresses {p : ℕ} [NeZero p] (key : Test d p) : Finset (Fin (arity d p)) :=
  insert (terminal d key.1) (match key.2 with | none => ∅ | some (i,_) => {ordinary p i})

theorem specified_eq {p : ℕ} [NeZero p] (key : Test d p) :
    IsingPinnedClamps.specified (pins key) = addresses key := by
  rcases key with ⟨c,none|⟨i,b⟩⟩
  · ext k
    by_cases h : k = terminal d c <;> simp [IsingPinnedClamps.specified,pins,bitPins,addresses,h]
  · ext k
    by_cases ht : k = terminal d c <;> by_cases hi : k = ordinary p i <;>
      simp [IsingPinnedClamps.specified,pins,bitPins,addresses,ht,hi,Ne.symm (terminal_ne_ordinary c i)]

theorem port_count {p : ℕ} [NeZero p] (key : Test d p) :
    (IsingPinnedClamps.specified (pins key)).card + 2 = if key.2.isSome then 4 else 3 := by
  rw [specified_eq]
  rcases key with ⟨c,none|⟨i,b⟩⟩ <;> simp [addresses,terminal_ne_ordinary]

theorem resources {p : ℕ} [NeZero p] (F : CNF (Fin d)) (key : Test d p) :
    let D := formula p F
    let N := IsingTwoTrackVerifier.order D
    (IsingPinnedClamps.panel D (pins key) (IsingPinnedClamps.row N)).card =
      (if key.2.isSome then 4 else 3) * (2*N+1) := by
  dsimp only
  rw [(IsingPinnedClamps.resources (formula p F) (pins key)).2,port_count]

/-- The prime chosen from a public multiplicity promise yields polynomial
variable and clause-record counts for the entire fixed device input. -/
theorem promise_budget (F : CNF (Fin d)) (r : ℕ) :
    let p := PinHashSearch.modulus d r
    let bound := 2*(d*r+1)
    arity d p ≤ d+bound*((d+1)*bound) ∧
      records (formula p F) ≤ records F+bound*(2+d*(bound*8)+bound*(bound*3)) := by
  dsimp only
  have h := (PinHashSearch.modulus_spec d r).2.2
  constructor
  · unfold arity
    gcongr
  · apply (description _ F).trans
    gcongr

/-- When the transition for a fixed input bit is injective, a spurious mark
would survive to a second, forbidden mark in the final row. -/
theorem reversible_flags (M : Filter d m) (inj : ∀ i b, Function.Injective (fun q => M.next i q b))
    (y : FiniteFilterCNF.Var d m → Bool) (ok : (track M).eval y = true) (r : Fin (d+1)) (q : Fin m) :
    y (tag r q)=true ↔ q=path M (y ∘ Sum.inl) r := by
  have step := ((track_spec M y).mp ok).1.2
  have only (i : Fin (d+1)) : ∀ v, y (tag i v)=true → v=path M (y ∘ Sum.inl) i := by
    induction i using Fin.reverseInduction with
    | last => exact fun v => (last_flag M y ok v).mp
    | cast i ih =>
      intro v marked
      exact inj i (y (.inl i)) (ih _ (step i v marked))
  exact ⟨only r q, fun h => h ▸ path_flag M y ok r⟩

theorem machine_injective {p : ℕ} [NeZero p] (a : Fin p) (i : Fin d) (b : Bool) :
    Function.Injective (fun q => (machine d a).next i q b) := by
  intro u v same
  apply (ZMod.finEquiv p).injective
  exact add_right_cancel ((ZMod.finEquiv p).symm.injective same)

theorem named_unique {p : ℕ} [NeZero p] (F : CNF (Fin d)) (y : Var d p → Bool)
    (ok : (named p F).eval y = true) : y = extend (y ∘ Sum.inl) := by
  funext u
  rcases u with i|⟨a,r,q⟩
  · rfl
  · apply Bool.eq_iff_iff.mpr
    change y (.inr (a,r,q)) = true ↔ decide (q = path (machine d a) (y ∘ Sum.inl) r) = true
    rw [decide_eq_true_eq]
    exact reversible_flags (machine d a) (machine_injective a) (y ∘ includeTrack a) (((named_spec F y).mp ok).2 a) r q

/-- Each satisfying assignment has exactly one extension on all installed
tracks, even though mutual exclusion is imposed only at the final layer. -/
def modelsEquiv (p : ℕ) [NeZero p] (F : CNF (Fin d)) :
    ParsimoniousCNF.Models (formula p F) ≃ ParsimoniousCNF.Models F where
  toFun m := ⟨m.val ∘ ordinary p, ((named_spec F (m.val ∘ numbering d p)).mp
    (by simpa only [formula,CNF.eval_relabel] using m.property)).1⟩
  invFun m := ⟨extend m.val ∘ (numbering d p).symm,by
    simpa [formula, Function.comp_def] using named_extend (p:=p) F m.val m.property⟩
  left_inv m := by
    apply Subtype.ext
    have good : (named p F).eval (m.val ∘ numbering d p) = true := by
      simpa only [formula,CNF.eval_relabel] using m.property
    funext j
    have h := congrFun (named_unique F _ good).symm ((numbering d p).symm j)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h
  right_inv m := by
    apply Subtype.ext
    funext i
    change extend (p:=p) m.val ((numbering d p).symm (numbering d p (.inl i))) = m.val i
    rw [Equiv.symm_apply_apply]
    rfl

theorem model_count (p : ℕ) [NeZero p] (F : CNF (Fin d)) :
    Fintype.card (ParsimoniousCNF.Models (formula p F)) = Fintype.card (ParsimoniousCNF.Models F) :=
  Fintype.card_congr (modelsEquiv p F)

end PhysicalPnp.SharedHashDevice
