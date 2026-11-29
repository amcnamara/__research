import Std.Tactic

/-! Charging fresh sites in accepting transcripts of a deterministic adaptive verifier. -/
namespace ColoredVerifier

abbrev Word (ι : Type) := ι → Bool

inductive Tree (ι : Type) where
  | leaf (accepted : Bool)
  | ask (address : ι) (no yes : Tree ι)

def Tree.walk (x : Word ι) : Tree ι → Bool × List ι
  | .leaf b => (b, [])
  | .ask i no yes =>
    let rest := if x i then yes.walk x else no.walk x
    (rest.1, i :: rest.2)

theorem walk_replay (t : Tree ι) (x y : Word ι)
    (same : ∀ i ∈ (t.walk x).2, y i = x i) : t.walk y = t.walk x := by
  induction t with
  | leaf b => rfl
  | ask i no yes left right =>
    have root := same i (by simp [Tree.walk])
    cases h : x i
    · have tail := left (fun a ha => same a (by simp [Tree.walk, h, ha]))
      simp [Tree.walk, root, h, tail]
    · have tail := right (fun a ha => same a (by simp [Tree.walk, h, ha]))
      simp [Tree.walk, root, h, tail]

def distinct [DecidableEq ι] : List ι → List ι
  | [] => []
  | a :: rest => if a ∈ rest then distinct rest else a :: distinct rest

@[simp] theorem mem_distinct [DecidableEq ι] {i : ι} (xs : List ι) :
    i ∈ distinct xs ↔ i ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · simp only [distinct, if_pos ha, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ ha) id⟩
    · simp [distinct, ha, ih]

theorem distinct_nodup [DecidableEq ι] (xs : List ι) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons a xs ih =>
    by_cases ha : a ∈ xs <;> simp [distinct, ha, ih]

structure Trial (ι ν : Type) where
  name : ν
  reference : Word ι

def support [DecidableEq ι] (ver : ν → Tree ι) (r : Trial ι ν) : List ι :=
  distinct (((ver r.name).walk r.reference).2)

structure Entry (ι ν : Type) extends Trial ι ν where
  sites : List ι
  fresh : List ι
  color : Nat

abbrev Label := Nat × Bool

/-- An initially known bit can be assigned any owner color; zero suffices. -/
def owner [DecidableEq ι] (initial : ι → Option Label) :
    List (Entry ι ν) → ι → Option Label
  | [], i => initial i
  | e :: es, i =>
    if i ∈ e.fresh then some (e.color, e.reference i) else owner initial es i

def newSites (tag : ι → Option Label) (xs : List ι) := xs.filter (fun i => (tag i).isNone)

def priorColors (tag : ι → Option Label) (xs : List ι) :=
  xs.filterMap (fun i => (tag i).map Prod.fst)

private theorem split_lengths (tag : ι → Option Label) (xs : List ι) :
    (newSites tag xs).length + (priorColors tag xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold newSites priorColors at *
    cases h : tag i <;> simp [h, List.filter_cons, List.filterMap_cons] <;> omega

/-- Find a missing color between zero and the number of listed old colors. -/
def unused : Nat → List Nat → Nat
  | 0, _ => 0
  | n+1, cs => if n+1 ∈ cs then unused n (cs.erase (n+1)) else n+1

private theorem unused_le (n : Nat) (cs : List Nat) : unused n cs ≤ n := by
  induction n generalizing cs with
  | zero => simp [unused]
  | succ n ih =>
    by_cases h : n+1 ∈ cs
    · rw [unused, if_pos h]
      exact Nat.le_trans (ih (cs.erase (n+1))) (Nat.le_succ n)
    · simp [unused, h]

private theorem unused_free (n : Nat) (cs : List Nat) (len : cs.length ≤ n) :
    unused n cs ∉ cs := by
  induction n generalizing cs with
  | zero =>
    cases cs <;> simp_all [unused]
  | succ n ih =>
    by_cases h : n+1 ∈ cs
    · rw [unused, if_pos h]
      have shorter : (cs.erase (n+1)).length ≤ n := by
        rw [List.length_erase_of_mem h]
        omega
      have lo := unused_le n (cs.erase (n+1))
      have ne : unused n (cs.erase (n+1)) ≠ n+1 := by omega
      intro hits
      exact ih _ shorter ((List.mem_erase_of_ne ne).mpr hits)
    · simp [unused, h]

def make [DecidableEq ι] (ver : ν → Tree ι) (tag : ι → Option Label) (r : Trial ι ν) :
    Entry ι ν :=
  let xs := support ver r
  let cs := priorColors tag xs
  ⟨r, xs, newSites tag xs, unused cs.length cs⟩

def shade (tag : Option Label) (c : Nat) (fallback : Bool) : Bool :=
  match tag with
  | none => fallback
  | some (k, b) => if k = c then b else fallback

def filled [DecidableEq ι] (initial : ι → Option Label) (actual : Word ι)
    (es : List (Entry ι ν)) (c : Nat) : Word ι :=
  fun i => shade (owner initial es i) c (actual i)

variable {ι ν : Type} [DecidableEq ι] {ver : ν → Tree ι} {actual : Word ι}
  {initial : ι → Option Label} {v : Nat}

/-- The newest round is the head. All old answers are fixed to the actual bits;
the verifier may revisit an address or follow a different path for the same name. -/
inductive History (ver : ν → Tree ι) (actual : Word ι) (initial : ι → Option Label)
    (v : Nat) : List (Entry ι ν) → Prop
  | nil : History ver actual initial v []
  | step {es} (past : History ver actual initial v es) (r : Trial ι ν)
      (accept : ((ver r.name).walk r.reference).1 = true)
      (width : (support ver r).length ≤ v)
      (consistent : ∀ i p, owner initial es i = some p → r.reference i = actual i) :
      History ver actual initial v (make ver (owner initial es) r :: es)

private theorem keep_owner {es : List (Entry ι ν)} (r : Trial ι ν) {i : ι} {p : Label}
    (old : owner initial es i = some p) :
    owner initial (make ver (owner initial es) r :: es) i = some p := by
  simp [owner, make, newSites, old]

private theorem make_agrees {es : List (Entry ι ν)} (r : Trial ι ν)
    (consistent : ∀ i p, owner initial es i = some p → r.reference i = actual i)
    {i : ι} (member : i ∈ support ver r) :
    filled initial actual (make ver (owner initial es) r :: es)
      (make ver (owner initial es) r).color i = r.reference i := by
  cases old : owner initial es i with
  | none => simp [filled, owner, make, newSites, old, member, shade]
  | some p =>
    have inside : p.1 ∈ priorColors (owner initial es) (support ver r) :=
      List.mem_filterMap.mpr ⟨i, member, by simp [old]⟩
    have free := unused_free _ (priorColors (owner initial es) (support ver r)) (Nat.le_refl _)
    have different : p.1 ≠ (make ver (owner initial es) r).color := by
      intro eq
      rw [eq] at inside
      exact free inside
    rw [filled, keep_owner r old]
    exact (if_neg different).trans (consistent i p old).symm

private theorem make_covered {es : List (Entry ι ν)} (r : Trial ι ν)
    {i : ι} (member : i ∈ support ver r) :
    ∃ p, owner initial (make ver (owner initial es) r :: es) i = some p := by
  cases old : owner initial es i with
  | none => simp [owner, make, newSites, member, old]
  | some p => exact ⟨p, keep_owner r old⟩

structure PathFacts (ver : ν → Tree ι) (actual : Word ι) (initial : ι → Option Label)
    (v : Nat) (es : List (Entry ι ν)) (e : Entry ι ν) : Prop where
  tracked : e.sites = support ver e.toTrial
  accepted : ((ver e.name).walk e.reference).1 = true
  localPrice : e.fresh.length + e.color ≤ e.sites.length
  width : e.sites.length ≤ v
  price : e.fresh.length + e.color ≤ v
  subset : ∀ i ∈ e.fresh, i ∈ e.sites
  covered : ∀ i ∈ e.sites, ∃ p, owner initial es i = some p
  agrees : ∀ i ∈ e.sites, filled initial actual es e.color i = e.reference i

theorem path_facts {es : List (Entry ι ν)} (run : History ver actual initial v es) :
    ∀ e ∈ es, PathFacts ver actual initial v es e := by
  induction run with
  | nil => simp
  | @step es past r accept width consistent ih =>
    intro e hm
    rcases List.mem_cons.mp hm with eq | old
    · subst e
      have parts := split_lengths (owner initial es) (support ver r)
      let cs := priorColors (owner initial es) (support ver r)
      have bound := unused_le cs.length cs
      dsimp [cs] at bound
      have localBound : (newSites (owner initial es) (support ver r)).length +
          unused cs.length cs ≤ (support ver r).length := by dsimp [cs]; omega
      exact ⟨rfl, accept, localBound, width, Nat.le_trans localBound width,
        fun _ hi => (List.mem_filter.mp hi).1, fun _ hi => make_covered r hi,
        fun _ hi => make_agrees r consistent hi⟩
    · have prev := ih e old
      refine ⟨prev.tracked, prev.accepted, prev.localPrice, prev.width, prev.price,
        prev.subset, ?_, ?_⟩
      · intro i hi
        obtain ⟨p, hp⟩ := prev.covered i hi
        exact ⟨p, keep_owner r hp⟩
      · intro i hi
        obtain ⟨p, hp⟩ := prev.covered i hi
        have eq := prev.agrees i hi
        simpa only [filled, keep_owner r hp, hp] using eq

/-- All transcripts in a color replay at one and the same total table. -/
theorem color_replay {es : List (Entry ι ν)} (run : History ver actual initial v es)
    {e : Entry ι ν} (he : e ∈ es) :
    (ver e.name).walk (filled initial actual es e.color) = (ver e.name).walk e.reference := by
  have facts := path_facts run e he
  apply walk_replay
  intro i hi
  apply facts.agrees i
  simpa [facts.tracked, support] using hi

def inClass (c : Nat) (e : Entry ι ν) : Bool := e.color == c && !e.fresh.isEmpty

omit [DecidableEq ι] in
@[simp] theorem inClass_iff {c : Nat} {e : Entry ι ν} :
    inClass c e = true ↔ e.color = c ∧ e.fresh ≠ [] := by
  cases h : e.fresh <;> simp [inClass, h]

def group (es : List (Entry ι ν)) (c : Nat) := es.filter (inClass c)

theorem color_names_nodup {es : List (Entry ι ν)} (run : History ver actual initial v es)
    (c : Nat) : ((group es c).map (fun e => e.name)).Nodup := by
  induction run with
  | nil => simp [group]
  | @step es past r accept width consistent ih =>
    let e := make ver (owner initial es) r
    have total : History ver actual initial v (e :: es) := .step past r accept width consistent
    change (((e :: es).filter (inClass c)).map (fun t => t.name)).Nodup
    by_cases paid : inClass c e = true
    · rw [List.filter_cons_of_pos paid, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro repeated
      obtain ⟨old, hm, nameEq⟩ := List.mem_map.mp repeated
      obtain ⟨ho, hold⟩ := List.mem_filter.mp hm
      obtain ⟨colE, positive⟩ := inClass_iff.mp paid
      have colEq := (inClass_iff.mp hold).1.trans colE.symm
      have ea := color_replay total (List.mem_cons_self (a := e) (l := es))
      have eb := color_replay total (List.mem_cons_of_mem e ho)
      rw [colEq, nameEq] at eb
      have samePath := ea.symm.trans eb
      have sitesEq : e.sites = old.sites := by
        rw [(path_facts total e (by simp)).tracked, (path_facts past old ho).tracked]
        change distinct ((ver e.name).walk e.reference).2 =
          distinct ((ver old.name).walk old.reference).2
        rw [nameEq, samePath]
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ positive
      change i ∈ (support ver r).filter (fun i => (owner initial es i).isNone) at hi
      obtain ⟨mem, unowned⟩ := List.mem_filter.mp hi
      have memOld : i ∈ old.sites := sitesEq ▸ mem
      obtain ⟨p, hp⟩ := (path_facts past old ho).covered i memOld
      simp [hp] at unowned
    · rw [List.filter_cons, if_neg paid]
      exact ih

/-- Multiplicity counts distinct accepting names on each total table. -/
def AtMost (ver : ν → Tree ι) (s : Nat) : Prop :=
  ∀ x : Word ι, ∀ names : List ν, names.Nodup →
    (∀ w ∈ names, ((ver w).walk x).1 = true) → names.length ≤ s

theorem class_limit {es : List (Entry ι ν)} (run : History ver actual initial v es)
    {s : Nat} (cap : AtMost ver s) (c : Nat) : (group es c).length ≤ s := by
  have lim := cap (filled initial actual es c) _ (color_names_nodup run c) (by
    intro name member
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp member
    obtain ⟨he, paid⟩ := List.mem_filter.mp hm
    have eq := (inClass_iff.mp paid).1
    rw [← eq, color_replay run he]
    exact (path_facts run e he).accepted)
  simpa using lim

section Counting
omit [DecidableEq ι]

private def capacity (es : List (Entry ι ν)) (weight : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, c => (group es c).length * weight (n+1) + capacity es weight n (c+1)

private def coupon (e : Entry ι ν) (weight : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, c => (if inClass c e then weight (n+1) else 0) + coupon e weight n (c+1)

private theorem capacity_cons (e : Entry ι ν) (es : List (Entry ι ν))
    (w : Nat → Nat) (n c : Nat) :
    capacity (e :: es) w n c = capacity es w n c + coupon e w n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    by_cases hit : inClass c e = true <;>
      simp only [capacity, coupon, group, List.filter_cons, hit, if_true, if_false,
        Bool.false_eq_true, List.length_cons, Nat.add_mul, Nat.one_mul, ih] <;> omega

private theorem coupon_ge (e : Entry ι ν) (w : Nat → Nat) {n c : Nat}
    (paid : e.fresh ≠ []) (lo : c ≤ e.color) (hi : e.color < c+n) :
    w (c+n-e.color) ≤ coupon e w n c := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    by_cases eq : e.color = c
    · have present := inClass_iff.mpr ⟨eq, paid⟩
      have idx : c+(n+1)-e.color = n+1 := by omega
      rw [idx, coupon, if_pos present]
      omega
    · have tail := ih (c := c+1) (by omega) (by omega)
      have idx : c+(n+1)-e.color = c+1+n-e.color := by omega
      rw [idx, coupon]
      omega

private def totalWeight (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => w (n+1) + totalWeight w n

private theorem capacity_le (es : List (Entry ι ν)) (w : Nat → Nat) (s n c : Nat)
    (lim : ∀ k, (group es k).length ≤ s) : capacity es w n c ≤ s * totalWeight w n := by
  induction n generalizing c with
  | zero => simp [capacity, totalWeight]
  | succ n ih =>
    rw [capacity, totalWeight, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (lim c)) (ih (c+1))

private theorem pay_le_capacity (es : List (Entry ι ν)) (w : Nat → Nat) (v : Nat)
    (pay : Entry ι ν → Nat)
    (empty : ∀ e ∈ es, e.fresh = [] → pay e = 0)
    (budget : ∀ e ∈ es, e.fresh ≠ [] → e.color < v ∧ pay e ≤ w (v-e.color)) :
    (es.map pay).sum ≤ capacity es w v 0 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have tail := ih (fun x hx => empty x (by simp [hx]))
      (fun x hx => budget x (by simp [hx]))
    rw [List.map_cons, List.sum_cons, capacity_cons]
    by_cases no : e.fresh = []
    · rw [empty e (by simp) no]
      omega
    · obtain ⟨hi, bound⟩ := budget e (by simp) no
      have hit := coupon_ge e w (n := v) (c := 0) no (Nat.zero_le _) (by simpa using hi)
      simp only [Nat.zero_add] at hit
      omega

private theorem triangle_twice (v : Nat) : 2 * totalWeight id v = v * (v+1) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [totalWeight, Nat.mul_add, ih]
    simp only [id_eq, Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

end Counting

/-- The verifier's actual distinct new reads, including a final successful batch.
This holds even if the caller legally continues after some successful rounds. -/
theorem triangular_reads {es : List (Entry ι ν)} (run : History ver actual initial v es)
    {s : Nat} (cap : AtMost ver s) :
    (es.map (fun e => e.fresh.length)).sum ≤ s * v * (v+1) / 2 := by
  let pay := fun e : Entry ι ν => e.fresh.length
  have a := pay_le_capacity es id v pay (fun e _ h => by simp [pay, h])
    (fun e member nonempty => by
      have pos := List.length_pos_iff.mpr nonempty
      have b := (path_facts run e member).price
      change e.color < v ∧ e.fresh.length ≤ v-e.color
      omega)
  have b := capacity_le es id s v 0 (class_limit run cap)
  have mult := Nat.mul_le_mul_right 2 (Nat.le_trans a b)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  have eq : s * totalWeight id v * 2 = s*v*(v+1) := by
    rw [Nat.mul_assoc, Nat.mul_comm (totalWeight id v) 2, triangle_twice, Nat.mul_assoc]
  exact eq ▸ mult

/-- The charged lists actually contain distinct queried addresses, across all rounds. -/
theorem distinct_true_reads {es : List (Entry ι ν)} (run : History ver actual initial v es) :
    (es.flatMap Entry.fresh).Nodup := by
  induction run with
  | nil => simp
  | @step es old r accept width agree ih =>
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨List.filter_sublist.nodup (distinct_nodup _), ih, ?_⟩
    intro i hi j hj eq
    obtain ⟨prev, hm, member⟩ := List.mem_flatMap.mp hj
    have past := path_facts old prev hm
    obtain ⟨p, hp⟩ := past.covered j (past.subset j member)
    have free := (List.mem_filter.mp hi).2
    subst j
    simp [hp] at free

/-- The owner map has exactly the domain of the initially known or previously read sites. -/
theorem observed_domain {es : List (Entry ι ν)} (run : History ver actual initial v es)
    (i : ι) : (∃ p, owner initial es i = some p) ↔
    (∃ p, initial i = some p) ∨ ∃ e ∈ es, i ∈ e.sites := by
  induction run with
  | nil => simp [owner]
  | @step es past r accept width consistent ih =>
    let e := make ver (owner initial es) r
    constructor
    · intro present
      by_cases member : i ∈ support ver r
      · exact Or.inr ⟨e, by simp [e], member⟩
      · have unseen : i ∉ e.fresh := fun h => member (List.mem_filter.mp h).1
        change ∃ p, (if i ∈ e.fresh then some (e.color, e.reference i) else owner initial es i)
          = some p at present
        rw [if_neg unseen] at present
        rcases ih.mp present with pin | ⟨prev, hm, ht⟩
        · exact Or.inl pin
        · exact Or.inr ⟨prev, List.mem_cons_of_mem _ hm, ht⟩
    · rintro (pin | ⟨prev, hp, hi⟩)
      · obtain ⟨p, h⟩ := ih.mpr (Or.inl pin)
        exact ⟨p, keep_owner r h⟩
      · rcases List.mem_cons.mp hp with eq | old
        · subst prev
          exact make_covered r hi
        · obtain ⟨p, h⟩ := (path_facts past _ old).covered i hi
          exact ⟨p, keep_owner r h⟩

private theorem unitWeight (v : Nat) : totalWeight (fun _ => 1) v = v := by
  induction v with
  | zero => rfl
  | succ n ih => simp [totalWeight, ih, Nat.add_comm]

theorem paid_rounds {es : List (Entry ι ν)} (run : History ver actual initial v es)
    {s : Nat} (cap : AtMost ver s) :
    (es.map (fun e => if e.fresh.isEmpty then 0 else 1)).sum ≤ s*v := by
  let pay := fun e : Entry ι ν => if e.fresh.isEmpty then 0 else 1
  have a := pay_le_capacity es (fun _ => 1) v pay (fun _ _ eq => by simp [pay, eq])
    (fun e member nonempty => by
      have pos := List.length_pos_iff.mpr nonempty
      have bound := (path_facts run e member).price
      exact ⟨by omega, by simp [pay, nonempty]⟩)
  have b := capacity_le es (fun _ => 1) s v 0 (class_limit run cap)
  simpa only [unitWeight] using Nat.le_trans a b

/-- A failed comparison necessarily pays, even if the path had repeated or known sites. -/
theorem failed_pays {es : List (Entry ι ν)} (r : Trial ι ν)
    (honest : ∀ i p, owner initial es i = some p → r.reference i = actual i)
    {i : ι} (asked : i ∈ support ver r) (failure : r.reference i ≠ actual i) :
    i ∈ (make ver (owner initial es) r).fresh := by
  cases h : owner initial es i with
  | none => simp [make, newSites, h, asked]
  | some p => exact (failure (honest _ _ h)).elim

theorem matched_certificate {es : List (Entry ι ν)} (r : Trial ι ν)
    (accept : ((ver r.name).walk r.reference).1 = true)
    (honest : ∀ i p, owner initial es i = some p → r.reference i = actual i)
    (matched : ∀ i ∈ (make ver (owner initial es) r).fresh, r.reference i = actual i)
    (z : Word ι) (fixes : ∀ i ∈ support ver r, z i = actual i) :
    ((ver r.name).walk z).1 = true := by
  rw [walk_replay (ver r.name) r.reference z ?_, accept]
  intro i hi
  have asked : i ∈ support ver r := by simpa [support] using hi
  rw [fixes i asked]
  cases h : owner initial es i with
  | some p => exact (honest _ _ h).symm
  | none => exact (matched i (by simp [make, newSites, asked, h])).symm

/-- At depth j, bound only names accepting at that table whose actual verifying
path queries at least j distinct addresses. -/
def DepthProfile (ver : ν → Tree ι) (s : Nat → Nat) : Prop :=
  ∀ j > 0, ∀ x : Word ι, ∀ names : List ν, names.Nodup →
    (∀ w ∈ names, ((ver w).walk x).1 = true ∧ j ≤ (support ver ⟨w, x⟩).length) →
    names.length ≤ s j

def profileBudget (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => (j+1) * s (j+1) + profileBudget s j

private def active (j : Nat) (e : Entry ι ν) : Bool :=
  !e.fresh.isEmpty && decide (e.color < j) && decide (j ≤ e.sites.length)

omit [DecidableEq ι] in
private theorem active_spec {e : Entry ι ν} {j : Nat} :
    active j e = true ↔ e.fresh ≠ [] ∧ e.color < j ∧ j ≤ e.sites.length := by
  cases h : e.fresh <;> simp [active, h]

private theorem depth_class_limit {es : List (Entry ι ν)} (run : History ver actual initial v es)
    {s : Nat → Nat} (lim : DepthProfile ver s) (j c : Nat) (pos : 0 < j) :
    (group (es.filter (active j)) c).length ≤ s j := by
  let names := (group (es.filter (active j)) c).map (fun e => e.name)
  have sub : (group (es.filter (active j)) c).Sublist (group es c) :=
    List.filter_sublist.filter (inClass c)
  have nd : names.Nodup := (sub.map (fun e => e.name)).nodup (color_names_nodup run c)
  have b := lim j pos (filled initial actual es c) names nd (by
    intro name member
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp member
    obtain ⟨mem, inColor⟩ := List.mem_filter.mp hm
    obtain ⟨he, enough⟩ := List.mem_filter.mp mem
    have data := path_facts run e he
    have repr := color_replay run he
    have col := (inClass_iff.mp inColor).1
    constructor
    · rw [← col, repr]
      exact data.accepted
    · change j ≤ (distinct ((ver e.name).walk (filled initial actual es c)).2).length
      rw [← col, repr]
      have width := (active_spec.mp enough).2.2
      simpa [data.tracked, support] using width)
  simpa [names] using b

private theorem level_count {es : List (Entry ι ν)} (run : History ver actual initial v es)
    {s : Nat → Nat} (lim : DepthProfile ver s) (j : Nat) (pos : 0 < j) :
    (es.filter (active j)).length ≤ j*s j := by
  let selected := es.filter (active j)
  have a := pay_le_capacity selected (fun _ => 1) j (fun _ => 1)
    (fun _ hm no => ((active_spec.mp (List.mem_filter.mp hm).2).1 no).elim)
    (fun _ hm _ => ⟨(active_spec.mp (List.mem_filter.mp hm).2).2.1, Nat.le_refl _⟩)
  have b := capacity_le selected (fun _ => 1) (s j) j 0 (fun c => depth_class_limit run lim j c pos)
  have ones : (selected.map (fun _ => 1)).sum = selected.length := by
    change (selected.map (Function.const _ 1)).sum = _
    rw [List.map_const, List.sum_replicate_nat, Nat.mul_one]
  rw [ones] at a
  rw [unitWeight, Nat.mul_comm] at b
  exact Nat.le_trans a b

private def layers (es : List (Entry ι ν)) : Nat → Nat
  | 0 => 0
  | j+1 => (es.filter (active (j+1))).length + layers es j

private def marks (e : Entry ι ν) : Nat → Nat
  | 0 => 0
  | j+1 => (if active (j+1) e then 1 else 0) + marks e j

omit [DecidableEq ι] in
private theorem layers_cons (e : Entry ι ν) (es : List (Entry ι ν)) (v : Nat) :
    layers (e :: es) v = marks e v + layers es v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    cases h : active (v+1) e <;> simp [layers, marks, List.filter_cons, h, ih] <;> omega

omit [DecidableEq ι] in
private theorem marks_formula (e : Entry ι ν) (v : Nat) (nonempty : e.fresh ≠ []) :
    marks e v = min v e.sites.length - e.color := by
  induction v with
  | zero => simp [marks]
  | succ v ih =>
    by_cases a : e.color < v+1 ∧ v+1 ≤ e.sites.length
    · have cond := active_spec.mpr ⟨nonempty, a⟩
      simp only [marks, cond, if_true, ih, Nat.min_def]
      split <;> split <;> omega
    · have cond : active (v+1) e ≠ true := fun h => a (active_spec.mp h).2
      simp only [marks, if_neg cond, Nat.zero_add, ih, Nat.min_def]
      split <;> split <;> omega

private theorem cost_layers (es : List (Entry ι ν)) (v : Nat)
    (price : ∀ e ∈ es, e.fresh.length + e.color ≤ e.sites.length ∧ e.sites.length ≤ v) :
    (es.map (fun e => e.fresh.length)).sum ≤ layers es v := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have tail := ih (fun a h => price a (by simp [h]))
    rw [List.map_cons, List.sum_cons, layers_cons]
    by_cases no : e.fresh = []
    · simp [no]
      omega
    · obtain ⟨localBound, width⟩ := price e (by simp)
      rw [marks_formula e v no, Nat.min_eq_right width]
      omega

/-- Sharp depth-dependent bound. Zero-read names do not enter this budget. -/
theorem profiled_reads {es : List (Entry ι ν)} (run : History ver actual initial v es)
    {s : Nat → Nat} (lim : DepthProfile ver s) :
    (es.flatMap Entry.fresh).length ≤ profileBudget s v := by
  have byDepth : ∀ n, layers es n ≤ profileBudget s n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih => exact Nat.add_le_add (level_count run lim (n+1) (by omega)) ih
  rw [List.length_flatMap]
  exact Nat.le_trans (cost_layers es v (fun e he =>
    ⟨(path_facts run e he).localPrice, (path_facts run e he).width⟩)) (byDepth v)

#print axioms color_replay
#print axioms color_names_nodup
#print axioms class_limit
#print axioms triangular_reads
#print axioms distinct_true_reads
#print axioms observed_domain
#print axioms paid_rounds
#print axioms failed_pays
#print axioms matched_certificate
#print axioms profiled_reads

end ColoredVerifier
