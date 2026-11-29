import RobustOldWordTilt

/-! Exact reordering and marginalization of distinct named Boolean coordinates. -/
namespace RobustLift.Positive
open RobustLift

def overlay [DecidableEq α] (base : α → Bool) (keys : List α) (bits : List Bool) (k : α) :=
  if k ∈ keys then lookupTable false keys bits k else base k

def namedSum [DecidableEq α] (keys : List α) (base : α → Bool) (f : (α → Bool) → Nat) :=
  total (fun bits => f (overlay base keys bits)) (cube keys.length)

private theorem absent_read [DecidableEq α] (ks : List α) (bs : List Bool) (k : α) (absent : k ∉ ks) :
    lookupTable false ks bs k=false := by
  induction ks generalizing bs with
  | nil => cases bs <;> rfl
  | cons j js ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have ne : k≠j := by intro eq; exact absent (by simp [eq])
      exact (if_neg ne).trans (ih bs (fun h => absent (List.mem_cons_of_mem j h)))

theorem false_overlay [DecidableEq α] (ks : List α) (bs : List Bool) :
    overlay (fun _ => false) ks bs=lookupTable false ks bs := by
  funext k
  by_cases hk : k ∈ ks <;> simp [overlay,hk,absent_read ks bs k]

/-- Tabulate one physical assignment on an arbitrary permutation of its used names. -/
theorem reorder_named [DecidableEq α] (ks ls : List α) (uk : ks.Nodup) (ul : ls.Nodup)
    (same : ∀ k, k ∈ ks ↔ k ∈ ls) (base : α → Bool) (f : (α → Bool) → Nat) :
    namedSum ks base f=namedSum ls base f := by
  have bound (a b : List α) (ua : a.Nodup) (members : ∀ k,k ∈ a ↔ k ∈ b) :
      namedSum a base f≤namedSum b base f := by
    let send := fun bs => b.map (overlay base a bs)
    have readback (bs : List Bool) : overlay base b (send bs)=overlay base a bs := by
      funext k
      by_cases inb : k ∈ b
      · simp only [overlay,inb,if_true,send,recorded_lookup false b _ k inb]
      · have ina : k ∉ a := fun h => inb ((members k).mp h)
        simp [overlay,inb,ina]
    have back (bs : List Bool) (hb : bs ∈ cube a.length) : a.map (overlay base b (send bs))=bs := by
      rw [readback]
      calc
        _ = a.map (lookupTable false a bs) := List.map_congr_left (by intro k hk; simp [overlay,hk])
        _ = bs := tabulate_lookup _ _ _ ua ((cube_mem ..).mp hb)
    have inj (u : List Bool) (hu : u ∈ cube a.length) (v : List Bool) (hv : v ∈ cube a.length)
        (eq : send u=send v) : u=v :=
      (back u hu).symm.trans ((congrArg (fun ys => a.map (overlay base b ys)) eq).trans (back v hv))
    calc
      _ = total (fun bs => f (overlay base b (send bs))) (cube a.length) :=
        total_congr _ _ _ (fun bs _ => (congrArg f (readback bs)).symm)
      _ = total (fun ys => f (overlay base b ys)) ((cube a.length).map send) :=
        (total_map (fun ys => f (overlay base b ys)) send (cube a.length)).symm
      _ ≤ _ := subset_total _ _ _ (nodup_map_on _ _ (cube_unique _) inj) (by
        intro ys hy
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
        exact (cube_mem ..).mpr (List.length_map ..))
  exact Nat.le_antisymm (bound ks ls uk same) (bound ls ks ul (fun k => (same k).symm))

theorem cube_append_sum (l r : Nat) (f : List Bool → Nat) :
    total f (cube (l+r))=total (fun a => total (fun b => f (a++b)) (cube r)) (cube l) := by
  induction l generalizing f with
  | zero => simp [cube,total]
  | succ l ih =>
    rw [show l+1+r=(l+r)+1 by omega]
    simp only [cube,total_append,total_map]
    rw [ih (fun x => f (false::x)),ih (fun x => f (true::x))]
    rfl

private theorem appended_read [DecidableEq α] (left right : List α) (a b : List Bool)
    (size : a.length=left.length) (k : α) :
    lookupTable false (left++right) (a++b) k =
      if k ∈ left then lookupTable false left a k else lookupTable false right b k := by
  induction left generalizing a with
  | nil => cases a <;> simp_all
  | cons j js ih =>
    cases a with
    | nil => cases size
    | cons v vs =>
      have len := Nat.succ.inj size
      by_cases eq : k=j
      · simp [lookupTable,eq]
      · simp [lookupTable,eq,ih vs len]

theorem append_named [DecidableEq α] (left right : List α) (base : α → Bool) (f : (α → Bool) → Nat)
    (disj : ∀ k ∈ left, k ∉ right) :
    namedSum (left++right) base f = namedSum left base (fun u => namedSum right u f) := by
  unfold namedSum
  rw [List.length_append,cube_append_sum]
  apply total_congr; intro a ha
  apply total_congr; intro b _
  apply congrArg f; funext k
  have joined := appended_read left right a b ((cube_mem ..).mp ha) k
  by_cases hl : k ∈ left
  · simp [overlay,hl,disj k hl,joined]
  · by_cases hr : k ∈ right <;> simp [overlay,hl,hr,joined]

def DependsOn (keys : List α) (f : (α → Bool) → Nat) :=
  ∀ u v, (∀ k ∈ keys, u k=v k) → f u=f v

theorem named_local [DecidableEq α] (keys : List α) (f : (α → Bool) → Nat)
    (locality : DependsOn keys f) (base other : α → Bool) :
    namedSum keys base f=namedSum keys other f := by
  apply total_congr; intro b _
  exact locality _ _ (fun k hk => by simp [overlay,hk])

theorem named_product [DecidableEq α] (ls : List β) (keys : β → List α)
    (f : β → (α → Bool) → Nat) (base : α → Bool)
    (separate : ls.Pairwise (fun i j => ∀ k ∈ keys i,k ∉ keys j))
    (locality : ∀ i ∈ ls, DependsOn (keys i) (f i)) :
    namedSum (ls.flatMap keys) base (fun u => listProd ls (fun i => f i u)) =
      listProd ls (fun i => namedSum (keys i) (fun _ => false) (f i)) := by
  induction ls generalizing base with
  | nil => simp [namedSum,cube,total,listProd,IndependentBlockSum.product]
  | cons i ls ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp separate
    have disj (k : α) (hk : k ∈ keys i) : k ∉ ls.flatMap keys := by
      intro hit; obtain ⟨j,hj,hk'⟩ := List.mem_flatMap.mp hit; exact first j hj k hk hk'
    have loc := locality i (by simp)
    rw [List.flatMap_cons,append_named _ _ _ _ disj]
    change namedSum (keys i) base _=namedSum (keys i) (fun _ => false) (f i)*_
    unfold namedSum
    rw [Nat.mul_comm (total _ _),←total_mul]
    apply total_congr; intro b _
    let u := overlay base (keys i) b
    have tail := ih u rest (fun j hj => locality j (List.mem_cons_of_mem _ hj))
    have same := loc u (overlay (fun _ => false) (keys i) b) (by intro k hk; simp [u,overlay,hk])
    change total (fun bs => listProd (i::ls) (fun j => f j (overlay u (ls.flatMap keys) bs))) _ = _
    calc
      _ = total (fun bs => f i u*listProd ls (fun j => f j (overlay u (ls.flatMap keys) bs))) _ := by
        apply total_congr; intro bs _
        change f i (overlay u (ls.flatMap keys) bs)*_=f i u*_
        rw [loc _ u (by intro k hk; simp [overlay,disj k hk])]
        rfl
      _ = f i u*namedSum (ls.flatMap keys) u (fun v => listProd ls (fun j => f j v)) := total_mul ..
      _ = _ := by rw [tail,same]; exact Nat.mul_comm _ _

end RobustLift.Positive
