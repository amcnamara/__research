import PhysicalPnp.IncidenceBagColorNeutralEnergy
import PhysicalPnp.SerializedCNFSize

/-! Two ground states of the normalized spin model for repeated copies of
one tautology. The physical sites are the shared assignment bit and each
individual carry or helper of each clause. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Barrier
open Std.Sat
open Energy (State)

def clause : CNF.Clause (Fin 1) := [(0,true),(0,false)]
def formula (m : ℕ) : CNF (Fin 1) := List.replicate m clause
def bits (b : Bool) : Bits 1 := fun _=>b
abbrev Row := Local 2 → Palette

/-- The three carries, followed by the left and right helpers of each literal. -/
def colors (c₀ c₁ c₂ l₀ r₀ l₁ r₁ : Palette) : Row :=
  Sum.elim ![c₀,c₁,c₂] (fun (i,j)=>![![l₀,r₀],![l₁,r₁]] i j)

def common : Row := colors 1 1 1 0 2 0 2
def cost (b : Bool) (h : Row) := Energy.row clause (bits b) h

@[simp] theorem clause_true (a : Bits 1) : clause.eval a=true := by
  cases h:a 0 <;> simp [clause,CNF.Clause.eval,h]

theorem all_sat (a : Bits 1) (m : ℕ) : (formula m).eval a=true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨_,rfl⟩:=List.mem_replicate.mp hc
  exact clause_true a

def file (m : ℕ) := HistoryCNF.serialize (formula m)

theorem file_sat (m : ℕ) : HistoryCNF.BinarySAT (file m) :=
  (HistoryCNF.serialize_sat_iff _).mpr ⟨bits false,all_sat _ _⟩

theorem file_length (m : ℕ) : (file m).length=8*m+1 := by
  rw [file,SerializedCNFSize.exact_size,SerializedCNFSize.length]
  have body : 2+SerializedCNFSize.body clause=8:=by decide
  simp [formula,body,Nat.mul_comm,Nat.add_comm]

def ground (m : ℕ) (b : Bool) := Energy.realize (formula m) (bits b)

theorem unique (m : ℕ) (b : Bool) : ∃! s : State (formula m),s.1 0=b ∧ Energy.value (formula m) s=0 := by
  refine ⟨ground m b,⟨rfl,(Energy.zero_iff ..).mpr (fun j=>preferred_model _ _ ?_)⟩,?_⟩
  · have mem:=(formula m).get_mem j
    obtain ⟨_,eq⟩:=List.mem_replicate.mp mem
    rw [eq]; exact clause_true _
  · rintro s ⟨v,z⟩
    have fixed : s.1=bits b := funext fun i=>Subsingleton.elim i (0:Fin 1) ▸ v
    refine Prod.ext fixed ?_
    funext j
    have h:=preferred_unique _ _ _ ((Energy.zero_iff _ _).mp z j)
    rw [fixed] at h
    exact h

theorem ground_count (m : ℕ) : Fintype.card {s : State (formula m) // Energy.value (formula m) s=0}=2 := by
  rw [Energy.same_count]
  simp [all_sat,Bits]

private theorem wrong_false : cost true (extendRow clause (bits false))=3 := by decide
private theorem wrong_true : cost false (extendRow clause (bits true))=2 := by decide

theorem paired_cost (h : Row) : 2≤cost false h+cost true h := by
  by_cases off:cost false h=0
  · rw [preferred_unique _ _ _ ((Energy.row_zero ..).mp off),wrong_false]; omega
  by_cases on_:cost true h=0
  · rw [preferred_unique _ _ _ ((Energy.row_zero ..).mp on_),wrong_true]; omega
  omega

private theorem shared_cost : cost false common=1 ∧ cost true common=1 := by decide

private theorem from_colors (f : Row) :
    colors (f (.inl 0)) (f (.inl 1)) (f (.inl 2)) (f (.inr (0,0))) (f (.inr (0,1)))
      (f (.inr (1,0))) (f (.inr (1,1)))=f := by
  funext a
  rcases a with i|⟨i,j⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

-- Each row has seven three-valued sites.
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem shared_tuple : ∀a b c d e f g : Palette,
    cost false (colors a b c d e f g)=1 → cost true (colors a b c d e f g)=1 →
    colors a b c d e f g=common := by decide +kernel

private theorem shared_only (h : Row) (lo:cost false h=1) (hi:cost true h=1) : h=common := by
  rw [←from_colors h] at lo hi ⊢
  exact shared_tuple _ _ _ _ _ _ _ lo hi

private theorem isolated : ∀i : Local 2, ∀v : Palette,
    cost true (Function.update common i v)≤1 → Function.update common i v=common := by decide +kernel

abbrev Slot (m : ℕ) := Fin (formula m).length
abbrev Bank (m : ℕ) := Slot m → Row
abbrev Record (m : ℕ) := Bool × Bank m

@[simp] theorem slot_count (m : ℕ) : Fintype.card (Slot m)=m := by simp [Slot,formula]

theorem site_count (m : ℕ) : Fintype.card (Unit ⊕ (Slot m × Local 2))=1+7*m := by
  rw [Fintype.card_sum,Fintype.card_prod,slot_count,show Fintype.card (Local 2)=7 from by decide]
  simp [Nat.mul_comm]

private theorem slot_clause (j : Slot m) : (formula m).get j=clause :=
  (List.mem_replicate.mp ((formula m).get_mem j)).2

/-- A length-preserving naming of all actual carry and helper sites of a row. -/
def port (c : CNF.Clause (Fin 1)) (same : c=clause) : Local c.length ≃ Local 2 := by
  subst c
  exact Equiv.refl _

/-- The coordinate representation and the original normalized spin state
are bijective. Each palette coordinate corresponds to one physical site. -/
def physical (m : ℕ) : Record m ≃ State (formula m) where
  toFun s:=(bits s.1,fun j i=>s.2 j (port _ (slot_clause j) i))
  invFun x:=(x.1 0,fun j i=>x.2 j ((port _ (slot_clause j)).symm i))
  left_inv s:=Prod.ext rfl (by funext j i; exact congrArg (s.2 j) (Equiv.apply_symm_apply ..))
  right_inv x:=Prod.ext (funext fun i=>congrArg x.1 (Subsingleton.elim (0:Fin 1) i))
    (by funext j i; exact congrArg (x.2 j) (Equiv.symm_apply_apply ..))

def energy (s : Record m) : ℕ := ∑j : Slot m,cost s.1 (s.2 j)

private theorem named_cost (c : CNF.Clause (Fin 1)) (h:c=clause) (b : Bool) (p : Row) :
    Energy.row c (bits b) (fun j=>p (port c h j))=cost b p := by subst c; rfl

theorem physical_energy (s : Record m) : Energy.value (formula m) (physical m s)=energy s :=
  Finset.sum_congr rfl (fun j _=>named_cost _ (slot_clause j) _ _)

def base (m : ℕ) (b : Bool) : Record m := (b,fun _=>extendRow clause (bits b))

private theorem ground_row (b : Bool) : cost b (extendRow clause (bits b))=0 :=
  (Energy.row_zero ..).mpr (preferred_model _ _ (clause_true _))

theorem physical_base (m : ℕ) (b : Bool) : physical m (base m b)=ground m b := by
  refine Prod.ext ?_ ?_
  · rfl
  funext j i
  have transfer (c : CNF.Clause (Fin 1)) (eq:c=clause) (z : Local c.length) :
      extendRow clause (bits b) (port c eq z)=extendRow c (bits b) z := by subst c; rfl
  exact transfer _ (slot_clause j) i

inductive Op (m : ℕ) where
  | source (b : Bool)
  | paint (j : Slot m) (i : Local 2) (v : Palette)

def step (s : Record m) : Op m→Record m
  | .source b=>(b,s.2)
  | .paint j i v=>(s.1,Function.update s.2 j (Function.update (s.2 j) i v))

theorem physical_source (s : Record m) (b : Bool) :
    physical m (step s (.source b))=(bits b,(physical m s).2) := rfl

theorem physical_paint (s : Record m) (j : Slot m) (i : Local ((formula m).get j).length) (v : Palette) :
    let x:=physical m s
    physical m (step s (.paint j (port _ (slot_clause j) i) v))=
      (x.1,Function.update x.2 j (Function.update (x.2 j) i v)) := by
  dsimp only
  refine Prod.ext ?_ ?_
  · rfl
  funext l z
  by_cases eq:l=j
  · subst l
    change (Function.update s.2 j _ j) (port _ _ z)=(Function.update (physical m s).2 j _ j) z
    simp only [Function.update_self]
    by_cases eq:z=i
    · subst z; simp
    · rw [Function.update_of_ne ((port _ (slot_clause j)).injective.ne eq),Function.update_of_ne eq]
      rfl
  · change (Function.update s.2 j _ l) (port _ _ z)=(Function.update (physical m s).2 j _ l) z
    rw [Function.update_of_ne eq,Function.update_of_ne eq]
    rfl

/-- Original-state asynchronous writes, including arbitrary replacement
of any one three-valued private palette site. -/
inductive Single (x : State (formula m)) : State (formula m) → Prop where
  | source (b : Bool) : Single x (bits b,x.2)
  | paint (j : Slot m) (i : Local ((formula m).get j).length) (v : Palette) :
    Single x (x.1,Function.update x.2 j (Function.update (x.2 j) i v))

theorem single_iff (x y : State (formula m)) : Single x y ↔
    ∃o : Op m,physical m (step ((physical m).symm x) o)=y := by
  constructor
  · intro adj
    cases adj with
    | source b=>exact ⟨.source b,by rw [physical_source,Equiv.apply_symm_apply]⟩
    | paint j i v=>exact ⟨.paint j (port _ (slot_clause j) i) v,by rw [physical_paint,Equiv.apply_symm_apply]⟩
  · rintro ⟨o,rfl⟩
    cases o with
    | source b=>rw [physical_source,Equiv.apply_symm_apply]; exact .source b
    | paint j i v=>
      let wire:=port _ (slot_clause j)
      have e : wire (wire.symm i)=i:=wire.apply_symm_apply i
      rw [←e,physical_paint,Equiv.apply_symm_apply]
      exact .paint j _ v

theorem single_reverse {x y : State (formula m)} (h : Single x y) : Single y x := by
  cases h with
  | source b=>
    have name:bits (x.1 0)=x.1 := funext fun j=>congrArg x.1 (Subsingleton.elim (0:Fin 1) j)
    simpa only [name,Prod.mk.eta] using (@Single.source m (bits b,x.2) (x.1 0))
  | paint j i v=>
    have undo:=@Single.paint m (x.1,Function.update x.2 j (Function.update (x.2 j) i v)) j i (x.2 j i)
    simpa only [Function.update_self,Function.update_idem,Function.update_eq_self,Prod.mk.eta] using undo

def finish (s : Record m) : List (Op m)→Record m
  | []=>s
  | o::os=>finish (step s o) os

/-- Includes the initial and final configurations and every intervening single-site update. -/
def peak (s : Record m) : List (Op m)→ℕ
  | []=>energy s
  | o::os=>max (energy s) (peak (step s o) os)

theorem flip_sum (p : Bank m) : 2*m≤energy (false,p)+energy (true,p) := by
  have h:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Slot m))) (fun j _=>paired_cost (p j))
  simpa [energy,Finset.sum_add_distrib,formula,Nat.mul_comm] using h

private theorem tight {α : Type*} [Fintype α] (f : α→ℕ) (b : ℕ)
    (lower : ∀i,b≤f i) (upper : (∑i,f i)≤Fintype.card α*b) (j : α) : f j=b := by
  apply le_antisymm _ (lower j)
  by_contra! high
  have gap:=Finset.sum_lt_sum (s:=Finset.univ) (fun i _=>lower i) ⟨j,Finset.mem_univ _,high⟩
  exact (Nat.not_lt.mpr upper) (by simpa using gap)

private theorem crossing (p : Bank m) (off : energy (false,p)≤m) (on_ : energy (true,p)≤m) :
    ∀j,p j=common := by
  have pair (j : Slot m) : cost false (p j)+cost true (p j)=2 := by
    apply tight _ 2 (fun i=>paired_cost (p i))
    rw [Finset.sum_add_distrib,slot_count]
    change energy (false,p)+energy (true,p)≤m*2
    omega
  have nonzero (j : Slot m) : 1≤cost false (p j) := by
    by_contra! h
    have z:cost false (p j)=0:=by omega
    have e:=preferred_unique _ _ _ ((Energy.row_zero ..).mp z)
    have total:=pair j
    rw [z,e,wrong_false] at total
    contradiction
  have low (j : Slot m) : cost false (p j)=1 :=
    tight _ 1 nonzero (by simpa only [slot_count,Nat.mul_one] using off) j
  intro j
  exact shared_only _ (low j) (by have a:=pair j; rw [low] at a; omega)

private def Locked (s : Record m) := s.1=true → ∀j,s.2 j=common

private theorem still_locked (s : Record m) (o : Op m) (before : energy s≤m) (after : energy (step s o)≤m)
    (locked : Locked s) : Locked (step s o) := by
  obtain ⟨b,p⟩:=s
  cases o with
  | source v=>
    intro yes
    change v=true at yes
    subst v
    cases b with
    | false=>exact crossing p before after
    | true=>exact locked rfl
  | paint j i v=>
    intro yes
    change b=true at yes
    subst b
    let u:=Function.update p j (Function.update (p j) i v)
    have pAll : ∀j,p j=common:=locked rfl
    change ∀l,u l=common
    have rest (l : Slot m) (other:l≠j) : u l=common :=
      (Function.update_of_ne other ..).trans (pAll l)
    have one : cost true (u j)≤1 := by
      by_contra! high
      have atLeast (l : Slot m) : 1≤cost true (u l) := by
        by_cases eq:l=j
        · subst l; omega
        · rw [rest l eq,shared_cost.2]
      have z:=tight (fun l=>cost true (u l)) 1 atLeast (by simpa only [slot_count,Nat.mul_one] using after) j
      omega
    intro l
    by_cases eq:l=j
    · subst l
      change Function.update p j _ j=common
      rw [Function.update_self,pAll j]
      apply isolated
      simpa only [u,Function.update_self,pAll j] using one
    · exact rest _ eq

private theorem start_le (s : Record m) (os : List (Op m)) : energy s≤peak s os := by
  cases os with | nil=>rfl | cons o os=>exact le_max_left ..

private theorem invariant (s : Record m) (os : List (Op m)) (start : Locked s) (small : peak s os≤m) :
    Locked (finish s os) := by
  induction os generalizing s with
  | nil=>exact start
  | cons o os ih=>
    obtain ⟨a,b⟩:=max_le_iff.mp small
    exact ih _ (still_locked s o a ((start_le _ _).trans b) start) b

/-- At the last shared flip, a path confined to energy at most m would
have to use the same energy-one palette in every clause. On the true
side this palette cannot move without paying another unit. -/
theorem barrier (m : ℕ) (positive : 0<m) (os : List (Op m))
    (arrives : finish (base m false) os=base m true) : m+1≤peak (base m false) os := by
  by_contra! low
  have never:=invariant (base m false) os (by intro no; contradiction) (by omega)
  rw [arrives] at never
  let j:Slot m:=⟨0,by simpa [formula] using positive⟩
  have same:=never rfl j
  change extendRow clause (bits true)=common at same
  have z:=ground_row true
  rw [same,shared_cost.2] at z
  contradiction

private theorem physical_forward (positive : 0<m) (u : Fin (d+1)→State (formula m))
    (first : u 0=ground m false) (last : u (Fin.last d)=ground m true)
    (adj : ∀j : Fin d,Single (u j.castSucc) (u j.succ)) :
    ∃j,m+1≤Energy.value (formula m) (u j) := by
  by_contra! low
  let z (i : Fin (d+1)):=(physical m).symm (u i)
  have ok (i : Fin (d+1)) : energy (z i)≤m := by
    have eq:=physical_energy (z i)
    change Energy.value _ (physical m ((physical m).symm (u i)))=_ at eq
    rw [Equiv.apply_symm_apply] at eq
    have l:=low i
    omega
  have all_ (i : Fin (d+1)) : Locked (z i) := by
    induction i using Fin.induction with
    | zero=>
      have origin : z 0=base m false := by simp [z,first,←physical_base]
      rw [origin]; intro no; contradiction
    | succ j ih=>
      obtain ⟨o,hit⟩:=(single_iff ..).mp (adj j)
      have next : step (z j.castSucc) o=z j.succ :=
        (physical m).injective (hit.trans ((physical m).apply_symm_apply _).symm)
      rw [←next]
      exact still_locked _ _ (ok _) (by rw [next]; exact ok _) ih
  have stop : z (Fin.last d)=base m true := by simp [z,last,←physical_base]
  have q:=all_ (Fin.last d)
  rw [stop] at q
  let j:Slot m:=⟨0,by simpa [formula] using positive⟩
  have e := q rfl j
  change extendRow clause (bits true)=common at e
  have zero:=ground_row true
  rw [e,shared_cost.2] at zero
  contradiction

/-- Every path of single-site updates in the original spin space, in
either direction, visits an actual configuration of the stated energy. -/
theorem physical_path (positive : 0<m) (b : Bool) (u : Fin (d+1)→State (formula m))
    (first : u 0=ground m b) (last : u (Fin.last d)=ground m (!b))
    (adj : ∀j : Fin d,Single (u j.castSucc) (u j.succ)) :
    ∃j,m+1≤Energy.value (formula m) (u j) := by
  cases b with
  | false=>exact physical_forward positive u first last adj
  | true=>
    obtain ⟨j,h⟩:=physical_forward positive (fun i=>u i.rev)
      (by simpa only [Fin.rev_zero] using last) (by simpa only [Fin.rev_last] using first)
      (fun j=>by simpa only [Fin.rev_castSucc,Fin.rev_succ] using single_reverse (adj j.rev))
    exact ⟨j.rev,h⟩

abbrev Edit := Local 2 × Palette

private def localRun (h : Row) : List Edit→Row
  | []=>h
  | (i,v)::es=>localRun (Function.update h i v) es

private def localPeak (b : Bool) (h : Row) : List Edit→ℕ
  | []=>cost b h
  | (i,v)::es=>max (cost b h) (localPeak b (Function.update h i v) es)

def prepare : List Edit := [(.inl 0,1),(.inr (0,0),0),(.inl 1,1),(.inr (1,0),0),(.inr (1,1),2)]
def release : List Edit := [(.inr (0,1),0),(.inr (0,0),2),(.inl 0,0)]

private theorem prepared :
    localRun (extendRow clause (bits false)) prepare=common ∧
    localPeak false (extendRow clause (bits false)) prepare≤2 := by decide +kernel
private theorem released :
    localRun common release=extendRow clause (bits true) ∧ localPeak true common release≤2 := by decide +kernel

private theorem finish_append (s : Record m) (xs ys : List (Op m)) :
    finish s (xs++ys)=finish (finish s xs) ys := by
  induction xs generalizing s with | nil=>rfl | cons o os ih=>exact ih _

private theorem peak_append (s : Record m) (xs ys : List (Op m)) (a:peak s xs≤k) (b:peak (finish s xs) ys≤k) :
    peak s (xs++ys)≤k := by
  induction xs generalizing s with
  | nil=>exact b
  | cons o os ih=>
    obtain ⟨lo,rec⟩:=max_le_iff.mp a
    exact max_le lo (ih (step s o) rec b)

private def writes (j : Slot m) (es : List Edit) := es.map (fun (i,v)=>Op.paint j i v)

private theorem writes_finish (p : Bank m) (b : Bool) (j : Slot m) (es : List Edit) :
    finish (b,p) (writes j es)=(b,Function.update p j (localRun (p j) es)) := by
  induction es generalizing p with
  | nil=>simp [finish,writes,localRun]
  | cons e es ih=>
    obtain ⟨i,v⟩:=e
    simp only [writes,List.map_cons,finish,step,localRun]
    have h:=ih (Function.update p j (Function.update (p j) i v))
    simpa only [writes,Function.update_self,Function.update_idem] using h

private theorem all_small (p : Bank m) (b : Bool) (ok : ∀j,cost b (p j)≤1) : energy (b,p)≤m := by
  simpa [energy,formula] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>ok j)

private theorem one_active (p : Bank m) (b : Bool) (j : Slot m) (lo : cost b (p j)≤2)
    (rest : ∀i,i≠j→cost b (p i)≤1) : energy (b,p)≤m+1 := by
  calc
    _ ≤ ∑i : Slot m, (1+(if i=j then 1 else 0):ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases eq:i=j
      · subst i; simpa using lo
      · simpa [eq] using rest i eq
    _ = _ := by simp [Finset.sum_add_distrib,formula]

private theorem writes_peak (p : Bank m) (b : Bool) (j : Slot m) (es : List Edit)
    (lo : localPeak b (p j) es≤2) (rest : ∀i,i≠j→cost b (p i)≤1) :
    peak (b,p) (writes j es)≤m+1 := by
  induction es generalizing p with
  | nil=>exact one_active p b j lo rest
  | cons e es ih=>
    obtain ⟨i,v⟩:=e
    obtain ⟨now,later⟩:=max_le_iff.mp lo
    apply max_le (one_active p b j now rest)
    apply ih
    · simpa only [Function.update_self] using later
    · intro l other; simpa only [Function.update_of_ne other] using rest l other

private def painted (p : Bank m) (js : List (Slot m)) (target : Row) : Bank m :=
  fun i=>if i∈js then target else p i

private def sweep (js : List (Slot m)) (es : List Edit) := js.flatMap (fun j=>writes j es)

private theorem sweep_spec (b : Bool) (initial goal : Row) (es : List Edit)
    (route : localRun initial es=goal) (bound : localPeak b initial es≤2) (last_ok : cost b goal≤1)
    (js : List (Slot m)) (distinct : js.Nodup) (p : Bank m) (small : ∀i,cost b (p i)≤1)
    (fresh : ∀i∈js,p i=initial) :
    finish (b,p) (sweep js es)=(b,painted p js goal) ∧ peak (b,p) (sweep js es)≤m+1 := by
  induction js generalizing p with
  | nil=>
    refine ⟨?_,(all_small p b small).trans (Nat.le_succ _)⟩
    change (b,p)=(b,painted p [] goal)
    exact Prod.ext rfl (by funext i; simp [painted])
  | cons j js ih=>
    obtain ⟨absent,nodup⟩:=List.nodup_cons.mp distinct
    let next:=Function.update p j goal
    have s (l) : cost b (next l)≤1 := by
      by_cases eq:l=j
      · subst l; simpa [next] using last_ok
      · simpa [next,eq] using small l
    have untouched (l) (hl:l∈js) : next l=initial := by
      have other:l≠j:=fun eq=>absent (eq ▸ hl)
      simpa [next,other] using fresh l (List.mem_cons_of_mem _ hl)
    obtain ⟨arrive,rest⟩:=ih nodup next s untouched
    have j0:=fresh j List.mem_cons_self
    have moved : finish (b,p) (writes j es)=(b,next) := by rw [writes_finish,j0,route]
    constructor
    · change finish (b,p) (writes j es++sweep js es)=(b,painted p (j::js) goal)
      rw [finish_append,moved,arrive]
      refine Prod.ext rfl ?_
      funext i
      by_cases eq:i=j
      · subst i; simp [painted,next]
      · simp [painted,next,eq]
    · apply peak_append
      · exact writes_peak p b j es (j0 ▸ bound) (fun i _=>small i)
      · simpa only [moved] using rest

/-- Prepare each private row, change the shared assignment once, then
finish each row. Every instruction changes at most one physical site. -/
def route (m : ℕ) : List (Op m) :=
  let js:=List.finRange (formula m).length
  sweep js prepare ++ .source true :: sweep js release

theorem route_spec (m : ℕ) : finish (base m false) (route m)=base m true ∧
    peak (base m false) (route m)≤m+1 := by
  let js:=List.finRange (formula m).length
  let gf:=extendRow clause (bits false)
  let gt:=extendRow clause (bits true)
  have rows (h : Row) (old : Bank m) : painted old js h=fun _=>h := by funext j; simp [painted,js]
  obtain ⟨a,b⟩:=sweep_spec false gf common prepare prepared.1 prepared.2 shared_cost.1.le
    js (List.nodup_finRange _) (fun _=>gf) (fun _=>(ground_row false).le.trans (by decide)) (fun _ _=>rfl)
  obtain ⟨c,d⟩:=sweep_spec true common gt release released.1 released.2 ((ground_row true).le.trans (by decide))
    js (List.nodup_finRange _) (fun _=>common) (fun _=>shared_cost.2.le) (fun _ _=>rfl)
  rw [rows] at a c
  change finish (false,fun _ : Slot m=>gf) (sweep js prepare++Op.source true::sweep js release)=_ ∧ _
  refine ⟨by rw [finish_append,a]; exact c,?_⟩
  apply peak_append _ _ _ b
  rw [a]
  exact max_le ((all_small _ _ (fun _=>shared_cost.1.le)).trans (Nat.le_succ _)) d

theorem route_length (m : ℕ) : (route m).length=8*m+1 := by
  have len (js : List (Slot m)) (es : List Edit) : (sweep js es).length=js.length*es.length := by
    induction js with
    | nil=>simp [sweep]
    | cons j js ih=>simp [sweep,writes,List.length_flatMap,Nat.add_mul] at *; omega
  simp only [route,List.length_append,List.length_cons,len,List.length_finRange]
  have ps : prepare.length=5:=rfl
  have rs : release.length=3:=rfl
  simp [ps,rs,formula]; omega

theorem sharp (m : ℕ) (positive : 0<m) : peak (base m false) (route m)=m+1 :=
  (route_spec m).2.antisymm (barrier m positive _ (route_spec m).1)

theorem empty : finish (base 0 false) (route 0)=base 0 true ∧ peak (base 0 false) (route 0)=0 := by
  exact ⟨(route_spec 0).1,by decide⟩

end PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Barrier
