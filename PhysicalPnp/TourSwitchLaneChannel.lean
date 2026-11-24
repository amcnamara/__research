import PhysicalPnp.TourSwitchSATSuccessor
import PhysicalPnp.TourSwitchMergeWalk
import PhysicalPnp.TourSwitchLayers
import PhysicalPnp.TourSwitchRawBranch
import PhysicalPnp.TourSwitchPresentation
import PhysicalPnp.TourSwitchChartAddress
import Mathlib.Data.Fintype.Perm

/-! One deterministic message crosses the cut between two fixed layers. Its
sender sees the entire first permutation and its receiver knows the entire
second permutation. They must decide the tour on every input without error.
Only the message value can carry information across this cut. -/
namespace PhysicalPnp.TourSwitchLaneChannel

open Equiv Equiv.Perm
abbrev LanePerm (k : ℕ) := Perm (Fin k)
def Tour (p r : LanePerm k) : Prop := (r*p).IsCycleOn Set.univ

/-- Make a full lane cycle with the specified directed edge by conjugating
rotation with a transposition that fixes its source. -/
theorem cycle_through (hk : 2≤k) (j i : Fin k) (ne : j≠i) :
    ∃c : LanePerm k,c.IsCycleOn Set.univ ∧ c j=i := by
  let s := finRotate k
  let t := Equiv.swap (s j) i
  have moved : s j≠j := Equiv.Perm.mem_support.mp (by
    rw [show s.support=(Finset.univ : Finset (Fin k)) from support_finRotate_of_le hk]; simp)
  have fix : t j=j := Equiv.swap_apply_of_ne_of_ne moved.symm ne
  have inverse : t⁻¹ j=j := t.symm_apply_eq.mpr fix.symm
  refine ⟨t*s*t⁻¹,?_,?_⟩
  · simpa [s,t.surjective.range_eq] using
      (TourSwitchSAT.rotation_cycle k).conj (g:=t)
  · rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,inverse]
    exact Equiv.swap_apply_left ..

theorem separate (hk : 2≤k) {p q : LanePerm k} (hne : p≠q) :
    ∃r : LanePerm k,Tour p r ∧ ¬Tour q r := by
  obtain ⟨i,hi⟩ : ∃i,p i≠q i := by
    by_contra! h
    exact hne (Equiv.ext h)
  let j := p.symm (q i)
  have ne : j≠i := fun eq=>hi ((p.symm_apply_eq.mp eq).symm)
  obtain ⟨c,full,edge⟩ := cycle_through hk j i ne
  refine ⟨c*p⁻¹,by simpa [Tour,mul_assoc] using full,?_⟩
  intro bad
  have fixed : ((c*p⁻¹)*q) i=i := edge
  have same := bad.2 (Set.mem_univ i) (Set.mem_univ j)
  exact ne (same.eq_of_left fixed).symm

def Exact (send : LanePerm k→Γ) (read : Γ→LanePerm k→Bool) : Prop :=
  ∀p r,read (send p) r=true ↔ Tour p r

theorem sender_injective (hk : 2≤k) {send : LanePerm k→Γ} {read : Γ→LanePerm k→Bool}
    (exact_ : Exact send read) : Function.Injective send := by
  intro p q eq
  by_contra different
  obtain ⟨r,yes,no_⟩ := separate hk different
  exact no_ ((exact_ q r).mp (eq ▸ (exact_ p r).mpr yes))

theorem alphabet_lower [Fintype Γ] (hk : 2≤k) {send : LanePerm k→Γ} {read : Γ→LanePerm k→Bool}
    (exact_ : Exact send read) : k.factorial≤Fintype.card Γ := by
  simpa only [Fintype.card_perm,Fintype.card_fin] using Fintype.card_le_of_injective send
    (sender_injective hk exact_)

/-- A public indexed reader writes each composed successor once, then uses
the existing bounded orbit test. The cost allows one lookup in each input
table plus a write per lane. These are random-access units. -/
def direct (p r : LanePerm k) : TourSwitchMerge.Meter Bool :=
  let tab := Vector.ofFn (fun i=>r (p i))
  let check := TourSwitchMerge.check tab
  ⟨check.value,check.work+3*k+1⟩

theorem direct_exact (k : ℕ) : Exact (Γ:=LanePerm k) id (fun p r=>(direct p r).value) :=
  fun p r=>TourSwitchMerge.check_spec _ (r*p) (fun _=>by simp [Vector.get,Equiv.Perm.mul_apply])

theorem direct_work (p r : LanePerm k) : (direct p r).work≤2*k^2+7*k+4 := by
  have h := TourSwitchMerge.check_work (Vector.ofFn (fun i=>r (p i)))
  unfold direct
  dsimp only
  nlinarith

theorem alphabet_iff (Γ : Type*) [Fintype Γ] (hk : 2≤k) :
    (∃ (send : LanePerm k→Γ) (read : Γ→LanePerm k→Bool),Exact send read) ↔
      k.factorial≤Fintype.card Γ := by
  constructor
  · rintro ⟨s,r,h⟩; exact alphabet_lower hk h
  · intro room
    classical
    have size : Fintype.card (LanePerm k)≤Fintype.card Γ := by simpa only [Fintype.card_perm,Fintype.card_fin] using room
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
    refine ⟨e,fun g r=>decide (∃p : LanePerm k,e p=g ∧ Tour p r),?_⟩
    intro p r
    simp [e.injective.eq_iff]

theorem bits_iff (hk : 2≤k) (h : ℕ) :
    (∃ (send : LanePerm k→Fin h→Bool) (read : (Fin h→Bool)→LanePerm k→Bool),Exact send read) ↔
      k.factorial≤2^h := by
  simpa using alphabet_iff (Fin h→Bool) hk

/-- A packet occupying h sites, each of alphabet size a, has at most a^h
distinguishable values in this explicit, noiseless channel. -/
theorem capacity [Fintype Γ] (hk : 2≤k) {send : LanePerm k→Fin h→Γ}
    {read : (Fin h→Γ)→LanePerm k→Bool} (exact_ : Exact send read) : k.factorial≤(Fintype.card Γ)^h := by
  simpa using alphabet_lower hk exact_

def layers (p r : LanePerm k) : Fin 2→LanePerm k := ![p,r]

theorem graph_iff (p r : LanePerm k) : (TourSwitchLayers.lift (layers p r)).IsCycleOn Set.univ ↔ Tour p r := by
  rw [TourSwitchLayers.tour_iff,TourSwitchLayers.lap_list]
  simp [layers,List.ofFn_succ,TourSwitchLayers.runList,Tour]


/-- Split the actual row-major square immediately after the first k rows. -/
def half (layer : Fin 2) (p : LanePerm k) : Word :=
  List.ofFn (fun z : Fin (k*(2*k)) =>
    let ij : Fin k × Fin (2*k) := finProdFinEquiv.symm z
    decide (ij.2=finProdFinEquiv (finRotate 2 layer,p ij.1)))

def file (p r : LanePerm k) : Word := half 0 p ++ half 1 r

@[simp] theorem half_length (l : Fin 2) (p : LanePerm k) : (half l p).length=2*k^2 := by
  simp [half]; ring

theorem file_length (p r : LanePerm k) : (file p r).length=4*k^2 := by simp [file]; ring

def matrix (p r : LanePerm k) : TourSwitchParse.Matrix (2*k) := fun i j=>
  decide (j=finProdFinEquiv (TourSwitchLayers.lift (layers p r) (finProdFinEquiv.symm i)))

private theorem ofPairs (f : Fin u × Fin v→α) :
    List.ofFn (fun t : Fin (u*v)=>f (finProdFinEquiv.symm t)) =
    (List.ofFn (fun i : Fin u=>List.ofFn (fun j : Fin v=>f (i,j)))).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have addr {h : i.val*v+j.val<u*v} : (⟨i.val*v+j.val,h⟩ : Fin (u*v))=finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*v+j.val=j.val+v*i.val
    ac_rfl
  rw [addr,Equiv.symm_apply_apply]

theorem file_spelling (p r : LanePerm k) : TourSwitchWord.encode (matrix p r)=file p r := by
  unfold TourSwitchWord.encode file half
  rw [ofPairs (fun ij=>matrix p r ij.1 ij.2)]
  have group := ofPairs (fun ij : Fin 2 × Fin k=>List.ofFn (fun j=>matrix p r (finProdFinEquiv ij) j))
  simp only [Equiv.apply_symm_apply] at group
  rw [group]
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.flatten_append]
  simp only [matrix,Equiv.symm_apply_apply,TourSwitchLayers.lift,layers,Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  exact congrArg₂ List.append
    (ofPairs (fun z : Fin k × Fin (2*k)=>decide (z.2=finProdFinEquiv (finRotate 2 0,p z.1)))).symm
    (ofPairs (fun z : Fin k × Fin (2*k)=>decide (z.2=finProdFinEquiv (finRotate 2 1,r z.1)))).symm

theorem file_tour (p r : LanePerm k) :
    TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*k) (file p r)) ↔ Tour p r := by
  rw [←file_spelling,TourSwitchWord.matrix_encode]
  let e : (Fin 2×Fin k) ≃ Fin (2*k) := finProdFinEquiv
  let s := TourSwitchLayers.lift (layers p r)
  have forced (v : LanePerm (2*k)) : TourSwitchParse.Cover (matrix p r) v ↔ v=e.permCongr s := by
    constructor
    · intro hv
      exact Equiv.ext fun i=>of_decide_eq_true (hv i)
    · rintro rfl i
      exact decide_eq_true rfl
  constructor
  · rintro ⟨v,ok,connected⟩
    rw [(forced v).mp ok] at connected
    exact (graph_iff p r).mp ((TourSwitchPresentation.conjugate_tour e s).mp connected)
  · intro good
    exact ⟨e.permCongr s,(forced _).mpr rfl,(TourSwitchPresentation.conjugate_tour e s).mpr
      ((graph_iff p r).mpr good)⟩

/-- The halves may be read with unrestricted local computation. The only
information supplied to the suffix side about the prefix is the message. -/
theorem raw_lower (hk : 2≤k) [Fintype Γ] (send : Word→Γ) (read : Γ→Word→Bool)
    (works : ∀p r : LanePerm k,read (send (half 0 p)) (half 1 r)=true ↔
      TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*k) (file p r))) :
    k.factorial≤Fintype.card Γ :=
  alphabet_lower hk (send:=fun p=>send (half 0 p)) (read:=fun g r=>read g (half 1 r))
    (fun p r=>(works p r).trans (file_tour p r))


private def offset (layer : Fin 2) (i j : Fin k) : Fin (k*(2*k)) :=
  finProdFinEquiv (i,finProdFinEquiv (finRotate 2 layer,j))

private def cell (layer : Fin 2) (raw : Array Bool) (i j : Fin k) :=
  raw[(offset layer i j).val]?.getD false

private theorem cell_half (layer : Fin 2) (p : LanePerm k) (i j : Fin k) :
    cell layer (half layer p).toArray i j=decide (j=p i) := by
  have at_ : (half layer p)[(offset layer i j).val]?=some (decide (j=p i)) := by
    simp only [half,List.getElem?_ofFn,Fin.is_lt,↓reduceDIte,Fin.eta]
    unfold offset
    simp only [Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq,true_and]
  simp only [cell,List.getElem?_toArray,at_,Option.getD_some]

private def findLane (hit : Fin k→Bool) (fallback : Fin k) : List (Fin k)→TourSwitchMerge.Meter (Fin k)
  | [] => ⟨fallback,0⟩
  | j::js => if hit j then ⟨j,1⟩ else
      let rest := findLane hit fallback js
      ⟨rest.value,rest.work+1⟩

private theorem findLane_exact (hit : Fin k→Bool) (default_ a : Fin k) (key : ∀j,hit j=true ↔ j=a)
    (js : List (Fin k)) (ha : a∈js) : (findLane hit default_ js).value=a := by
  induction js with
  | nil => simp at ha
  | cons j js ih =>
    by_cases h : hit j=true
    · simpa only [findLane,if_pos h] using (key _).mp h
    · have ne : j≠a := fun e=>h ((key _).mpr e)
      simp [findLane,h,ih ((List.mem_cons.mp ha).resolve_left ne.symm)]

private theorem findLane_bound (hit : Fin k→Bool) (i : Fin k) (js : List (Fin k)) :
    (findLane hit i js).work≤js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => by_cases h : hit j=true <;> simp [findLane,h,ih]

/-- Read the destination of each lane from its one-hot row. The counter is
the actual number of probed adjacency cells. -/
def table (k : ℕ) (layer : Fin 2) (raw : Word) : TourSwitchMerge.Meter (TourSwitchMerge.Table k) :=
  let data := raw.toArray
  let choices := List.finRange k
  let rows := Vector.ofFn (fun i=>findLane (cell layer data i) i choices)
  ⟨rows.map (·.value),∑i : Fin k,rows[i.val].work⟩

theorem table_half (layer : Fin 2) (p : LanePerm k) :
    TourSwitchMerge.Stores (table k layer (half layer p)).value p := by
  intro i
  change (table k layer (half layer p)).value[i.val]=p i
  simp only [table,Vector.getElem_map,Vector.getElem_ofFn,Fin.eta]
  exact findLane_exact (cell layer (half layer p).toArray i) i (p i) (fun j=>by simp [cell_half]) _ (List.mem_finRange _)

theorem table_reads (k : ℕ) (layer : Fin 2) (w : Word) : (table k layer w).work≤k^2 := by
  unfold table
  simp only [Vector.getElem_ofFn,Fin.eta]
  calc
    _ ≤ ∑ _ : Fin k,k := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [List.length_finRange] using findLane_bound (cell layer w.toArray i) i (List.finRange k)
    _ = _ := by simp [pow_two]

/-- Invalid local lookup tables may receive the default permutation. The
protocol's correctness is required on the permutation-graph family. -/
def unpack (k : ℕ) (layer : Fin 2) (w : Word) : LanePerm k :=
  (TourSwitchChart.checked (table k layer w).value).getD 1

theorem unpack_half (layer : Fin 2) (p : LanePerm k) : unpack k layer (half layer p)=p := by
  let v := (table k layer (half layer p)).value
  have eq : TourSwitchChart.imageAt v=p := funext (table_half layer p)
  obtain ⟨q,found⟩ := TourSwitchChart.checked_exists v (eq ▸ p.bijective)
  have result : q=p := Equiv.ext (fun i=>(TourSwitchChart.checked_spec v found i).trans (congrFun eq i))
  change (TourSwitchChart.checked v).getD 1=p
  simp [found,result]

theorem raw_alphabet_iff (Γ : Type*) [Fintype Γ] (hk : 2≤k) :
    (∃ (send : Word→Γ) (read : Γ→Word→Bool),∀p r : LanePerm k,
      read (send (half 0 p)) (half 1 r)=true ↔
        TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*k) (file p r))) ↔
      k.factorial≤Fintype.card Γ := by
  constructor
  · rintro ⟨s,a,ok⟩; exact raw_lower hk s a ok
  · intro room
    obtain ⟨s,a,ok⟩ := (alphabet_iff Γ hk).mpr room
    refine ⟨s ∘ unpack k 0,fun g raw=>a g (unpack k 1 raw),fun p r=>?_⟩
    simp only [Function.comp_apply,unpack_half,file_tour]
    exact ok p r

/-- A reader holding both raw halves converts them to indexed arrays, scans
the lane rows, materializes their composition and checks its orbit. Costs
allow indexed reads/writes, numeric index arithmetic and list operations.
The indexed bound applies to the promised permutation files. -/
def scan (k : ℕ) (left right : Word) : TourSwitchMerge.Meter Bool :=
  let a := table k 0 left
  let b := table k 1 right
  let joined := Vector.ofFn (fun i=>b.value.get (a.value.get i))
  let orbit := TourSwitchMerge.check joined
  ⟨orbit.value,orbit.work+32*(a.work+b.work)+4*(left.length+right.length)+30*(k+1)⟩

theorem scan_file (p r : LanePerm k) :
    (scan k (half 0 p) (half 1 r)).value=true ↔
      TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*k) (file p r)) := by
  rw [file_tour]
  apply TourSwitchMerge.check_spec _ (r*p)
  intro i
  change (Vector.ofFn (fun j=>(table k 1 (half 1 r)).value.get ((table k 0 (half 0 p)).value.get j)))[i.val]=r (p i)
  simp only [Vector.getElem_ofFn,Fin.eta]
  exact (table_half 1 r ((table k 0 (half 0 p)).value.get i)).trans (congrArg r (table_half 0 p i))

theorem scan_work (k : ℕ) (left right : Word) :
    (scan k left right).work ≤ 4*(left.length+right.length)+66*k^2+34*k+33 := by
  have a := table_reads k 0 left
  have b := table_reads k 1 right
  have orbit := TourSwitchMerge.check_work (Vector.ofFn fun i=>
    (table k 1 right).value.get ((table k 0 left).value.get i))
  unfold scan
  dsimp only
  nlinarith

set_option exponentiation.threshold 800 in
set_option maxRecDepth 2048 in
theorem hundred_bits (h : ℕ) :
    (∃ (send : LanePerm 100→Fin h→Bool) (read : (Fin h→Bool)→LanePerm 100→Bool),Exact send read) ↔
      525≤h := by
  rw [bits_iff (by decide : 2≤100)]
  have lo : 2^524<Nat.factorial 100 := by decide +kernel
  have hi : Nat.factorial 100≤2^525 := by decide +kernel
  constructor
  · intro possible
    by_contra! short
    exact (not_lt_of_ge (possible.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt_succ short)))) lo
  · intro enough
    exact hi.trans (Nat.pow_le_pow_right (by decide : 0<2) enough)

end PhysicalPnp.TourSwitchLaneChannel
