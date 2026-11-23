import PhysicalPnp.ParityTrellisSearchStep

/-! Executable minimum-weight decoding in the input column order. The sparse
bank keeps only prefixes with viable suffixes. The witness contains one bit
per public item in its original order. -/
namespace PhysicalPnp.ParityTrellisSearch

open ParityMinimum (Bits Result cost syndrome)
open ParityCutRank (word Space)

structure Report (t k : ℕ) where
  rows : List (Entry t k)
  entries : ℕ
  attempts : ℕ
  plans : ℕ

def layers (C : Fin t→Bits k) (w : Fin t→ℕ) (goal : Space k) : ℕ→Report t k
  | 0 =>
    let bank := start C goal (after t 0)
    ⟨bank,bank.length,0,1⟩
  | d+1 =>
    let prev := layers C w goal d
    if h : d<t then
      let next := advance C w goal ⟨d,h⟩ (after t (d+1)) prev.rows
      ⟨next,prev.entries+next.length,prev.attempts+2*prev.rows.length,prev.plans+1⟩
    else prev

/-- Materialize the public columns, weights and target before the first layer. -/
def report (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (d : ℕ) :=
  let columns := Vector.ofFn (fun i=>Vector.ofFn (C i))
  let weights := Vector.ofFn w
  let target := Vector.ofFn (word k y)
  layers (fun i j=>columns[i.val][j.val]) (fun i=>weights[i.val]) (fun i=>target[i.val]) d

theorem report_eq (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (d : ℕ) :
    report C w y d=layers C w (word k y) d := by simp [report]

private theorem before_next (d : ℕ) (h : d<t) :
    before t (d+1)=insert (⟨d,h⟩ : Fin t) (before t d) := by
  ext i; simp [before,Fin.ext_iff]; omega

private theorem after_prev (d : ℕ) (h : d<t) :
    after t d=insert (⟨d,h⟩ : Fin t) (after t (d+1)) := by
  ext i; simp [after,Fin.ext_iff]; omega

theorem layer_correct (C : Fin t→Bits k) (w : Fin t→ℕ) (goal : Space k) (d : ℕ) (limit : d≤t) :
    Correct C w goal (before t d) (after t d) (layers C w goal d).rows := by
  induction d with
  | zero =>
    have no : before t 0=∅ := by simp [before]
    rw [no]
    exact start_correct C w goal _
  | succ d ih =>
    have h : d<t := by omega
    have old := ih (by omega)
    rw [after_prev d h] at old
    rw [before_next d h,layers,dif_pos h]
    exact advance_correct C w goal ⟨d,h⟩ _ _ (by simp [before]) (by simp [after]) _ old

theorem layer_card (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (d : ℕ) (limit : d≤t) :
    (report C w y d).rows.length=(live C (word k y) d).card := by
  rw [report_eq]
  let rows := (layers C w (word k y) d).rows
  have h := layer_correct C w (word k y) d limit
  have eq : (rows.map Entry.key).toFinset=live C (word k y) d := by
    ext s
    rw [List.mem_toFinset,List.mem_map,live_iff]
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨sub,key,_,future⟩ := h.sound r hr
      exact ⟨⟨r.used,sub,key.symm⟩,future⟩
    · rintro ⟨⟨U,sub,rfl⟩,future⟩
      obtain ⟨r,hr,key,_⟩ := h.least U sub future
      exact ⟨r,hr,key⟩
  rw [←eq,List.toFinset_card_of_nodup h.unique,List.length_map]

def mask (S : Finset (Fin t)) : Bits t := fun i=>decide (i∈S)
def active (e : Bits t) := Finset.univ.filter (fun i=>e i)

theorem word_syndrome (C : Fin t→Bits k) (e : Bits t) :
    word k (syndrome C e)=vectorSum C (active e) := by
  have eq : ParityBasis.masked C Finset.univ=C := by funext i; simp [ParityBasis.masked]
  rw [ParityCutRank.syndrome_map,←eq]
  simpa only [eq] using selection_map C Finset.univ e

theorem support_cost (w : Fin t→ℕ) (e : Bits t) : weightSum w (active e)=cost w e := by
  simp [weightSum,active,Finset.sum_filter,cost]

@[simp] theorem active_mask (S : Finset (Fin t)) : active (mask S)=S := by ext i; simp [active,mask]

private theorem final_correct (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) :
    Correct C w (word k y) Finset.univ ∅ (report C w y t).rows := by
  have full : before t t=Finset.univ := by ext i; simp [before,i.isLt]
  have empty : after t t=∅ := by ext i; simp [after,i.isLt]
  rw [report_eq,←full,←empty]
  exact layer_correct C w _ t le_rfl

private theorem reaches_empty (C : Fin t→Bits k) (s : Space k) : Reaches C ∅ s ↔ s=0 := by
  constructor
  · rintro ⟨q,sub,rfl⟩
    rw [Finset.subset_empty.mp sub]
    simp [vectorSum]
  · rintro rfl
    exact ⟨∅,by simp,by simp [vectorSum]⟩

def result (r : Entry t k) : Result t :=
  ⟨r.price,List.ofFn (mask r.used),by simp⟩

@[simp] theorem read_result (r : Entry t k) : (result r).read=mask r.used := by
  funext i; simp [result,Result.read]

def search (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) : Option (Result t) :=
  ((report C w y t).rows.argmin Entry.price).map result

theorem sound (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (r : Result t)
    (hit : search C w y=some r) : syndrome C r.read=y ∧ r.cost=cost w r.read := by
  obtain ⟨q,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
  have h := final_correct C w y
  obtain ⟨_,key,price,future⟩ := h.sound q (List.argmin_mem chosen)
  have accepted := sub_eq_zero.mp ((reaches_empty ..).mp future)
  rw [read_result]
  exact ⟨(word k).injective (by rw [word_syndrome,active_mask,←key,accepted]),
    by rw [←support_cost,active_mask];exact price⟩

private theorem feasible_entry (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (e : Bits t)
    (feasible : syndrome C e=y) : ∃r∈(report C w y t).rows,r.price≤cost w e := by
  have eq : vectorSum C (active e)=word k y := by rw [←word_syndrome,feasible]
  have future : Reaches C ∅ (word k y-vectorSum C (active e)) := (reaches_empty ..).mpr (by rw [eq,sub_self])
  obtain ⟨q,mem,_,low⟩ := (final_correct C w y).least _ (Finset.subset_univ _) future
  exact ⟨q,mem,low.trans_eq (support_cost w e)⟩

theorem complete (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (e : Bits t)
    (feasible : syndrome C e=y) : ∃r,search C w y=some r := by
  obtain ⟨q,hq,_⟩ := feasible_entry C w y e feasible
  unfold search
  cases h : (report C w y t).rows.argmin Entry.price with
  | some r => exact ⟨result r,rfl⟩
  | none => rw [List.argmin_eq_none.mp h] at hq;contradiction

theorem optimal (C : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (r : Result t)
    (hit : search C w y=some r) (e : Bits t) (feasible : syndrome C e=y) : r.cost≤cost w e := by
  obtain ⟨winner,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨q,mem,price⟩ := feasible_entry C w y e feasible
  exact (List.le_of_mem_argmin mem chosen).trans price

end PhysicalPnp.ParityTrellisSearch
