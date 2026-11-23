import PhysicalPnp.ClauseLocalBlocksTable

/-! Entry point for raw metered preparation. The parser is charged on the
original bit word; packing compares its decoded natural names. A grouped
scope comparison after the width test involves at most three dense names.
The bound counts list and word operations, including numerical name
comparisons. It is separate from the verifier's one-tape transition clock. -/
namespace PhysicalPnp.ClauseLocalBlocks
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)
open ClauseLocalAffine (Block)
open SpectralRawFormula (Packed)
open private unique unique_value unique_work from PhysicalPnp.ClauseWalshTemplateCost

private def bucketMeter (s : Finset (Fin n)) : List (Tagged n)→Meter (Formula n)
  | [] => ⟨[],1⟩
  | t::ts =>
    let rest := bucketMeter s ts
    ⟨if t.1=s then t.2::rest.value else rest.value,rest.work+4⟩

private theorem bucket_value (s : Finset (Fin n)) (ts : List (Tagged n)) :
    (bucketMeter s ts).value=bucket ts s := by
  induction ts with
  | nil => rfl
  | cons t ts ih => by_cases eq : t.1=s <;> simp [bucketMeter,bucket,eq] at ih ⊢ <;> exact ih

private theorem bucket_work (s : Finset (Fin n)) (ts : List (Tagged n)) :
    (bucketMeter s ts).work=1+4*ts.length := by
  induction ts with | nil => rfl | cons t ts ih => simp [bucketMeter,ih]; omega

private theorem fiber_literals (F : Formula n) (s : Finset (Fin n)) : literals (fiber F s)≤literals F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    by_cases eq : scope c=s <;> simp [fiber,literals,eq] at ih ⊢ <;> omega

private def assemble (ts : List (Tagged n)) : List (Finset (Fin n))→Meter (List (Block n))
  | [] => ⟨[],1⟩
  | s::ss =>
    let tail := assemble ts ss
    if small : s.card≤3 then
      let b := bucketMeter s ts
      let k := buildMeter s small b.value
      ⟨k.value::tail.value,tail.work+b.work+k.work+s.card+3⟩
    else ⟨tail.value,tail.work+s.card+1⟩

private theorem assemble_value (ts : List (Tagged n)) (ss : List (Finset (Fin n))) :
    (assemble ts ss).value=ss.filterMap (mounted ts) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    by_cases small : s.card≤3 <;> simp [assemble,mounted,small,bucket_value,build_value,ih]

private theorem assemble_work (F : Formula n) (L : ℕ) (size : F.length≤L) (entries : literals F≤L)
    (ss : List (Finset (Fin n))) (good : ∀s∈ss,s.card≤3) :
    (assemble (label F) ss).work≤1+ss.length*(200*(L+1)) := by
  induction ss with
  | nil => simp [assemble]
  | cons s ss ih =>
    have small := good s List.mem_cons_self
    have rest := ih (fun t h=>good t (List.mem_cons_of_mem _ h))
    have fill := build_work s small (fiber F s) L ((List.length_filter_le ..).trans size)
      ((fiber_literals F s).trans entries)
    simp only [assemble,dif_pos small,bucket_work,bucket_value,bucket_eq,List.length_cons]
    rw [show (label F).length=F.length by simp [label],Nat.succ_mul ss.length]
    omega

/-- Group the supplied dense formula. The caller chooses the type of its
successful result, so quotient solvers can retain the source coordinates. -/
def organizeAs (F : Formula n) (loaded : List (Block n)→α) (wide : α) : Meter α :=
  let tags := labelMeter F
  if tags.value.2 then
    let names := tags.value.1.map Prod.fst
    let uniq := unique names
    let tables := assemble tags.value.1 uniq.value
    ⟨loaded tables.value,tags.work+uniq.work+tables.work+2*tags.value.1.length+3⟩
  else ⟨wide,tags.work+1⟩

theorem organizeAs_value (F : Formula n) (loaded : List (Block n)→α) (wide : α) :
    (organizeAs F loaded wide).value=if fits F then loaded (groups F) else wide := by
  cases h : fits F <;> simp [organizeAs,label_value,h,unique_value,assemble_value,groups,keys]

theorem organizeAs_work (F : Formula n) (loaded : List (Block n)→α) (wide : α)
    (L : ℕ) (size : F.length≤L) (entries : literals F≤L) : (organizeAs F loaded wide).work≤230*(L+1)^2 := by
  have tags := label_work F L entries
  have grid := Nat.mul_le_mul_right (2*L+4) entries
  have dims : (label F).length=F.length := List.length_map ..
  cases ok : fits F with
  | false =>
    simp only [organizeAs,label_value,ok,Bool.false_eq_true,if_false]
    change (labelMeter F).work+1≤_
    nlinarith only [tags,grid,size,Nat.zero_le L,Nat.zero_le (L*L)]
  | true =>
    have narrow := (fits_iff F).mp ok
    let ks := keys (label F)
    have width (s) (mem : s∈ks) : s.card≤3 := by
      obtain ⟨c,hc,rfl⟩ := (key_mem F s).mp mem
      exact narrow c hc
    have cap : ks.length≤L := (List.dedup_sublist _).length_le.trans
      ((List.length_map ..).le.trans (dims.le.trans size))
    have u := (unique_work ((label F).map Prod.fst)).trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right ((List.length_map ..).le.trans (dims.le.trans size)) 1) 2)
    have filled := (assemble_work F L size entries ks width).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ cap) 1)
    simp only [organizeAs,label_value,ok,if_true,unique_value]
    change (labelMeter F).work+(unique ((label F).map Prod.fst)).work+(assemble (label F) ks).work+
      2*(label F).length+3≤_
    rw [dims]
    nlinarith only [tags,grid,u,filled,size,Nat.zero_le L,Nat.zero_le (L*L)]

def organize (p : Packed) : Meter Front := organizeAs p.formula (.loaded p) .wide

theorem organize_value (p : Packed) : (organize p).value=
    if fits p.formula then .loaded p (groups p.formula) else .wide := organizeAs_value ..

theorem organize_work (p : Packed) (L : ℕ) (size : p.formula.length≤L) (entries : literals p.formula≤L) :
    (organize p).work≤230*(L+1)^2 := organizeAs_work _ _ _ L size entries

/-- Prepare materialized affine-recognizer inputs directly from the raw
binary word. Malformed and wide inputs keep their distinct statuses. -/
def prepare (w : Word) : Meter Front :=
  let parsed := parsePacked w
  match parsed.value with
  | none => ⟨.malformed,parsed.work+1⟩
  | some p => let t := organize p; ⟨t.value,parsed.work+t.work+1⟩

theorem prepare_value (w : Word) : (prepare w).value=parse w := by
  cases h : SpectralRawFormula.parse w <;>
    simp [prepare,parse,parsePacked_value,h,organize_value]

def prepareBound (L : ℕ) := 35*(L+1)^3+230*(L+1)^2+1

theorem prepare_work (w : Word) : (prepare w).work≤prepareBound w.length := by
  have parsed := parsePacked_work w
  cases h : SpectralRawFormula.parse w with
  | none => simp only [prepare,parsePacked_value,h,prepareBound]; omega
  | some p =>
    have raw := (SpectralRawFormula.parse_budget w p h).2
    change 1+2*p.formula.length+3*literals p.formula≤w.length at raw
    have rest := organize_work p w.length (by omega) (by omega)
    simp only [prepare,parsePacked_value,h,prepareBound]
    omega

end PhysicalPnp.ClauseLocalBlocks
