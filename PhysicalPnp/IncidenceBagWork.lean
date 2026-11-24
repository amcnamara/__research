import PhysicalPnp.IncidenceBagWorkTable

/-! Indexed record cost of the supplied nice incidence term. Rows and slot
permutations are materialized. The bound includes scans for duplicate rows,
all child-pair tests, row construction and the final acceptance lookup. -/
namespace PhysicalPnp.IncidenceBag.Work

private theorem unpack_injective : Function.Injective (unpack : Packed v c→_) := by
  intro a b eq; simpa using congrArg pack eq

theorem row_count (t : Term v c) : (report t).value.length=(tree t).table.card := by
  classical
  let rows:=(report t).value
  have nodup : (rows.map unpack).Nodup := (report_distinct t).map unpack_injective
  have equal : (rows.map unpack).toFinset=(tree t).table := by
    ext r
    simp only [List.mem_toFinset,List.mem_map]
    rw [← table_eq t r]
    constructor
    · rintro ⟨a,ha,rfl⟩; simpa [rows] using ha
    · intro h; exact ⟨pack r,h,unpack_pack r⟩
  calc (report t).value.length=(rows.map unpack).length := by simp [rows]
    _=(rows.map unpack).toFinset.card := (List.toFinset_card_of_nodup nodup).symm
    _=(tree t).table.card := congrArg Finset.card equal

theorem row_limit (t : Term v c) : (report t).value.length ≤ 2^(v+c) := (row_count t).le.trans (row_bound _)

def nodes : Term v c → ℕ
  | .leaf=>1
  | .newVar t | .newClause t | .literal _ _ _ t | .forgetVar t | .forgetClause t | .permute _ _ t=>nodes t+1
  | .join l r=>nodes l+nodes r+1

def bagSize (_ : Term v c) := v+c

def width : Term v c → ℕ
  | .leaf=>0
  | .newVar t=>max (bagSize (.newVar t)) (width t)
  | .newClause t=>max (bagSize (.newClause t)) (width t)
  | .literal _ _ _ t=>max (bagSize t) (width t)
  | .forgetVar t=>max (bagSize (.forgetVar t)) (width t)
  | .forgetClause t=>max (bagSize (.forgetClause t)) (width t)
  | .permute _ _ t=>max (bagSize t) (width t)
  | .join l r=>max (bagSize l) (max (width l) (width r))

theorem root_width (t : Term v c) : v+c ≤ width t := by cases t <;> simp [width,bagSize]

def capacity (w : ℕ) := (2^w+1)^2

def nodeCost (w : ℕ) := (rowCost w+1)*(capacity w+1)+(rowCost w+3)*(capacity w+1)^2+1

private theorem replicated (w : ℕ) : 2*2^w+1 ≤ capacity w+1 := by
  unfold capacity; nlinarith [Nat.zero_le ((2^w)^2)]

private theorem unary_bound (old : Job (List (Packed u g))) (f : Row u g → List (Row v c))
    (w : ℕ) (oldWidth : u+g ≤ w) (newWidth : v+c ≤ w)
    (stored : old.value.length ≤ 2^w) (short : ∀a,(f a).length ≤ 2) :
    (unary old f).work ≤ old.work+nodeCost w := by
  let price:=rowCost (max (u+g) (v+c))
  have p : price ≤ rowCost w := by
    dsimp [price,rowCost]; gcongr; exact max_le oldWidth newWidth
  have calls : 2*old.value.length+1 ≤ capacity w+1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 stored) 1).trans (replicated w)
  have size : (one old.value f).length+1 ≤ capacity w+1 := by
    have h:=one_length old.value f 2 short
    omega
  have d:=(compact_work price (one old.value f)).trans
    (Nat.mul_le_mul (Nat.add_le_add_right p 3) (Nat.pow_le_pow_left size 2))
  have build:=Nat.mul_le_mul (Nat.add_le_add_right p 1) calls
  change old.work+(price+1)*(2*old.value.length+1)+(compact price (one old.value f)).work ≤ _
  unfold nodeCost; omega

private theorem binary_bound (l r : Job (List (Packed v c))) (w : ℕ) (small : v+c ≤ w)
    (ls : l.value.length ≤ 2^w) (rs : r.value.length ≤ 2^w) :
    (binary l r).work ≤ l.work+r.work+nodeCost w := by
  let price:=rowCost (v+c)
  have p : price ≤ rowCost w := by dsimp [price,rowCost]; gcongr
  have calls : (l.value.length+1)*(r.value.length+1) ≤ capacity w := by
    simpa [capacity,pow_two] using Nat.mul_le_mul (Nat.succ_le_succ ls) (Nat.succ_le_succ rs)
  have raw:=two_length l.value r.value joined 1 (fun a b=>by unfold joined; split <;> simp)
  have len : l.value.length*r.value.length ≤ (l.value.length+1)*(r.value.length+1) :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have count : (two l.value r.value joined).length ≤ l.value.length*r.value.length := by simpa using raw
  have size := Nat.succ_le_succ (count.trans (len.trans calls))
  have d:=(compact_work price (two l.value r.value joined)).trans
    (Nat.mul_le_mul (Nat.add_le_add_right p 3) (Nat.pow_le_pow_left size 2))
  have build:=Nat.mul_le_mul (Nat.add_le_add_right p 1) (calls.trans (Nat.le_succ _))
  change _ ≤ (rowCost w+1)*(capacity w+1) at build
  change _ ≤ (rowCost w+3)*(capacity w+1)^2 at d
  change l.work+r.work+(price+1)*((l.value.length+1)*(r.value.length+1))+
    (compact price (two l.value r.value joined)).work ≤ _
  unfold nodeCost; omega

private theorem bounded_rows (t : Term v c) {w : ℕ} (fit : width t ≤ w) : (report t).value.length ≤ 2^w :=
  (row_limit t).trans (Nat.pow_le_pow_right (by decide) ((root_width t).trans fit))

private theorem unary_node (t : Term u g) (f : Row u g → List (Row v c)) (short : ∀a,(f a).length ≤ 2)
    {w : ℕ} (fits : max (v+c) (width t) ≤ w) (ih : width t ≤ w → (report t).work ≤ nodes t*nodeCost w) :
    (unary (report t) f).work ≤ (nodes t+1)*nodeCost w := by
  obtain ⟨root,old⟩:=max_le_iff.mp fits
  have h:=unary_bound (report t) f w ((root_width t).trans old) root (bounded_rows t old) short
  rw [Nat.succ_mul]; exact h.trans (Nat.add_le_add_right (ih old) _)

theorem report_work (t : Term v c) (w : ℕ) (fit : width t ≤ w) : (report t).work ≤ nodes t*nodeCost w := by
  induction t with
  | leaf=>simp [report,nodes,nodeCost]
  | newVar t ih=>exact unary_node t _ (by simp [varOut]) fit ih
  | newClause t ih=>exact unary_node t _ (by simp [clauseOut]) fit ih
  | literal i j s t ih=>exact unary_node t _ (by simp [literalOut]) fit ih
  | forgetVar t ih=>exact unary_node t _ (by simp [forgetV]) fit ih
  | forgetClause t ih=>exact unary_node t _ (by intro a; unfold forgetC; split <;> simp) fit ih
  | permute σ τ t ih=>exact unary_node t _ (by simp [permOut]) fit ih
  | join l r il ir=>
    obtain ⟨root,children⟩:=max_le_iff.mp fit
    obtain ⟨hl,hr⟩:=max_le_iff.mp children
    have h:=binary_bound (report l) (report r) w root (bounded_rows l hl) (bounded_rows r hr)
    change (binary (report l) (report r)).work ≤ (nodes l+nodes r+1)*nodeCost w
    rw [Nat.succ_mul,Nat.add_mul]
    exact h.trans (Nat.add_le_add_right (Nat.add_le_add (il hl) (ir hr)) _)

/-- Closed root has at most one row, so the acceptance scan costs at most
rowCost(0)+2. -/
theorem read_work (t : Term 0 0) : (read t).work ≤ nodes t*nodeCost (width t)+18 := by
  have body:=report_work t (width t) le_rfl
  have stored: (report t).value.length ≤ 1 := row_limit t
  have last:=member_work (rowCost 0) (pack (nilBits,nilBits)) (report t).value
  change (report t).work+(member (rowCost 0) (pack (nilBits,nilBits)) (report t).value).work ≤ _
  norm_num [rowCost] at last ⊢
  omega

/-- An explicit single exponential in maximum bag size W, including the
serial row and permutation-address operations in rowCost. -/
theorem single_exponential (w : ℕ) : nodeCost w ≤ 1425*(w+1)^3*2^(4*w) := by
  let a:=2^w
  let v:=(w+1)^3
  let y:=capacity w+1
  have aa : 1 ≤ a := by change 0 < 2^w; positivity
  have vv : 1 ≤ v := by change 0 < (w+1)^3; positivity
  have one_sq : 1 ≤ a^2 := by change 0 < a^2; positivity
  have doubled : a+1 ≤ 2*a := by omega
  have cap : capacity w ≤ (2*a)^2 := Nat.pow_le_pow_left doubled 2
  have bound_y : y ≤ 5*a^2 := by dsimp [y]; nlinarith only [cap,one_sq]
  have base : rowCost w+3 ≤ 19*v := by change 16*v+3 ≤ 19*v; omega
  have gy : 1 ≤ y := Nat.succ_pos _
  have y2 : y ≤ y^2 := by nlinarith only [Nat.mul_le_mul_left y gy]
  have first : (rowCost w+1)*y ≤ (rowCost w+3)*y^2 := Nat.mul_le_mul (by omega) y2
  have last : 1 ≤ (rowCost w+3)*y^2 := by change 0 < (rowCost w+3)*y^2; positivity
  have major := Nat.mul_le_mul base (Nat.pow_le_pow_left bound_y 2)
  calc nodeCost w ≤ 3*((rowCost w+3)*y^2) := by change (rowCost w+1)*y+(rowCost w+3)*y^2+1 ≤ _; omega
    _ ≤ 3*((19*v)*(5*a^2)^2) := Nat.mul_le_mul_left _ major
    _ = 1425*(w+1)^3*2^(4*w) := by dsimp [v,a]; rw [Nat.mul_comm 4 w,pow_mul]; ring

theorem read_single_exponential (t : Term 0 0) :
    (read t).work ≤ nodes t*(1425*(width t+1)^3*2^(4*width t))+18 :=
  (read_work t).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (single_exponential _)) _)

theorem read_typed (t : Tree 0 0) : (read (store t)).value=verdict t := by
  rw [read_value,tree_store]

end PhysicalPnp.IncidenceBag.Work
