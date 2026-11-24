import PhysicalPnp.ClauseSpectralCompleteness
import PhysicalPnp.ClauseOccurrenceQuotientPacking
import PhysicalPnp.ParityComposition
import PhysicalPnp.SerializedCNFSize

/-! A binary comparator produces any prescribed positive model count with
one Boolean variable per binary digit and a fresh anchor. Flipping one unit
literal gives a contradiction on the same ordered list of variable names. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Blind

open Std.Sat
open LocalReferenceSpin (Formula)
open ClauseSpectralCompleteness (modelCount)
open private guarded guard_spec from PhysicalPnp.ParityComposition
open private restore from PhysicalPnp.EqualityChainCut

/-- Bits of the bound appear most significant first. -/
def value : Word → ℕ
  | [] => 0
  | b::bs => (if b then 2^bs.length else 0) + value bs

private theorem value_append (bs : Word) (b : Bool) :
    value (bs++[b]) = Nat.bit b (value bs) := by
  induction bs with
  | nil => cases b <;> rfl
  | cons c bs ih =>
    cases b <;> cases c <;> simp [value,ih,Nat.bit,pow_succ] <;> omega

theorem value_digits (n : ℕ) : value n.bits.reverse=n := by
  have h (bs : Word) : value bs.reverse=bs.foldr Nat.bit 0 := by
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [List.reverse_cons,value_append,ih]; rfl
  exact (h _).trans (restore n)

/-- The first data bit must be zero when the bound starts with zero.
When the bound starts with one, only data starting with one needs the tail test. -/
def comparator : (bits : Word) → Formula bits.length
  | [] => []
  | false::bs => [((0 : Fin (bs.length+1)),false)]::(comparator bs).relabel Fin.succ
  | true::bs => guarded ((0 : Fin (bs.length+1)),false) ((comparator bs).relabel Fin.succ)

private theorem tail_eval (F : Formula n) (b : Bool) (x : Fin n→Bool) :
    (F.relabel Fin.succ).eval (Fin.cons b x)=F.eval x := by
  rw [CNF.eval_relabel]
  rfl

private theorem cmp_eval (b d : Bool) (bs : Word) (x : Fin bs.length→Bool) :
    (comparator (b::bs)).eval (Fin.cons d x) =
      if b then (!d || (comparator bs).eval x) else (!d && (comparator bs).eval x) := by
  cases b <;> simp [comparator,guard_spec,tail_eval,CNF.Clause.eval,Function.comp_def]

private theorem split_sum (f : (Fin (n+1)→Bool) → ℕ) :
    (∑a,f a)=(∑x : Fin n→Bool,f (Fin.cons false x))+(∑x : Fin n→Bool,f (Fin.cons true x)) := by
  rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool]
  exact add_comm _ _

private theorem count_sum (F : Formula n) :
    modelCount F=∑a : Fin n→Bool,if F.eval a then 1 else 0 := by
  rw [modelCount,Finset.card_filter]

theorem comparator_count (bs : Word) : modelCount (comparator bs)=value bs+1 := by
  induction bs with
  | nil => simp [count_sum,comparator,value]
  | cons b bs ih =>
    rw [count_sum]
    erw [split_sum (n:=bs.length) (fun a=>if (comparator (b::bs)).eval a then 1 else 0)]
    simp only [cmp_eval]
    rw [count_sum] at ih
    cases b <;> simp [value,ih,Fintype.card_fun,Nat.add_assoc]

theorem comparator_rows (bs : Word) : (comparator bs).length≤bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [comparator,guarded,CNF.relabel] <;> omega

theorem comparator_width (bs : Word) : ∀ c∈comparator bs, 0<c.length ∧ c.length≤bs.length := by
  induction bs with
  | nil => simp [comparator]
  | cons b bs ih =>
    rcases b with _|_
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|h
      · simp
      · obtain ⟨d,hd,rfl⟩:=List.mem_map.mp h
        simpa [CNF.Clause.relabel] using
          And.intro (ih d hd).1 (Nat.le_succ_of_le (ih d hd).2)
    · intro c hc
      obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc
      obtain ⟨e,he,rfl⟩:=List.mem_map.mp hd
      simp [CNF.Clause.relabel,(ih e he).2]

private def directory (n : ℕ) : Formula n := List.ofFn fun i=>[(i,true),(i,false)]

private theorem directory_eval (a : Fin n→Bool) : (directory n).eval a=true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hc
  cases hi : a i <;> simp [CNF.Clause.eval,hi]

/-- The two units anchor the fresh bit. Tautologies register every declared
name with the raw dense parser, including unconstrained comparator bits. -/
def anchored (bs : Word) (verdict : Bool) : Formula (bs.length+1) :=
  [(0,true)]::[(0,verdict)]::((comparator bs).relabel Fin.succ ++ directory (bs.length+1))

private theorem instance_eval (bs : Word) (v b : Bool) (a : Fin bs.length→Bool) :
    (anchored bs v).eval (Fin.cons b a)=(b && v && (comparator bs).eval a) := by
  cases b <;> cases v <;> simp [anchored,CNF.Clause.eval,tail_eval,directory_eval,Function.comp_def]

theorem instance_count (bs : Word) (v : Bool) :
    modelCount (anchored bs v)=if v then value bs+1 else 0 := by
  rw [count_sum,split_sum]
  simp only [instance_eval]
  cases v <;> simp
  simpa [modelCount] using comparator_count bs

theorem registered (bs : Word) (v : Bool) : ClauseOccurrenceQuotient.Full (anchored bs v) := by
  intro i
  refine ⟨[(i,true),(i,false)],?_,by simp⟩
  apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem row_width (bs : Word) (v : Bool) :
    ∀c∈anchored bs v, 0<c.length ∧ c.length≤bs.length+2 := by
  intro c h
  rcases List.mem_cons.mp h with rfl|h
  · simp
  rcases List.mem_cons.mp h with rfl|h
  · simp
  rcases List.mem_append.mp h with h|h
  · obtain ⟨d,hd,rfl⟩:=List.mem_map.mp h
    have size := comparator_width bs d hd
    simp [CNF.Clause.relabel]
    omega
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
    simp

theorem rows_bound (bs : Word) (v : Bool) : (anchored bs v).length≤2*bs.length+3 := by
  simp [anchored,directory,CNF.relabel]
  have := comparator_rows bs
  omega

def digits (menu : List ℕ) : Word := (menu.prod-1).bits.reverse
def formula (menu : List ℕ) (v : Bool) := anchored (digits menu) v
def word (menu : List ℕ) (v : Bool) := HistoryCNF.serialize (formula menu v)

theorem digit_count (menu : List ℕ) : (digits menu).length=(menu.prod-1).size := by
  simp [digits,Nat.size_eq_bits_len]

/-- A menu whose product minus one occupies L binary digits uses L+1 variables,
at most 2L+3 clauses, and at most (2L+3)(L+3) clause and literal records. -/
theorem records_bound (bs : Word) (v : Bool) :
    LocalCNF.records (anchored bs v)≤(2*bs.length+3)*(bs.length+3) := by
  have bound {n : ℕ} (F : Formula n) (h : ∀c∈F,c.length≤bs.length+2) :
      LocalCNF.records F≤F.length*(bs.length+3) := by
    induction F with
    | nil => simp [LocalCNF.records]
    | cons c cs ih =>
      have head := h c (List.mem_cons_self ..)
      have tail := ih fun d hd=>h d (List.mem_cons_of_mem _ hd)
      change 1+c.length+LocalCNF.records cs≤(cs.length+1)*(bs.length+3)
      rw [Nat.add_mul,one_mul]
      omega
  exact (bound _ (fun c hc=>(row_width bs v c hc).2)).trans (Nat.mul_le_mul_right _ (rows_bound bs v))

theorem word_bound (menu : List ℕ) (v : Bool) :
    let L := (menu.prod-1).size
    (word menu v).length≤1+(2*(L+1).size+3)*((2*L+3)*(L+3)) := by
  dsimp only
  rw [←digit_count menu]
  exact (HistoryCNF.serialize_length _).trans <|
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (records_bound (digits menu) v)) 1

theorem typed_count (menu : List ℕ) (v : Bool) (positive : 0<menu.prod) :
    modelCount (formula menu v)=if v then menu.prod else 0 := by
  rw [formula,instance_count,digits,value_digits,Nat.sub_add_cancel positive]

/-- The actual name at every clause and literal position is unchanged. -/
theorem same_names (menu : List ℕ) :
    (formula menu true).map (List.map Prod.fst)=(formula menu false).map (List.map Prod.fst) := rfl

theorem same_widths (menu : List ℕ) :
    (formula menu true).map List.length=(formula menu false).map List.length := rfl

theorem same_bytes (menu : List ℕ) : (word menu true).length=(word menu false).length := by
  rw [word,word,SerializedCNFSize.exact_size,SerializedCNFSize.exact_size]
  rfl

end PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Blind
