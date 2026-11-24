import PhysicalPnp.BinarySATRaw

/-! Three self-delimiting unary fields inside an ordinary little-endian SAT
address name. Every field ends with a one, including the most significant
field. The raw parser thus preserves all three indices. -/
namespace PhysicalPnp.HistoryWriter.Tuple

open Std.Sat LocalCNF

def field (v : ℕ) (rest : Word) : Word := List.replicate v false ++ true :: rest

def name (row column state : ℕ) : Word := field row (field column (field state []))

def number (w : Word) := w.foldr Nat.bit 0

def pack : ℕ→ℕ→ℕ
  | 0,q=>2*q+1
  | p+1,q=>2*pack p q

theorem field_number (v : ℕ) (rest : Word) : number (field v rest)=pack v (number rest) := by
  induction v with
  | zero=>simp [field,number,pack,Nat.bit]
  | succ v ih=>
    rw [show field (v+1) rest=false::field v rest by simp [field,List.replicate_succ]]
    change 2*number (field v rest)=2*pack v (number rest)
    rw [ih]

theorem pack_eq (u v a b : ℕ) : pack u a=pack v b ↔ u=v ∧ a=b := by
  induction u generalizing v with
  | zero=>cases v <;> simp [pack]; omega
  | succ u ih=>
    cases v with
    | zero=>simp [pack]; omega
    | succ v=>simpa [pack] using ih v

def numeric (r c q : ℕ) := number (name r c q)

theorem numeric_eq (r c q r' c' q' : ℕ) :
    numeric r c q=numeric r' c' q' ↔ r=r' ∧ c=c' ∧ q=q' := by
  simp [numeric,name,field_number,pack_eq]

def spell (v : Grid k d) := name v.1.val v.2.1.val v.2.2.val

def address (v : Grid k d) := number (spell v)

theorem variable_injective (k d : ℕ) : Function.Injective (@address k d) := by
  rintro ⟨r,c,q⟩ ⟨r',c',q'⟩ h
  obtain ⟨hr,hc,hq⟩:= (numeric_eq r c q r' c' q').mp h
  exact Prod.ext (Fin.ext hr) (Prod.ext (Fin.ext hc) (Fin.ext hq))

def formula (e : S≃Fin k) (rule : Rule S) (d : ℕ) : BinarySATRaw.Formula :=
  (transitions e rule d).relabel spell

theorem meaning (e : S≃Fin k) (rule : Rule S) (d : ℕ) :
    BinarySATRaw.meaning (formula e rule d)=(transitions e rule d).relabel address := by
  simp [formula,BinarySATRaw.meaning,BinarySATRaw.value,CNF.relabel,CNF.Clause.relabel,
    List.map_map,Function.comp_def,address,number,Prod.map_def]

def file (e : S≃Fin k) (rule : Rule S) (d : ℕ) := BinarySATRaw.code (formula e rule d)

theorem parse (e : S≃Fin k) (rule : Rule S) (d : ℕ) :
    HistoryCNF.parse (file e rule d)=some ((transitions e rule d).relabel address) := by
  rw [←meaning]; exact BinarySATRaw.parse_code _

theorem eval (e : S≃Fin k) (rule : Rule S) (d : ℕ) (a : ℕ→Bool) :
    (BinarySATRaw.meaning (formula e rule d)).eval a = true ↔
      ∀(r : Fin d) (j : Fin (2*d-1)) (l m h : Fin k),
        a (numeric r j l)=true → a (numeric r (j.val+1) m)=true →
        a (numeric r (j.val+2) h)=true →
        a (numeric (r.val+1) j (e (rule (e.symm l) (e.symm m) (e.symm h))))=true := by
  rw [meaning,CNF.eval_relabel,eval_transitions]
  rfl

end PhysicalPnp.HistoryWriter.Tuple
