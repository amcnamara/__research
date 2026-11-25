import PhysicalPnp.WiringTripleRoutingFiber
import PhysicalPnp.SharingCircle

/-! Three explicit occurrence colours regularize every source row.
The first colour map numbers the rows by their first variable. The
second and third maps are consequently permutations of those variables. -/
namespace PhysicalPnp.WiringTripleRouting
open SharingCircle (Triple Order)

abbrev Place (m : ℕ) := (Occ m × Color × Color) ⊕ Occ m

def original (i : Fin m) (r : Color) : Place m := .inr (i,r)
def link (o : Occ m) (a k : Color) : Place m := .inl (o,a,k)
def anchor (o : Occ m) : Place m := .inr o
def strand (o : Occ m) (a : Color) : Place m := .inl (o,a,0)
def aux (o : Occ m) (a t : Color) : Place m := .inl (o,a,t)

def primary (q : Equiv.Perm (Occ m)) (o : Occ m) (a k : Color) : Place m :=
  if k=0 then anchor o else if k=1 then strand o a else strand (q o) a

def forward (q : Equiv.Perm (Occ m)) (c : Color) : Place m→Place m
  | .inr (i,r) => strand (i,c-r) c
  | .inl (o,a,k) =>
    let t := c-(a+k)
    if t=0 then primary q o a k else aux o a t

def backward (q : Equiv.Perm (Occ m)) (c : Color) : Place m→Place m
  | .inr o => link o c 0
  | .inl (o,a,t) =>
    if t=0 then
      let k := c-a
      if k=0 then original o.1 (c-o.2)
      else link (if k=1 then o else q.symm o) a k
    else link o a (c-(a+t))

private theorem undo (q : Equiv.Perm (Occ m)) (c : Color) (s : Place m) :
    backward q c (forward q c s)=s := by
  rcases s with ⟨o,a,k⟩|⟨i,r⟩
  · fin_cases c <;> fin_cases a <;> fin_cases k <;> first | rfl | exact congrArg (fun o=>Sum.inl (o,_,_)) (q.symm_apply_apply o)
  · fin_cases c <;> fin_cases r <;> rfl

private theorem redo (q : Equiv.Perm (Occ m)) (c : Color) (s : Place m) :
    forward q c (backward q c s)=s := by
  rcases s with ⟨o,a,t⟩|o
  · rcases o with ⟨i,r⟩
    fin_cases c <;> fin_cases a <;> fin_cases t
    all_goals first
      | rfl
      | exact congrArg (fun o=>Sum.inl (o,_,_)) (q.apply_symm_apply (i,r))
      | (fin_cases r <;> rfl)
  · fin_cases c <;> rfl

def column (q : Equiv.Perm (Occ m)) (c : Color) : Equiv.Perm (Place m) :=
  ⟨forward q c,backward q c,undo q c,redo q c⟩

def row (q : Equiv.Perm (Occ m)) (s : Place m) : Triple (Place m) :=
  ⟨column q 0 s,column q 1 s,column q 2 s⟩

def Good (q : Equiv.Perm (Occ m)) (x : Place m→Bool) := ∀s,(row q s).Holds x

theorem rotate_sum (a : Color) (g : Color→ℕ) :
    g (0-a)+g (1-a)+g (2-a)=g 0+g 1+g 2 := by
  fin_cases a
  all_goals first
    | rfl
    | exact (show g 2+g 0+g 1=g 0+g 1+g 2 by omega)
    | exact (show g 1+g 2+g 0=g 0+g 1+g 2 by omega)

theorem link_iff (q : Equiv.Perm (Occ m)) (x : Place m→Bool) (o : Occ m) (a k : Color) :
    (row q (link o a k)).Holds x ↔
    (x (primary q o a k)).toNat+(x (aux o a 1)).toNat+(x (aux o a 2)).toNat=1 := by
  let val (t : Color) := (x (if t=0 then primary q o a k else aux o a t)).toNat
  change val (0-(a+k))+val (1-(a+k))+val (2-(a+k))=1 ↔ _
  rw [rotate_sum];rfl

theorem original_iff (q : Equiv.Perm (Occ m)) (x : Place m→Bool) (i : Fin m) (r : Color) :
    (row q (original i r)).Holds x ↔
      (x (strand (i,0-r) 0)).toNat+(x (strand (i,1-r) 1)).toNat+(x (strand (i,2-r) 2)).toNat=1 := Iff.rfl

theorem proper_row (q : Equiv.Perm (Occ m)) (s : Place m) :
    (row q s).a≠(row q s).b ∧ (row q s).b≠(row q s).c ∧ (row q s).a≠(row q s).c := by
  rcases s with ⟨o,a,k⟩|⟨i,r⟩
  · fin_cases a <;> fin_cases k <;>
      simp [row,column,forward,primary,anchor,aux,strand,Prod.ext_iff] <;> decide
  · fin_cases r <;> simp [row,column,forward,strand,Prod.ext_iff]

def number (m : ℕ) : Place m ≃ Fin (30*m) :=
  ((((finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv).sumCongr finProdFinEquiv).trans
    finSumFinEquiv).trans (finCongr (by omega))

def endpoint (q : Equiv.Perm (Occ m)) (c : Color) : Order (30*m) :=
  (number m).symm.trans (((column q 0).symm.trans (column q c)).trans (number m))

@[simp] theorem endpoint_row (q : Equiv.Perm (Occ m)) (c : Color) (s : Place m) :
    endpoint q c (number m (column q 0 s))=number m (column q c s) := by simp [endpoint]

theorem reduced_iff (q : Equiv.Perm (Occ m)) (x : Fin (30*m)→Bool) :
    SharingCircle.Reduced (endpoint q 1) (endpoint q 2) x ↔ Good q (x ∘ number m) := by
  constructor
  · intro ok s
    simpa only [row,Triple.Holds,Function.comp_apply,endpoint_row] using ok (number m (column q 0 s))
  · intro ok i
    obtain ⟨s,rfl⟩ := ((column q 0).trans (number m)).surjective i
    simp only [Equiv.trans_apply,endpoint_row]
    exact ok s

theorem proper_endpoint (q : Equiv.Perm (Occ m)) (i : Fin (30*m)) :
    i≠endpoint q 1 i ∧ endpoint q 1 i≠endpoint q 2 i ∧ i≠endpoint q 2 i := by
  obtain ⟨s,rfl⟩ := ((column q 0).trans (number m)).surjective i
  simp only [Equiv.trans_apply,endpoint_row]
  obtain ⟨h1,h2,h3⟩ := proper_row q s
  exact ⟨fun h=>h1 ((number m).injective h),fun h=>h2 ((number m).injective h),fun h=>h3 ((number m).injective h)⟩

end PhysicalPnp.WiringTripleRouting
