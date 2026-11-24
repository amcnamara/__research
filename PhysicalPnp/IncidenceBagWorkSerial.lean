import PhysicalPnp.IncidenceBagWork

/-! Serial row primitives underlying the indexed-record allowance. A slot
index less than n can be stored in n+1 unary bits. A permutation is read in
its supplied order. Each requested input bit may require a full row scan. -/
namespace PhysicalPnp.IncidenceBag.Work.Serial

def bitAt : List Bool→ℕ→Job Bool
  | [],_=>⟨false,1⟩
  | b::_,0=>⟨b,1⟩
  | _::bs,k+1=>let r:=bitAt bs k; ⟨r.value,r.work+1⟩

theorem bit_value (bs : List Bool) (i : ℕ) : (bitAt bs i).value=bs[i]?.getD false := by
  induction bs generalizing i with
  | nil=>simp [bitAt]
  | cons b bs ih=>cases i <;> simp [bitAt,ih]

theorem bit_work (bs : List Bool) (i : ℕ) : (bitAt bs i).work ≤ bs.length+1 := by
  induction bs generalizing i with
  | nil=>simp [bitAt]
  | cons b bs ih=>cases i <;> simp [bitAt,ih]

private def pull (bs : List Bool) : List (Fin n) → Job (List Bool)
  | []=>⟨[],1⟩
  | i::is=>let digit:=bitAt bs i.val; let tail:=pull bs is
           ⟨digit.value::tail.value,n+2+digit.work+tail.work⟩

private theorem pull_value (bs : Vector Bool n) (is : List (Fin n)) :
    (pull bs.toList is).value=is.map bs.get := by
  induction is with
  | nil=>rfl
  | cons i is ih=>
    have fits : i.val < bs.toList.length := by simp
    simp [pull,ih,bit_value,List.getElem?_eq_getElem fits,Vector.get]

private theorem pull_work (bs : List Bool) (is : List (Fin n)) :
    (pull bs is).work ≤ (n+3+bs.length)*is.length+1 := by
  induction is with
  | nil=>simp [pull]
  | cons i is ih=>
    have cost:=bit_work bs i.val
    simp only [pull,List.length_cons,Nat.mul_succ]
    omega

def reindex (o : Order n) (bs : Vector Bool n) : Job (List Bool) :=
  let r:=pull bs.toList o.slots.toList
  ⟨r.value,r.work+n*(n+1)+n+1⟩

theorem reindex_value (o : Order n) (bs : Vector Bool n) :
    (reindex o bs).value=(Vector.ofFn (fun i=>bs.get (o.slots.get i))).toList := by
  simp only [reindex,pull_value]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂; simp [Vector.get]

theorem reindex_work (o : Order n) (bs : Vector Bool n) : (reindex o bs).work ≤ 4*(n+1)^2 := by
  have bound:=pull_work bs.toList o.slots.toList
  simp only [Vector.length_toList] at bound
  change (pull bs.toList o.slots.toList).work+n*(n+1)+n+1 ≤ _
  nlinarith only [bound,Nat.zero_le n,Nat.zero_le (n^2)]

def permute (σ : Order v) (τ : Order c) (r : Packed v c) : Job (List Bool × List Bool) :=
  let a:=reindex σ r.1; let b:=reindex τ r.2
  ⟨(a.value,b.value),a.work+b.work+1⟩

theorem permute_value (σ : Order v) (τ : Order c) (r : Packed v c) :
    let expected:=pack ((unpack r).1 ∘ σ.slots.get,(unpack r).2 ∘ τ.slots.get)
    (permute σ τ r).value=(expected.1.toList,expected.2.toList) := by
  simp [permute,reindex_value,pack,unpack,Function.comp_def]

theorem permute_budget (σ : Order v) (τ : Order c) (r : Packed v c) :
    (permute σ τ r).work ≤ rowCost (v+c) := by
  have l:=reindex_work σ r.1
  have h:=reindex_work τ r.2
  change (reindex σ r.1).work+(reindex τ r.2).work+1 ≤ 16*(v+c+1)^3
  nlinarith only [l,h,Nat.zero_le v,Nat.zero_le c,Nat.zero_le (v*c),Nat.zero_le (v^3),
    Nat.zero_le (c^3),Nat.zero_le (v^2*c),Nat.zero_le (v*c^2),Nat.zero_le (v^2),Nat.zero_le (c^2)]

end PhysicalPnp.IncidenceBag.Work.Serial
