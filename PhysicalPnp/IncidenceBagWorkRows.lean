import PhysicalPnp.IncidenceBag

/-! Materialized incidence rows. A comparison reads two variable strings and
two hit strings. Each candidate is inserted only after an explicit linear
scan. The counters charge concrete list traversals, including failed scans. -/
namespace PhysicalPnp.IncidenceBag.Work

abbrev Packed (v c : ℕ) := Vector Bool v × Vector Bool c

def pack (r : Row v c) : Packed v c := (Vector.ofFn r.1,Vector.ofFn r.2)
def unpack (p : Packed v c) : Row v c := (p.1.get,p.2.get)

@[simp] theorem unpack_pack (r : Row v c) : unpack (pack r)=r := by
  rcases r with ⟨a,b⟩; apply Prod.ext <;> funext i <;> simp [unpack,pack,Vector.get]
@[simp] theorem pack_unpack (p : Packed v c) : pack (unpack p)=p := by
  cases p with | mk a b=>
    apply Prod.ext <;> apply Vector.ext <;> intro i hi <;> simp [pack,unpack,Vector.get]

theorem pack_inj {r s : Row v c} : pack r=pack s ↔ r=s :=
  ⟨fun h=>by simpa using congrArg unpack h,congrArg pack⟩

structure Job (A : Type) where
  value : A
  work : ℕ

/-- Word addresses select named node and row records. A local operation
reserves enough bit visits to scan the two input rows, build a fresh output,
and perform up to w serial permutation-table lookups. A permutation entry
uses at most w+1 bits, so even a full table scan per lookup is covered. -/
def rowCost (w : ℕ) := 16*(w+1)^3

def same (p q : Packed v c) :=
  p.1.toList==q.1.toList && p.2.toList==q.2.toList

@[simp] theorem same_yes (p q : Packed v c) : same p q=true ↔ p=q := by
  simp [same,Prod.ext_iff]

def member (price : ℕ) (x : Packed v c) : List (Packed v c) → Job Bool
  | []=>⟨false,1⟩
  | a::as=>if same x a then ⟨true,price+1⟩ else
      let rest:=member price x as
      ⟨rest.value,price+1+rest.work⟩

@[simp] theorem member_yes (price : ℕ) (x : Packed v c) (xs : List (Packed v c)) :
    (member price x xs).value=true ↔ x∈xs := by
  induction xs with
  | nil=>simp [member]
  | cons a xs ih=>by_cases e:x=a <;> simp [member,e,ih]

theorem member_work (price : ℕ) (x : Packed v c) (xs : List (Packed v c)) :
    (member price x xs).work ≤ (price+1)*xs.length+1 := by
  induction xs with
  | nil=>simp [member]
  | cons a xs ih=>
    simp only [member,List.length_cons,Nat.mul_succ]
    split <;> dsimp <;> omega

def compact (price : ℕ) : List (Packed v c) → Job (List (Packed v c))
  | []=>⟨[],1⟩
  | a::as=>
    let z:=compact price as
    let h:=member price a z.value
    ⟨if h.value then z.value else a::z.value,z.work+h.work+1⟩

@[simp] theorem mem_compact (price : ℕ) (xs : List (Packed v c)) (x : Packed v c) :
    x ∈ (compact price xs).value ↔ x∈xs := by
  induction xs generalizing x with
  | nil=>rfl
  | cons a xs ih=>
    by_cases e:a∈(compact price xs).value
    · have yes:=(member_yes price a _).mpr e
      simp only [compact,yes,if_true,List.mem_cons]
      have aold:=(ih a).mp e
      exact ⟨fun h=>Or.inr ((ih x).mp h),fun h=>(ih x).mpr (h.elim (fun eq=>eq ▸ aold) id)⟩
    · have no : (member price a (compact price xs).value).value=false := Bool.eq_false_iff.mpr
        (fun yes=>e ((member_yes ..).mp yes))
      simp [compact,no,ih]

theorem compact_nodup (price : ℕ) (xs : List (Packed v c)) : (compact price xs).value.Nodup := by
  induction xs with
  | nil=>exact .nil
  | cons a xs ih=>
    simp only [compact]; split
    · exact ih
    · rename_i no; exact List.nodup_cons.mpr ⟨fun mem=>no ((member_yes ..).mpr mem),ih⟩

theorem compact_length (price : ℕ) (xs : List (Packed v c)) : (compact price xs).value.length ≤ xs.length := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    simp only [compact,List.length_cons]; split <;> (try simp only [List.length_cons]) <;> omega

theorem compact_work (price : ℕ) (xs : List (Packed v c)) :
    (compact price xs).work ≤ (price+3)*(xs.length+1)^2 := by
  induction xs with
  | nil=>simp [compact]
  | cons a xs ih=>
    have cmp:=(member_work price a (compact price xs).value).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (compact_length price xs)) 1)
    change (compact price xs).work+(member price a (compact price xs).value).work+1 ≤ _
    simp only [List.length_cons]
    nlinarith [Nat.zero_le (price*xs.length),Nat.zero_le (xs.length^2)]

/-- Every entry starts as plain bits. Transient functions used by node
instructions are immediately copied to finite vectors by pack. -/
def one (xs : List (Packed u g)) (f : Row u g → List (Row v c)) : List (Packed v c) :=
  xs.flatMap (fun x=>(f (unpack x)).map pack)

theorem mem_one (xs : List (Packed u g)) (f : Row u g → List (Row v c)) (z : Row v c) :
    pack z∈one xs f ↔ ∃a,pack a∈xs ∧ z∈f a := by
  simp only [one,List.mem_flatMap,List.mem_map,pack_inj,exists_eq_right]
  constructor
  · rintro ⟨a,h,zmem⟩; exact ⟨unpack a,by simpa using h,zmem⟩
  · rintro ⟨a,h,zmem⟩; exact ⟨pack a,h,by simpa using zmem⟩

def two (xs : List (Packed u g)) (ys : List (Packed v c))
    (f : Row u g → Row v c → List (Row a b)) : List (Packed a b) :=
  xs.flatMap (fun x=>one ys (f (unpack x)))

theorem mem_two (xs : List (Packed u g)) (ys : List (Packed v c))
    (f : Row u g → Row v c → List (Row a b)) (z : Row a b) :
    pack z∈two xs ys f ↔ ∃u,pack u∈xs ∧ ∃v,pack v∈ys ∧ z∈f u v := by
  simp only [two,List.mem_flatMap,mem_one]
  constructor
  · rintro ⟨a,h,rest⟩; exact ⟨unpack a,by simpa using h,rest⟩
  · rintro ⟨a,h,rest⟩; exact ⟨pack a,h,by simpa using rest⟩

theorem one_length (xs : List (Packed u g)) (f : Row u g → List (Row v c)) (cap : ℕ)
    (short : ∀a,(f a).length ≤ cap) : (one xs f).length ≤ xs.length*cap := by
  induction xs with
  | nil=>simp [one]
  | cons a as ih=>
    change (((f (unpack a)).map pack)++one as f).length ≤ _
    simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (short (unpack a)) ih

theorem two_length (xs : List (Packed u g)) (ys : List (Packed v c))
    (f : Row u g → Row v c → List (Row a b)) (cap : ℕ) (short : ∀a b,(f a b).length ≤ cap) :
    (two xs ys f).length ≤ xs.length*(ys.length*cap) := by
  induction xs with
  | nil=>simp [two]
  | cons a as ih=>
    change (one ys (f (unpack a))++two as ys f).length ≤ _
    simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (one_length ys _ cap (short (unpack a))) ih

end PhysicalPnp.IncidenceBag.Work
