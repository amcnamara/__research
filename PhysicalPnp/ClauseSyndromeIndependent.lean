import PhysicalPnp.ClauseSyndromeRails

/-! An executable linear independence test for the distinct nonzero physical
columns. The coordinate map takes subsets of the selected labels to symmetric
differences of the original readings. Its injectivity supplies unique labels
even when a public linear transformation has mixed every reading. -/
namespace PhysicalPnp.ClauseSyndrome.Independent

open scoped symmDiff

def basis (cs : List (Cell r)) : List (Signal r) :=
  ((columns cs).filter (· != ∅)).dedup

@[simp] theorem mem_basis (cs : List (Cell r)) (a : Signal r) :
    a ∈ basis cs ↔ a ∈ columns cs ∧ a ≠ ∅ := by simp [basis]

theorem basis_nodup (cs : List (Cell r)) : (basis cs).Nodup := List.nodup_dedup _

theorem basis_length (cs : List (Cell r)) : (basis cs).length ≤ 2*cs.length := by
  have total : (columns cs).length = 2*cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih => change (columns cs).length+2=2*(cs.length+1); omega
  exact (List.Sublist.length_le (List.dedup_sublist _)).trans
    ((List.length_filter_le ..).trans total.le)

def Free : List (Signal r) → Prop
  | [] => True
  | a::xs => a ∉ span xs ∧ Free xs

/-- One Gaussian span query is sufficient to test each generator against the later ones. -/
def check : List (Signal r) → Bool
  | [] => true
  | a::xs => !gauss xs a && check xs

def recognized (cs : List (Cell r)) := check (basis cs)

theorem check_iff (xs : List (Signal r)) : check xs=true ↔ Free xs := by
  induction xs with
  | nil => simp [check,Free]
  | cons a xs ih => simp [check,Free,←Bool.not_eq_true,gauss_iff,ih]

def head (u : Signal (n+1)) : Bool := decide ((0 : Fin (n+1)) ∈ u)
def tail (u : Signal (n+1)) : Signal n := Finset.univ.filter fun i => i.succ ∈ u

@[simp] theorem mem_tail (u : Signal (n+1)) (i : Fin n) : i∈tail u ↔ i.succ∈u := by
  simp [tail]

@[simp] theorem head_empty : head (∅ : Signal (n+1))=false := by simp [head]
@[simp] theorem tail_empty : tail (∅ : Signal (n+1))=∅ := by ext; simp
@[simp] theorem head_zero : head ({0} : Signal (n+1))=true := by simp [head]
@[simp] theorem tail_zero : tail ({0} : Signal (n+1))=∅ := by ext; simp
@[simp] theorem head_succ (i : Fin n) : head ({i.succ} : Signal (n+1))=false := by
  simp [head,Ne.symm (Fin.succ_ne_zero i)]
@[simp] theorem tail_succ (i : Fin n) : tail ({i.succ} : Signal (n+1))={i} := by ext; simp

private theorem head_add (u v : Signal (n+1)) : head (u ∆ v)=(head u ^^ head v) := by
  by_cases a : (0 : Fin (n+1))∈u <;> by_cases b : (0 : Fin (n+1))∈v <;>
    simp [head,Finset.mem_symmDiff,a,b]

private theorem tail_add (u v : Signal (n+1)) : tail (u ∆ v)=tail u ∆ tail v := by
  ext; simp [Finset.mem_symmDiff]

def mix : (xs : List (Signal r)) → Signal xs.length → Signal r
  | [],_ => ∅
  | a::xs,u => if head u then a ∆ mix xs (tail u) else mix xs (tail u)

@[simp] theorem mix_zero (xs : List (Signal r)) : mix xs ∅=∅ := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp [mix,ih]

theorem mix_add (xs : List (Signal r)) (u v : Signal xs.length) :
    mix xs (u ∆ v)=mix xs u ∆ mix xs v := by
  induction xs with
  | nil=>simp [mix]
  | cons a xs ih=>
    simp only [mix,head_add,tail_add,ih]
    cases head u <;> cases head v <;>
      simp [symmDiff_assoc,symmDiff_left_comm (mix xs (tail u)) a]

theorem mix_singleton (xs : List (Signal r)) (i : Fin xs.length) :
    mix xs {i}=xs.get i := by
  induction xs with
  | nil=>exact Fin.elim0 i
  | cons a xs ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [mix]
    · simp [mix,ih]

theorem mix_mem (xs : List (Signal r)) (u : Signal xs.length) : mix xs u ∈ span xs := by
  induction xs with
  | nil=>exact zero_span _
  | cons a xs ih=>
    rw [mix,mem_span_cons]
    split
    · exact Or.inr (by simpa using ih (tail u))
    · exact Or.inl (ih _)

private theorem split_unique (a : Signal r) (xs : List (Signal r)) (new_ : a∉span xs)
    (u v : Signal r) (hu : u∈span xs) (hv : v∈span xs) (b c : Bool)
    (h : (if b then a ∆ u else u)=(if c then a ∆ v else v)) : b=c ∧ u=v := by
  cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true] at h ⊢
  · exact ⟨trivial,h⟩
  · exact False.elim (new_ (by simpa [h] using span_add xs u v hu hv))
  · exact False.elim (new_ (by simpa [←h] using span_add xs v u hv hu))
  · exact ⟨trivial,by simpa using h⟩

theorem mix_injective (xs : List (Signal r)) (free : Free xs) : Function.Injective (mix xs) := by
  intro u v eq
  induction xs with
  | nil=>ext i; exact Fin.elim0 i
  | cons a xs ih=>
    obtain ⟨front,back⟩ := split_unique _ _ free.1 _ _ (mix_mem xs (tail u))
      (mix_mem xs (tail v)) (head u) (head v) eq
    have same := ih free.2 back
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [head] using congrArg (·=true) front
    · exact (mem_tail u j).symm.trans ((Finset.ext_iff.mp same j).trans (mem_tail v j))

/-- Convert the recovered Boolean coefficient word into its set of active positions. -/
def positions (n : ℕ) (word : List Bool) : Signal n :=
  Finset.univ.filter fun i => word[i.val]?.getD false

@[simp] theorem head_positions (n : ℕ) (b : Bool) (bs : List Bool) :
    head (positions (n+1) (b::bs))=b := by cases b <;> simp [head,positions]

@[simp] theorem tail_positions (n : ℕ) (b : Bool) (bs : List Bool) :
    tail (positions (n+1) (b::bs))=positions n bs := by ext; simp [positions]

theorem mix_read (xs : List (Signal r)) (word : List Bool) (t : Signal r)
    (ok : Rails.bitReading xs word=some t) : mix xs (positions xs.length word)=t := by
  induction xs generalizing word t with
  | nil=>cases word <;> simp_all [Rails.bitReading,mix]
  | cons a xs ih=>
    cases word with
    | nil=>simp [Rails.bitReading] at ok
    | cons b bs=>
      obtain ⟨s,h,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp [mix,ih _ _ h]

end PhysicalPnp.ClauseSyndrome.Independent
