import PhysicalPnp.ClauseSyndromeIndependent

/-! Enumerate only the parity-label words compatible with the public syndrome.
At an independent column exactly one continuation is possible. A dependent
column accounts for one bit of ambiguity in every nonempty fiber. -/
namespace PhysicalPnp.ClauseSyndrome.Fiber

open Independent (mix head tail)
open scoped symmDiff

def prependBit (b : Bool) (s : Signal n) : Signal (n+1) :=
  let shifted := s.map (Fin.succEmb n)
  if b then insert 0 shifted else shifted

@[simp] theorem prefix_head (b : Bool) (s : Signal n) : head (prependBit b s)=b := by
  have no : (0 : Fin (n+1))∉s.map (Fin.succEmb n) := by simp [Finset.mem_map,Fin.succ_ne_zero]
  cases b <;> simp [prependBit,Independent.head,no]

@[simp] theorem prefix_tail (b : Bool) (s : Signal n) : tail (prependBit b s)=s := by
  ext j
  cases b <;> simp [prependBit,Fin.succ_ne_zero]

theorem separate (x y : Signal (n+1)) (h : head x=head y) (t : tail x=tail y) : x=y := by
  ext j
  refine Fin.cases ?_ (fun i=>?_) j
  · simpa [Independent.head] using congrArg (·=true) h
  · simpa using Finset.ext_iff.mp t i

@[simp] theorem rebuild (u : Signal (n+1)) : prependBit (head u) (tail u)=u :=
  separate _ _ (prefix_head ..) (prefix_tail ..)

private theorem prefix_inj (b : Bool) : Function.Injective (prependBit (n:=n) b) :=
  fun _ _ e=>by simpa using congrArg tail e

/-- At a possible branch the continuation is evaluated once. A failed test
uses no recursive call. Both cases charge the actual Gaussian membership test. -/
def branch (b : Bool) (ok : Bool) (next : Unit → Counted (List (Signal n))) :
    Counted (List (Signal (n+1))) :=
  if ok then
    let row:=next ()
    ⟨row.value.map (prependBit b),row.calls+1⟩
  else ⟨[],1⟩

def scan : (xs : List (Signal r)) → Signal r → Counted (List (Signal xs.length))
  | [],t=>⟨if t=∅ then [∅] else [],0⟩
  | a::xs,t=>
    let left:=branch false (gauss xs t) (fun _=>scan xs t)
    let right:=branch true (gauss xs (a ∆ t)) (fun _=>scan xs (a ∆ t))
    ⟨left.value++right.value,left.calls+right.calls⟩

def excess : List (Signal r) → ℕ
  | []=>0
  | a::xs=>if gauss xs a then excess xs+1 else excess xs

private theorem branch_mem (xs : List (Signal r)) (s : Signal r) (b : Bool) (u : Signal (xs.length+1))
    (ih : ∀v,v∈(scan xs s).value ↔ mix xs v=s) :
    u∈(branch b (gauss xs s) (fun _=>scan xs s)).value ↔ head u=b ∧ mix xs (tail u)=s := by
  constructor
  · intro h
    by_cases ok : gauss xs s=true
    · obtain ⟨v,m,rfl⟩ := List.mem_map.mp (by simpa [branch,ok] using h : u∈(scan xs s).value.map (prependBit b))
      exact ⟨prefix_head ..,by simpa using (ih v).mp m⟩
    · simp [branch,ok] at h
  · rintro ⟨hb,eq⟩
    have live : gauss xs s=true := (gauss_iff ..).mpr (eq ▸ Independent.mix_mem xs (tail u))
    simp only [branch,live,if_true,List.mem_map]
    exact ⟨tail u,(ih _).mpr eq,hb ▸ rebuild u⟩

theorem mem_scan (xs : List (Signal r)) (s : Signal r) (u : Signal xs.length) :
    u∈(scan xs s).value ↔ mix xs u=s := by
  induction xs generalizing s with
  | nil=>have empty : u=∅ := by ext i; exact Fin.elim0 i
         by_cases eq : s=∅ <;> simp [scan,Independent.mix,empty,eq,eq_comm]
  | cons a xs ih=>
    change u∈_++_ ↔ _
    rw [List.mem_append,branch_mem xs s false u (ih s),branch_mem xs (a ∆ s) true u (ih _)]
    cases h : head u with
    | false=>simp [Independent.mix,h]
    | true=>
      simp only [Independent.mix,h,Bool.true_eq_false,false_and,true_and,or_false,false_or,if_true]
      constructor <;> intro eq <;> simpa using congrArg (fun z : Signal r => a ∆ z) eq

theorem distinct (xs : List (Signal r)) (s : Signal r) : (scan xs s).value.Nodup := by
  induction xs generalizing s with
  | nil=>by_cases h : s=∅ <;> simp [scan,h]
  | cons a xs ih=>
    have one (b : Bool) (v : Signal r) :
        (branch b (gauss xs v) (fun _=>scan xs v)).value.Nodup := by
      by_cases ok : gauss xs v=true <;> simp [branch,ok,(ih v).map (prefix_inj b)]
    apply List.nodup_append.mpr ⟨one false _,one true _,?_⟩
    intro v l h
    have f := ((branch_mem xs s false v (mem_scan xs s)).mp l).1
    have t := ((branch_mem xs _ true v (mem_scan xs _)).mp h).1
    simp_all

private theorem shared (xs : List (Signal r)) (a s : Signal r) (ha : a∈span xs) :
    gauss xs (a ∆ s)=gauss xs s := by
  apply Bool.eq_iff_iff.mpr
  rw [gauss_iff,gauss_iff]
  exact ⟨fun h=>by simpa using span_add xs _ _ ha h,fun h=>span_add xs _ _ ha h⟩

private theorem exclusive (xs : List (Signal r)) (a s : Signal r) (ha : a∉span xs)
    (live : gauss xs s=true) : gauss xs (a ∆ s)=false := by
  apply Bool.eq_false_iff.mpr
  intro both
  apply ha
  simpa [symmDiff_left_comm] using span_add xs _ _ ((gauss_iff ..).mp live) ((gauss_iff ..).mp both)

theorem count (xs : List (Signal r)) (t : Signal r) :
    (scan xs t).value.length = if gauss xs t then 2^excess xs else 0 := by
  induction xs generalizing t with
  | nil=>by_cases ok : t=∅ <;> simp [scan,gauss,ok,excess]
  | cons a xs ih=>
    have gate : gauss (a::xs) t=(gauss xs t || gauss xs (a ∆ t)) := by
      apply Bool.eq_iff_iff.mpr; simp [gauss_iff,mem_span_cons]
    by_cases dep : gauss xs a=true
    · have same := shared xs a t ((gauss_iff ..).mp dep)
      cases h : gauss xs t <;> simp [scan,branch,gate,same,h,ih,excess,dep,pow_succ,Nat.mul_two]
    · by_cases live : gauss xs t=true
      · have blocked := exclusive xs a t (fun h=>dep ((gauss_iff ..).mpr h)) live
        simp [scan,branch,gate,live,blocked,ih,excess,dep]
      · cases h : gauss xs (a ∆ t) <;> simp [scan,branch,gate,live,h,ih,excess,dep]

end PhysicalPnp.ClauseSyndrome.Fiber
