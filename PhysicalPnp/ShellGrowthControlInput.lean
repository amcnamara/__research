import PhysicalPnp.ShellGrowthControlGraphs

/-! Input availability is part of the timing convention. A preinitialized
record places one freely chosen bit at every site before tick zero. The serial
experiment instead starts input-independent and delivers bit j to the root on
update j+1. The emitter supplies no later bits to earlier updates. -/
namespace PhysicalPnp.ShellGrowthControl

def endpoint (h : ℕ) : Fin (size h) := ⟨0,size_pos h⟩

theorem endpoint_lower (C : Controller (line (endpoint h)) Q) (t : ℕ)
    (correct : ∀ x : Fin (size h)→Bool,C.output x t=anyBit x) : size h-1 ≤ t := by
  have pos:=size_pos h
  let farEnd : Fin (size h):=⟨size h-1,by omega⟩
  simpa [line,endpoint,farEnd,Nat.dist_zero_left] using necessary C t correct farEnd

theorem endpoint_time (h t : ℕ) :
    (∃C : Controller (line (endpoint h)) Bool, ∀x,C.output x t=anyBit x) ↔ size h-1 ≤ t := by
  constructor
  · rintro ⟨C,correct⟩; exact endpoint_lower C t correct
  · intro wait
    refine ⟨flood _,sufficient _ _ (fun v=>?_)⟩
    change Nat.dist 0 v.val ≤ t
    have cap:=v.isLt
    rw [Nat.dist_zero_left]
    omega

structure Inlet (G : Rooted V) (Q : Type*) where
  initial : V→Q
  update : ℕ → (V→Q) → V → Option Bool → Q
  local_rule : ∀ t a b s bit,(∀v,Near G s v→a v=b v) → update t a s bit=update t b s bit
  read : Q→Bool

def sample (x : Fin n→Bool) (t : ℕ) : Option Bool := if h:t<n then some (x ⟨t,h⟩) else none

def Inlet.run [DecidableEq V] {G : Rooted V} (C : Inlet G Q) (x : Fin n→Bool) : ℕ→V→Q
  | 0=>C.initial
  | t+1=>fun v=>C.update t (C.run x t) v (if v=G.root then sample x t else none)

def Inlet.output [DecidableEq V] {G : Rooted V} (C : Inlet G Q) (x : Fin n→Bool) (t : ℕ) :=
  C.read (C.run x t G.root)

theorem same_prefix [DecidableEq V] {G : Rooted V} (C : Inlet G Q) (x y : Fin n→Bool) (t : ℕ)
    (same : ∀i,i.val<t → x i=y i) : C.run x t=C.run y t := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have val : sample x t=sample y t := by
      unfold sample
      split
      · exact congrArg some (same _ (by simp))
      · rfl
    simp only [Inlet.run,val,ih (fun i h=>same i (by omega))]

theorem serial_lower [DecidableEq V] {G : Rooted V} (C : Inlet G Q) (n t : ℕ)
    (correct : ∀x : Fin n→Bool,C.output x t=anyBit x) : n ≤ t := by
  by_contra! early
  let a : Fin n→Bool:=fun _=>false
  let b : Fin n→Bool:=fun j=>j.val==t
  have near:=same_prefix C a b t (fun j hj=>by simp [a,b,show j.val≠t by omega])
  have eq:=congrArg (fun f=>C.read (f G.root)) near
  change C.output a t=C.output b t at eq
  rw [correct,correct] at eq
  have on : ∃j,b j=true := ⟨⟨t,early⟩,by simp [b]⟩
  simp [a,anyBit,on] at eq

def latch (G : Rooted V) : Inlet G Bool where
  initial _:=false
  update _ row v bit:=row v || bit.getD false
  local_rule _ _ _ s _ h:=by rw [h s (Or.inl rfl)]
  read:=id

theorem latch_spec [DecidableEq V] (G : Rooted V) (x : Fin n→Bool) (t : ℕ) :
    (latch G).output x t=true ↔ ∃ j : Fin n,j.val<t ∧ x j=true := by
  induction t with
  | zero=>simp [Inlet.output,Inlet.run,latch]
  | succ t ih=>
    change ((latch G).run x t G.root || (if G.root=G.root then sample x t else none).getD false)=true ↔ _
    rw [if_pos rfl,Bool.or_eq_true]
    change (latch G).output x t=true ∨ (sample x t).getD false=true ↔ _
    rw [ih]
    by_cases ready:t<n
    · simp only [sample,dif_pos ready,Option.getD_some]
      constructor
      · rintro (⟨j,less,bit⟩|bit)
        · exact ⟨j,by omega,bit⟩
        · exact ⟨⟨t,ready⟩,by simp,bit⟩
      · rintro ⟨j,less,bit⟩
        by_cases eq:j.val=t
        · have same:j=⟨t,ready⟩:=Fin.ext eq
          exact Or.inr (same ▸ bit)
        · exact Or.inl ⟨j,by omega,bit⟩
    · simp only [sample,dif_neg ready,Option.getD_none,Bool.false_eq_true,or_false]
      constructor <;> rintro ⟨j,less,bit⟩ <;> exact ⟨j,by have :=j.isLt; omega,bit⟩

theorem serial_time [DecidableEq V] (G : Rooted V) (n t : ℕ) :
    (∃C : Inlet G Bool, ∀x : Fin n→Bool,C.output x t=anyBit x) ↔ n ≤ t := by
  constructor
  · rintro ⟨C,ok⟩; exact serial_lower C n t ok
  · intro enough
    refine ⟨latch G,fun x=>?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [latch_spec]
    simp only [anyBit,decide_eq_true_eq]
    exact ⟨fun ⟨i,_,on⟩=>⟨i,on⟩,fun ⟨i,on⟩=>⟨i,by have :=i.isLt; omega,on⟩⟩

instance treeEquality (h : ℕ) : DecidableEq (Node h) := (number h).injective.decidableEq

/-- All four alternatives range over the same raw ordered m-bit vector.
The same m processors are available on either graph, with m=2^(h+1)-1. -/
theorem matched (h t : ℕ) :
    Fintype.card (Node h)=Fintype.card (Fin (size h)) ∧
    ((∃C : Controller (tree h) Bool,∀ x : Fin (size h)→Bool,
      C.output (x∘number h) t=anyBit x) ↔ h ≤ t) ∧
    ((∃C : Controller (line (endpoint h)) Bool,∀ x,C.output x t=anyBit x) ↔ size h-1 ≤ t) ∧
    ((∃C : Inlet (tree h) Bool,∀ x : Fin (size h)→Bool,C.output x t=anyBit x) ↔ size h ≤ t) ∧
    ((∃C : Inlet (line (endpoint h)) Bool,∀ x : Fin (size h)→Bool,C.output x t=anyBit x) ↔ size h ≤ t) :=
  ⟨by simp [node_count],tree_time h t,endpoint_time h t,serial_time _ _ _,serial_time _ _ _⟩

end PhysicalPnp.ShellGrowthControl
