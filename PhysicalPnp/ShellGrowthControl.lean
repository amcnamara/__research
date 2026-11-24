import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-! Exact synchronous OR aggregation at a single observer. Each processor's
load may see its own raw bit. Each update may consult the previous state at
that processor and at endpoints of incident graph edges. The lower bounds
allow any state type and rules depending on time and location. -/
namespace PhysicalPnp.ShellGrowthControl

/-- The children lists enumerate upward paths to the chosen observer. Updates
in the model may still send in either direction along every listed edge. -/
structure Rooted (V : Type*) where
  root : V
  kids : V → List V
  level : V → ℕ
  zero : level root=0
  only_zero : ∀v, level v=0 → v=root
  rise : ∀u v,v∈kids u → level v=level u+1
  incoming : ∀v,v≠root → ∃u,v∈kids u

def Near (G : Rooted V) (s v : V) := v=s ∨ v∈G.kids s ∨ s∈G.kids v

theorem local_level (G : Rooted V) {u v : V} (h : Near G u v) : G.level v ≤ G.level u+1 := by
  rcases h with rfl|down|up
  · omega
  · rw [G.rise u v down]
  · rw [G.rise v u up]; omega

structure Controller (G : Rooted V) (Q : Type*) where
  load : V → Bool → Q
  update : ℕ → (V→Q) → V → Q
  local_rule : ∀ t u v s, (∀ p, Near G s p → u p=v p) → update t u s=update t v s
  read : Q → Bool

def Controller.run {G : Rooted V} (C : Controller G Q) (x : V→Bool) : ℕ → V→Q
  | 0,p=>C.load p (x p)
  | t+1,p=>C.update t (C.run x t) p

def Controller.output {G : Rooted V} (C : Controller G Q) (x : V→Bool) (t : ℕ) :=
  C.read (C.run x t G.root)

def anyBit [Fintype V] (x : V→Bool) : Bool := decide (∃i,x i=true)

/-- The exact bit read need not be agreed upon beyond a radial cone. -/
theorem cone {G : Rooted V} (C : Controller G Q) (x y : V→Bool) (t : ℕ) (v : V)
    (same : ∀ p, G.level p ≤ G.level v+t → x p=y p) : C.run x t v=C.run y t v := by
  induction t generalizing v with
  | zero=>exact congrArg (C.load v) (same v (by omega))
  | succ t ih=>
    apply C.local_rule
    intro p near
    apply ih
    intro u hu
    have hp:=local_level G near
    exact same _ (by omega)

/-- A single distant raw input witnesses the lower bound on exact OR. -/
theorem necessary [Fintype V] {G : Rooted V} (C : Controller G Q) (t : ℕ)
    (correct : ∀x,C.output x t=anyBit x) (p : V) : G.level p ≤ t := by
  classical
  by_contra! early
  let a : V→Bool := fun _=>false
  let b : V→Bool := fun i=>decide (i=p)
  have same:=cone C a b t G.root (fun u near=>by
    have ne : u≠p := by rintro rfl; rw [G.zero] at near; omega
    simp [a,b,ne])
  have equal := congrArg C.read same
  change C.output a t=C.output b t at equal
  rw [correct,correct] at equal
  simp [anyBit,a,b] at equal

/-- Only the listed children and one retained local bit are read. -/
def joinKids (G : Rooted V) (x : V→Bool) (s : V) := x s || (G.kids s).any x

def flood (G : Rooted V) : Controller G Bool where
  load _ b:=b
  update _ x s:=joinKids G x s
  local_rule _ x y s eq:=by
    unfold joinKids
    rw [eq s (Or.inl rfl)]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨v,h,one⟩=>⟨v,h,(eq v (Or.inr (Or.inl h))) ▸ one⟩,
      fun ⟨v,h,one⟩=>⟨v,h,(eq v (Or.inr (Or.inl h))).symm ▸ one⟩⟩
  read:=id

private theorem shift (G : Rooted V) (x : V→Bool) (t : ℕ) :
    (flood G).run (joinKids G x) t=(flood G).run x (t+1) := by
  induction t with
  | zero=>rfl
  | succ t ih=>exact congrArg (joinKids G) ih

private theorem reaches (G : Rooted V) (x : V→Bool) (t : ℕ) (v : V) (one : x v=true)
    (close : G.level v ≤ t) : (flood G).run x t G.root=true := by
  induction t generalizing x v with
  | zero=>
    have e:=G.only_zero v (by omega)
    subst v; exact one
  | succ t ih=>
    rw [←shift]
    by_cases root : v=G.root
    · subst v; exact ih (joinKids G x) G.root (by simp [joinKids,one]) (by rw [G.zero]; omega)
    · obtain ⟨u,h⟩:=G.incoming v root
      apply ih _ u
      · simp only [joinKids,Bool.or_eq_true,List.any_eq_true]
        exact Or.inr ⟨v,h,one⟩
      · rw [G.rise u v h] at close; omega

private theorem dark (G : Rooted V) (t : ℕ) : (flood G).run (fun _=>false) t = fun _=>false := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    funext v
    change joinKids G ((flood G).run (fun _=>false) t) v=false
    simp [ih,joinKids]

theorem sufficient [Fintype V] (G : Rooted V) (t : ℕ) (radius : ∀v,G.level v ≤ t) (x : V→Bool) :
    (flood G).output x t=anyBit x := by
  classical
  by_cases h:∃i,x i=true
  · obtain ⟨i,on⟩:=h
    simpa [Controller.output,anyBit,show (∃j,x j=true) from ⟨i,on⟩,flood] using reaches G x t i on (radius i)
  · have z : x=fun _=>false := funext (fun i=>Bool.eq_false_iff.mpr (fun on=>h ⟨i,on⟩))
    subst x
    change (flood G).run (fun _=>false) t G.root=anyBit (fun _ : V=>false)
    simp [dark,anyBit]

end PhysicalPnp.ShellGrowthControl
