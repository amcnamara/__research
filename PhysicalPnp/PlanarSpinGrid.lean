import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A rectangular nearest-neighbor layout for numbered Boolean factors of
arity at most three. A missing input carries false. Horizontal variable
tracks and three vertical port tracks share each interior site. -/

namespace PhysicalPnp.PlanarSpinGrid

structure Problem (v m : ℕ) where
  port : Fin m → Fin 3 → Option (Fin v)
  gate : Fin m → (Fin 3 → Bool) → Bool

def values (D : Problem v m) (s : Fin v → Bool) (j : Fin m) (k : Fin 3) : Bool :=
  (D.port j k).elim false s

def Satisfied (D : Problem v m) (s : Fin v → Bool) := ∀ j, D.gate j (values D s j)=true

instance (D : Problem v m) (s : Fin v → Bool) : Decidable (Satisfied D s) :=
  inferInstanceAs (Decidable (∀ j, D.gate j (values D s j)=true))

abbrev Site (v m : ℕ) := Fin (v+1) × Fin (m+1)

inductive Bit (v m : ℕ) where
  | horizontal (i : Fin v) (c : Fin (m+1))
  | vertical (r : Fin (v+1)) (j : Fin m) (k : Fin 3)
  deriving DecidableEq, Fintype

abbrev State (v m : ℕ) := Bit v m → Bool

def loc : Bit v m → Site v m
  | .horizontal i c => (i.succ,c)
  | .vertical r j _ => (r,j.succ)

def channel : Bit v m → Fin 4
  | .horizontal _ _ => 0
  | .vertical _ _ k => k.succ

theorem layout_injective (v m : ℕ) : Function.Injective (fun f : Bit v m => (loc f,channel f)) := by
  intro a b same
  have ne (k : Fin 3) : (0:Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
  cases a <;> cases b <;> simp_all [loc,channel,ne]

theorem site_capacity (p : Site v m) : (Finset.univ.filter (fun b : Bit v m => loc b=p)).card ≤ 4 := by
  let slot (b : {j : Bit v m // loc j=p}) : Fin 4 := channel b.val
  have hi : Function.Injective slot := by
    intro a b eq
    exact Subtype.ext (layout_injective v m (Prod.ext (a.property.trans b.property.symm) eq))
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective slot hi

inductive Term (v m : ℕ) where
  | horizontal (i : Fin v) (j : Fin m)
  | vertical (i : Fin v) (j : Fin m) (k : Fin 3)
  | bind (j : Fin m) (k : Fin 3)
  | gate (j : Fin m)
  deriving DecidableEq, Fintype

def support (D : Problem v m) : Term v m → List (Bit v m)
  | .horizontal i j => [.horizontal i j.castSucc,.horizontal i j.succ]
  | .vertical i j k => [.vertical i.castSucc j k,.vertical i.succ j k]
  | .bind j k => match D.port j k with
    | some i => [.vertical i.succ j k,.horizontal i j.succ]
    | none => [.vertical 0 j k]
  | .gate j => [.vertical 0 j 0,.vertical 0 j 1,.vertical 0 j 2]

def check (D : Problem v m) (x : State v m) : Term v m → Bool
  | .horizontal i j => x (.horizontal i j.castSucc) == x (.horizontal i j.succ)
  | .vertical i j k => x (.vertical i.castSucc j k) == x (.vertical i.succ j k)
  | .bind j k => match D.port j k with
    | some i => x (.vertical i.succ j k) == x (.horizontal i j.succ)
    | none => !(x (.vertical 0 j k))
  | .gate j => D.gate j (fun k => x (.vertical 0 j k))

theorem check_local (D : Problem v m) (f : Term v m) (x y : State v m)
    (agree : ∀ b ∈ support D f, x b=y b) : check D x f = check D y f := by
  cases f with
  | horizontal i j => simp_all [support,check]
  | vertical i j k => simp_all [support,check]
  | bind j k => cases h : D.port j k <;> simp_all [support,check]
  | gate j =>
    apply congrArg (D.gate j)
    funext k
    apply agree
    fin_cases k <;> simp [support]

theorem arity_le (D : Problem v m) (f : Term v m) : (support D f).length ≤ 3 := by
  cases f with
  | bind j k => cases h : D.port j k <;> simp [support,h]
  | _ => simp [support]

def near (a b : Site v m) := Nat.dist a.1.val b.1.val + Nat.dist a.2.val b.2.val ≤ 1

theorem support_near (D : Problem v m) (f : Term v m) (a b : Bit v m)
    (ha : a ∈ support D f) (hb : b ∈ support D f) : near (loc a) (loc b) := by
  cases f with
  | horizontal i j =>
    simp [support] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [near,loc,Nat.dist]
  | vertical i j k =>
    simp [support] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [near,loc,Nat.dist]
  | bind j k =>
    cases h : D.port j k with
    | some i =>
      simp [support,h] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [near,loc]
    | none => simp_all [support,near,loc]
  | gate j =>
    simp [support] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> simp [near,loc]

theorem boundary_incident_iff (D : Problem v m) (hm : 0<m) (i : Fin v) (f : Term v m) :
    .horizontal i 0 ∈ support D f ↔ f=.horizontal i ⟨0,hm⟩ := by
  have ns (j : Fin m) : (0:Fin (m+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  have nz (j : Fin m) : (0:Fin (m+1))=j.castSucc ↔ j=⟨0,hm⟩ := by
    constructor
    · intro h
      have v : (0:ℕ)=j.val := congrArg (fun c : Fin (m+1) => c.val) h
      exact Fin.ext v.symm
    · rintro rfl; rfl
  cases f with
  | horizontal i' j => simp [support,ns,nz,show i=i' ↔ i'=i from eq_comm]
  | vertical i' j k => simp [support]
  | bind j k => cases h : D.port j k <;> simp [support,h,ns]
  | gate j => simp [support]

def energy (D : Problem v m) (x : State v m) : ℕ :=
  (Finset.univ.filter (fun f => check D x f=false)).card

theorem energy_zero (D : Problem v m) (x : State v m) :
    energy D x=0 ↔ ∀ f, check D x f=true := by
  simp [energy,Finset.card_eq_zero,Finset.eq_empty_iff_forall_not_mem]

def extend (D : Problem v m) (s : Fin v → Bool) : State v m
  | .horizontal i _ => s i
  | .vertical _ j k => values D s j k

def read (x : State v m) (i : Fin v) := x (.horizontal i 0)

theorem extend_zero (D : Problem v m) (s : Fin v → Bool) :
    energy D (extend D s)=0 ↔ Satisfied D s := by
  rw [energy_zero]
  constructor
  · intro h j
    exact h (.gate j)
  · intro h f
    cases f with
    | horizontal i j => simp [check,extend]
    | vertical i j k => simp [check,extend]
    | bind j k => cases p : D.port j k <;> simp [check,extend,values,p]
    | gate j => exact h j

private theorem constant_line {n : ℕ} (u : Fin (n+1) → Bool)
    (adjacent : ∀ j : Fin n, u j.castSucc=u j.succ) (j : Fin (n+1)) : u j=u 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact (adjacent j).symm.trans ih

/-- A zero-energy grid is completely forced once the left column is read. -/
theorem forced (D : Problem v m) (x : State v m) (zero : energy D x=0) : x=extend D (read x) := by
  have ok := (energy_zero D x).mp zero
  have hor (i : Fin v) := constant_line (fun c => x (.horizontal i c))
    (fun j => by simpa [check] using ok (.horizontal i j))
  have vert (j : Fin m) (k : Fin 3) := constant_line (fun r => x (.vertical r j k))
    (fun i => by simpa [check] using ok (.vertical i j k))
  funext b
  cases b with
  | horizontal i c => exact hor i c
  | vertical r j k =>
    have eq : x (.vertical r j k)=x (.vertical 0 j k) := vert j k r
    rw [eq]
    change x (.vertical 0 j k) = (D.port j k).elim false (read x)
    have pin := ok (.bind j k)
    cases p : D.port j k with
    | none => simpa [check,p] using pin
    | some i =>
      have glue : x (.vertical i.succ j k) = x (.horizontal i j.succ) := by simpa [check,p] using pin
      exact (vert j k i.succ).symm.trans (glue.trans (hor i j.succ))

theorem satisfied_of_zero (D : Problem v m) (x : State v m) (h : energy D x=0) : Satisfied D (read x) :=
  (extend_zero D (read x)).mp ((congrArg (energy D) (forced D x h)).symm.trans h)

def groundEquiv (D : Problem v m) :
    {x : State v m // energy D x=0} ≃ {s : Fin v → Bool // Satisfied D s} where
  toFun x := ⟨read x.val,satisfied_of_zero D x.val x.property⟩
  invFun s := ⟨extend D s.val,(extend_zero D s.val).mpr s.property⟩
  left_inv x := Subtype.ext (forced D x.val x.property).symm
  right_inv _ := rfl

abbrev Sector (i : Fin v) (m : ℕ) (b : Bool) := {x : State v m // x (.horizontal i 0)=b}

instance (i : Fin v) (m : ℕ) (b : Bool) : Nonempty (Sector i m b) := ⟨⟨fun _ => b,rfl⟩⟩

def sectorCost (D : Problem v m) (i : Fin v) (b : Bool) (x : Sector i m b) := energy D x.val

def sectorGroundEquiv (D : Problem v m) (i : Fin v) (b : Bool) :
    {x : Sector i m b // sectorCost D i b x=0} ≃ {s : Fin v → Bool // s i=b ∧ Satisfied D s} where
  toFun x := ⟨read x.val.val,x.val.property,satisfied_of_zero D _ x.property⟩
  invFun s := ⟨⟨extend D s.val,s.property.1⟩,(extend_zero D s.val).mpr s.property.2⟩
  left_inv x := Subtype.ext (Subtype.ext (forced D _ x.property).symm)
  right_inv _ := rfl

theorem sector_ground_count (D : Problem v m) (i : Fin v) (b : Bool) :
    Fintype.card {x : Sector i m b // sectorCost D i b x=0} =
    Fintype.card {s : Fin v → Bool // s i=b ∧ Satisfied D s} :=
  Fintype.card_congr (sectorGroundEquiv D i b)

private def otherBits (i : Fin v) (m : ℕ) (b : Bool) : Sector i m b ≃
    ({j : Bit v m // j ≠ .horizontal i 0} → Bool) where
  toFun x j := x.val j.val
  invFun u := ⟨fun j => if h : j = .horizontal i 0 then b else u ⟨j,h⟩,by simp⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases h : j = .horizontal i 0
    · subst j; simp [x.property]
    · simp [h]
  right_inv u := by funext j; simp [j.property]

theorem sector_sizes (i : Fin v) (m : ℕ) : Fintype.card (Sector i m false) = Fintype.card (Sector i m true) :=
  Fintype.card_congr ((otherBits i m false).trans (otherBits i m true).symm)

def cap (v m : ℕ) := 4*(v+1)*m

private def termEquiv (v m : ℕ) : Term v m ≃
    (Fin v × Fin m) ⊕ (Fin v × Fin m × Fin 3) ⊕ (Fin m × Fin 3) ⊕ Fin m where
  toFun
    | .horizontal i j => .inl (i,j)
    | .vertical i j k => .inr (.inl (i,j,k))
    | .bind j k => .inr (.inr (.inl (j,k)))
    | .gate j => .inr (.inr (.inr j))
  invFun
    | .inl (i,j) => .horizontal i j
    | .inr (.inl (i,j,k)) => .vertical i j k
    | .inr (.inr (.inl (j,k))) => .bind j k
    | .inr (.inr (.inr j)) => .gate j
  left_inv f := by cases f <;> rfl
  right_inv f := by rcases f with _|(_|(_|_)) <;> rfl

theorem term_count (v m : ℕ) : Fintype.card (Term v m)=cap v m := by
  rw [Fintype.card_congr (termEquiv v m)]
  simp [cap]
  ring

theorem sectorCost_le (D : Problem v m) (i : Fin v) (b : Bool) (x : Sector i m b) :
    sectorCost D i b x ≤ cap v m := (Finset.card_le_univ _).trans_eq (term_count v m)

theorem energy_le (D : Problem v m) (x : State v m) : energy D x ≤ cap v m :=
  (Finset.card_le_univ _).trans_eq (term_count v m)

theorem grid_area (v m : ℕ) : Fintype.card (Site v m) = (v+1)*(m+1) := by simp [Site]

theorem bit_bound (v m : ℕ) : Fintype.card (Bit v m) ≤ 4*((v+1)*(m+1)) := by
  have h := Fintype.card_le_of_injective _ (layout_injective v m)
  simpa [grid_area,Nat.mul_comm] using h

end PhysicalPnp.PlanarSpinGrid
