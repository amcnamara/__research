import PhysicalPnp.WiringBooleanScalarBalanced
import PhysicalPnp.WiringBooleanScalarPorts

/-! Padding the unused leaves of the balanced circuit by constants gives the
exact multiplicative-depth criterion for every channel count. Each live input
is assigned to its own leaf. The criterion also holds when the inputs are
the separately compiled matched phase ports. -/

namespace PhysicalPnp.WiringBooleanScalar.Depth

private theorem mapped (v : Vector α n) (f : α → β) :
    (v.map f).get = fun i => f (v.get i) := by
  funext i
  change (v.map f)[i.val] = f v[i.val]
  rw [Vector.getElem_map]

/-- An input position can be wired to a new input or tied to field zero. -/
def Expr.rewire (port : I → Option J) : Expr I → Expr J
  | .wire i => match port i with
    | none => .constant 0
    | some j => .wire j
  | .constant c => .constant c
  | .add p q => .add (p.rewire port) (q.rewire port)
  | .sub p q => .sub (p.rewire port) (q.rewire port)

private theorem Expr.rewire_run [Ring R] (p : Expr I) (port : I → Option J)
    (a : Field5 → R) (x : J → R) :
    (p.rewire port).run a x = p.run a (fun i => (port i).elim (a 0) x) := by
  induction p with
  | wire i => cases h : port i <;> simp [rewire,run,h]
  | constant => rfl
  | add p q hp hq => simp only [rewire,run,hp,hq]
  | sub p q hp hq => simp only [rewire,run,hp,hq]

def Circuit.rewire (port : I → Option J) : Circuit I k n → Circuit J k n
  | .initial out => .initial (out.map (Expr.rewire port))
  | .step prev g => .step (prev.rewire port) g

theorem Circuit.rewire_run [Ring R] (p : Circuit I k n) (port : I → Option J)
    (a : Field5 → R) (x : J → R) :
    (p.rewire port).run a x = p.run a (fun i => (port i).elim (a 0) x) := by
  induction p with
  | initial out =>
    apply Vector.ext
    intro i hi
    change ((out.map (Expr.rewire port)).map (fun u => u.run a x)).get ⟨i,hi⟩ = _
    change _ = (out.map (fun u => u.run a (fun i => (port i).elim (a 0) x))).get ⟨i,hi⟩
    simp only [mapped,Expr.rewire_run]
  | step prev g ih => simp only [rewire,run,ih]

private theorem Expr.rewire_cost (port : I → Option J) (e : Expr I) :
    (e.rewire port).additions = e.additions := by
  induction e with
  | wire i => cases h : port i <;> simp [rewire,h,additions]
  | constant => rfl
  | add p q hp hq => simp [rewire,additions,hp,hq]
  | sub p q hp hq => simp [rewire,additions,hp,hq]

theorem Circuit.rewire_cost (p : Circuit I k n) (port : I → Option J) :
    (p.rewire port).multiplications = p.multiplications ∧ (p.rewire port).additions = p.additions := by
  induction p with
  | initial out => simp [rewire,multiplications,additions,mapped,Expr.rewire_cost]
  | step prev g ih => simp only [rewire,multiplications,additions,ih.1,ih.2,and_self]

namespace Balanced

private def clip (r : ℕ) (u : Input k 1) : Option (Fin r) :=
  if h : 4*u.1.val+u.2.val < r then some ⟨_,h⟩ else none

private theorem assigned (r k : ℕ) (capacity : r ≤ 4*2^k) (i : Fin r) :
    ∃ u : Input k 1, clip r u=some i := by
  have range_ : i.val/4 < leaves k 1 := by rw [leaves_eq,mul_one]; have := i.isLt; omega
  let u : Input k 1 := (⟨i.val/4,range_⟩, ⟨i.val%4,Nat.mod_lt _ (by decide)⟩)
  have place : 4*u.1.val+u.2.val=i.val := by dsimp [u]; omega
  exact ⟨u,by simp [clip,place,i.isLt]⟩

/-- A table of actual instructions indexed by the requested depth and number of inputs. -/
def reader (r k : ℕ) : Circuit (Fin r) k 1 := (forest k 1).rewire (clip r)

theorem read_zero (r k : ℕ) (capacity : r ≤ 4*2^k) (s : Fin r → Bool) :
    ((reader r k).run id (fun i => bit (s i))).get 0=0 ↔ ∀ i,s i=false := by
  rw [reader,Circuit.rewire_run]
  let extended (u : Input k 1) := (clip r u).elim false s
  have same : (fun u : Input k 1 => (clip r u).elim (id (0:Field5)) (fun i => bit (s i))) =
      fun u => bit (extended u) := by
    funext u
    cases h : clip r u <;> simp [extended,h,bit]
  rw [same,exact]
  constructor
  · intro all i
    obtain ⟨u,at_⟩ := assigned r k capacity i
    simpa [extended,at_] using all u
  · intro all u
    cases h : clip r u <;> simp [extended,h,all]

theorem reader_work (r k : ℕ) :
    (reader r k).multiplications+2 = 2*2^k ∧ (reader r k).additions+2 = 5*2^k := by
  have h := (forest k 1).rewire_cost (clip r)
  simpa only [reader,h.1,h.2,mul_one] using And.intro (product_count k 1) (addition_count k 1)

end Balanced

/-- `k` layers suffice exactly up to four times two to the power `k`.
The public upper has `2·2^k−2` products and `5·2^k−2` additions or subtractions. -/
theorem exact_budget (r k : ℕ) :
    (∃ p : Circuit (Fin r) k 1, ∀ s : Fin r → Bool,
      (p.run id (fun i => bit (s i))).get 0 = 0 ↔ ∀ i,s i=false) ↔ r ≤ 4*2^k := by
  constructor
  · rintro ⟨p,ok⟩
    simpa only [Fintype.card_fin] using p.lower 0 ok
  · exact fun h => ⟨Balanced.reader r k,Balanced.read_zero r k h⟩

/-- A separate matched raw file supplies each bit of the input vector and
the final scalar is observed through the elliptic curve trace. -/
theorem port_budget (side r k : ℕ) :
    (∃ p : Circuit (Fin r) k 1, Ports.Calibrated side (p.polynomial 0)) ↔ r ≤ 4*2^k := by
  simpa only [Ports.calibrated_iff,Isolates,Circuit.evaluates] using exact_budget r k

end PhysicalPnp.WiringBooleanScalar.Depth
