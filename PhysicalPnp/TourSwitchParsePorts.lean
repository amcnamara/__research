import PhysicalPnp.GroundReadoutBinarySolverCost
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! A checked pair of row and column ports for a loop-free matrix of degree two.
There is one collision clause per column. Hall's theorem proves existence only;
the public two-literal solver constructs the matching. -/
namespace PhysicalPnp.TourSwitchParse

abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool
abbrev Site (n : ℕ) := Fin n

def neighbors (f : Fin n → Bool) : List (Fin n) := (List.finRange n).filter f

@[simp] theorem mem_neighbors (f : Fin n → Bool) (i : Fin n) : i∈neighbors f ↔ f i=true := by
  simp [neighbors]

theorem neighbors_nodup (f : Fin n → Bool) : (neighbors f).Nodup :=
  (List.nodup_finRange n).filter _

structure Regular (A : Matrix n) : Prop where
  positive : 0<n
  diagonal : ∀i,A i i=false
  rows : ∀i,(neighbors (A i)).length=2
  cols : ∀j,(neighbors (fun i=>A i j)).length=2

structure Census (n : ℕ) where
  row : Vector (List (Fin n)) n
  col : Vector (List (Fin n)) n

def census (A : Matrix n) : Census n :=
  ⟨Vector.ofFn (fun i=>neighbors (A i)),Vector.ofFn (fun j=>neighbors (fun i=>A i j))⟩

def validate (A : Matrix n) (C : Census n) : Bool :=
  decide (0<n) && (List.finRange n).all (fun i=>
    !A i i && (C.row[i.val].length==2) && (C.col[i.val].length==2))

theorem validate_iff (A : Matrix n) : validate A (census A)=true ↔ Regular A := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,Bool.not_eq_true',beq_iff_eq,census,Vector.getElem_ofFn,Fin.eta]
  constructor
  · rintro ⟨h,q⟩
    exact ⟨h,fun i=>(q i).1.1,fun i=>(q i).1.2,fun i=>(q i).2⟩
  · intro h
    exact ⟨h.positive,fun i=>⟨⟨h.diagonal i,h.rows i⟩,h.cols i⟩⟩

def portsOf (fallback : α) : List α → α×α
  | [a,b] => (a,b)
  | _ => (fallback,fallback)

private theorem portsOf_spec (i : α) (l : List α) (two : l.length=2) (nd : l.Nodup) :
    (portsOf i l).1≠(portsOf i l).2 ∧ ∀j,j∈l ↔ j=(portsOf i l).1 ∨ j=(portsOf i l).2 := by
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp two
  simpa [portsOf] using (show a≠b ∧ ∀j,j=a ∨ j=b ↔ j=a ∨ j=b from
    ⟨by simpa using nd,fun _=>Iff.rfl⟩)

structure Ports (n : ℕ) where
  rows : Vector (Fin n × Fin n) n
  cols : Vector (Fin n × Fin n) n

def Ports.row (P : Ports n) (i : Fin n) := P.rows[i.val]
def Ports.col (P : Ports n) (j : Fin n) := P.cols[j.val]

def Census.ports (C : Census n) : Ports n :=
  ⟨Vector.ofFn (fun i=>portsOf i C.row[i.val]),Vector.ofFn (fun j=>portsOf j C.col[j.val])⟩

structure Incidence (A : Matrix n) (P : Ports n) : Prop where
  row_ne : ∀i,(P.row i).1 ≠ (P.row i).2
  col_ne : ∀j,(P.col j).1 ≠ (P.col j).2
  row_mem : ∀i j,A i j=true ↔ j=(P.row i).1 ∨ j=(P.row i).2
  col_mem : ∀i j,A i j=true ↔ i=(P.col j).1 ∨ i=(P.col j).2

theorem incidence (A : Matrix n) (h : Regular A) : Incidence A (census A).ports := by
  have row i := portsOf_spec i (neighbors (A i)) (h.rows i) (neighbors_nodup _)
  have col j := portsOf_spec j (neighbors (fun i=>A i j)) (h.cols j) (neighbors_nodup _)
  refine ⟨fun i=>?_,fun j=>?_,fun i j=>?_,fun i j=>?_⟩
  · simpa [Ports.row,Census.ports,census] using (row i).1
  · simpa [Ports.col,Census.ports,census] using (col j).1
  · simpa [Ports.row,Census.ports,census] using (row i).2 j
  · simpa [Ports.col,Census.ports,census] using (col j).2 i

def pick (p : α×α) (b : Bool) := if b then p.2 else p.1

def Ports.select (P : Ports n) (x : Fin n→Bool) (i : Fin n) := pick (P.row i) (x i)

def Ports.bit (P : Ports n) (i j : Fin n) := decide (j=(P.row i).2)

variable {n : ℕ} {A : Matrix n} {P : Ports n}

theorem selected_edge (h : Incidence A P) (x : Fin n→Bool) (i : Fin n) :
    A i (P.select x i)=true := by
  apply (h.row_mem ..).mpr
  cases hb : x i <;> simp [Ports.select,pick,hb]

theorem selected_iff (h : Incidence A P) (x : Fin n→Bool) {i j : Fin n} (edge : A i j=true) :
    P.select x i=j ↔ x i=P.bit i j := by
  rcases (h.row_mem i j).mp edge with rfl|rfl
  · cases hv:x i <;> simp [Ports.select,pick,hv,Ports.bit,h.row_ne i,Ne.symm (h.row_ne i)]
  · cases hv:x i <;> simp [Ports.select,pick,hv,Ports.bit,h.row_ne i]

def Ports.collision (P : Ports n) (j : Fin n) : GroundReadoutBinary.Clause n :=
  let p := P.col j
  ((p.1,!(P.bit p.1 j)),(p.2,!(P.bit p.2 j)))

def Ports.clauses (P : Ports n) := List.ofFn P.collision

private theorem collision_iff (h : Incidence A P) (x : Fin n→Bool) (j : Fin n) :
    GroundReadoutBinary.clause (P.collision j) x=true ↔
      ¬(P.select x (P.col j).1=j ∧ P.select x (P.col j).2=j) := by
  have l := (h.col_mem (P.col j).1 j).mpr (Or.inl rfl)
  have r := (h.col_mem (P.col j).2 j).mpr (Or.inr rfl)
  rw [selected_iff h x l,selected_iff h x r]
  simp only [GroundReadoutBinary.clause,Ports.collision,Bool.or_eq_true,beq_iff_eq]
  cases x (P.col j).1 <;> cases x (P.col j).2 <;> cases P.bit (P.col j).1 j <;>
    cases P.bit (P.col j).2 j <;> decide

theorem clauses_iff (h : Incidence A P) (x : Fin n→Bool) :
    GroundReadoutBinary.holds P.clauses x ↔ Function.Injective (P.select x) := by
  have scan : GroundReadoutBinary.holds P.clauses x ↔
      ∀j,¬(P.select x (P.col j).1=j ∧ P.select x (P.col j).2=j) := by
    simp [GroundReadoutBinary.holds,Ports.clauses,collision_iff h]
  rw [scan]
  constructor
  · intro ok i k same
    let j := P.select x i
    have hi : P.select x i=j := rfl
    have hk : P.select x k=j := same.symm
    have ei := (h.col_mem i j).mp (hi ▸ selected_edge h x i)
    have ek := (h.col_mem k j).mp (hk ▸ selected_edge h x k)
    rcases ei with li|ri <;> rcases ek with lk|rk
    · exact li.trans lk.symm
    · exact (ok j ⟨li ▸ hi,rk ▸ hk⟩).elim
    · exact (ok j ⟨lk ▸ hk,ri ▸ hi⟩).elim
    · exact ri.trans rk.symm
  · rintro inj j ⟨l,r⟩
    exact h.col_ne j (inj (l.trans r.symm))

/-- Double-counting the incoming and outgoing ports gives the Hall condition
for every set of rows, independently of the numbering of the matrix. -/
theorem matching_exists (h : Incidence A P) :
    ∃ f : Fin n→Fin n, Function.Injective f ∧ ∀i,A i (f i)=true := by
  let adj (i : Fin n) : Finset (Fin n) := {(P.row i).1,(P.row i).2}
  have mem (i j) : j∈adj i ↔ A i j=true := by simp [adj,h.row_mem]
  suffices hall : ∀s : Finset (Fin n), s.card≤(s.biUnion adj).card by
    obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
    exact ⟨f,inj,fun i=>(mem ..).mp (hf i)⟩
  intro s
  have count := Finset.card_mul_le_card_mul (s:=s) (t:=s.biUnion adj)
    (fun i j=>A i j=true) (m:=2) (n:=2) (fun i hi=>?_) (fun j _=>?_)
  · omega
  · have sub : adj i ⊆ (s.biUnion adj).bipartiteAbove (fun i j=>A i j=true) i := by
      intro j hj
      exact (Finset.mem_bipartiteAbove _).mpr ⟨Finset.mem_biUnion.mpr ⟨i,hi,hj⟩,(mem ..).mp hj⟩
    simpa [adj,h.row_ne i] using Finset.card_le_card sub
  · have sub : s.bipartiteBelow (fun i j=>A i j=true) j ⊆ {(P.col j).1,(P.col j).2} := by
      intro i hi
      simpa using (h.col_mem ..).mp ((Finset.mem_bipartiteBelow _).mp hi).2
    simpa [h.col_ne j] using Finset.card_le_card sub

theorem base_solution (h : Incidence A P) : ∃v,GroundReadoutBinarySolver.solve P.clauses=some v := by
  obtain ⟨f,inj,edges⟩ := matching_exists h
  let x i := P.bit i (f i)
  have eq : P.select x=f := funext fun i=>(selected_iff h x (edges i)).mpr rfl
  exact (GroundReadoutBinarySolver.complete _).mpr ⟨x,(clauses_iff h x).mpr (eq ▸ inj)⟩

theorem solver_work (P : Ports n) : GroundReadoutBinarySolver.work P.clauses ≤ 160*(n+1)^3 := by
  have bound := GroundReadoutBinarySolver.work_bound P.clauses
  simp only [Ports.clauses,List.length_ofFn] at bound
  calc _ ≤ _ := bound
       _ = _ := by ring

end PhysicalPnp.TourSwitchParse
