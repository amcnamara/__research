import SafeFindPlates

/-! Every public clause has three distinct names in range, even at
the seam, and even when the local signs are mixed. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def Clean (n : ℕ) (f : Formula) :=
  ∀ r∈f, r.length=3 ∧ (r.map Prod.fst).Nodup ∧ ∀ l∈r, l.1<n

def Clear (o n i : ℕ) := i<n ∧ (i<o+18 ∨ o+54≤i)
def Free (o n : ℕ) (a : Strands) :=
  Clear o n a.1 ∧ Clear o n a.2.1 ∧ Clear o n a.2.2

variable {o n i j k : ℕ} {a b : Strands} {f g : Formula}

theorem Clean.sized (x : Clean n f) : Sized n f := fun _ h => (x _ h).2.2
theorem Clean.up (x : Clean n f) (le : n≤i) : Clean i f :=
  fun _ h => ⟨(x _ h).1,(x _ h).2.1,bigger le x.sized _ h⟩

@[simp] theorem clean_append : Clean n (f++g) ↔ Clean n f ∧ Clean n g := by
  simp only [Clean,List.forall_mem_append]

private theorem ok {i j k : Literal}
    (u : i.1 ≠ j.1) (v : i.1 ≠ k.1) (w : j.1 ≠ k.1)
    (x : i.1<n) (y : j.1<n) (z : k.1<n) :
    [i,j,k].length=3 ∧ ([i,j,k].map Prod.fst).Nodup ∧ i.1<n ∧ j.1<n ∧ k.1<n := by
  simp [u,v,w,x,y,z]

theorem clean_private (h : o+3≤n) : Clean n (private3 o) := by
  simp only [Clean,private3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  refine ⟨ok ?_ ?_ ?_ ?_ ?_ ?_,ok ?_ ?_ ?_ ?_ ?_ ?_,ok ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp only [Strip.up,Strip.down] <;> omega

theorem clean_bundle (h : o+9≤n) : Clean n (bundle o) := by
  rw [bundle,clean_append,clean_append,clean_append]
  refine ⟨⟨⟨clean_private (by omega),clean_private (by omega)⟩,clean_private (by omega)⟩,?_⟩
  simp only [Clean,link3,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  refine ⟨ok ?_ ?_ ?_ ?_ ?_ ?_,ok ?_ ?_ ?_ ?_ ?_ ?_,ok ?_ ?_ ?_ ?_ ?_ ?_,
    ok ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> simp only [Strip.up] <;> omega

theorem clean_cap {c : Strands}
    (x : Free o n a)
    (y : ∀ i ∈ [b.1,b.2.1,b.2.2], o+18≤i ∧ i<o+36)
    (z : ∀ i ∈ [c.1,c.2.1,c.2.2], o+36≤i ∧ i<o+54)
    (h : o+54≤n) : Clean n (cap a b c) := by
  simp only [Clean,cap,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,Free,Clear] at x y z ⊢
  refine ⟨ok ?_ ?_ ?_ ?_ ?_ ?_,ok ?_ ?_ ?_ ?_ ?_ ?_,ok ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp only [Strip.up] <;> omega

theorem clean_panel (h : o+54≤n) (x : Free o n a) (y : Free o n b) :
    Clean n (panel o a b) := by
  simp only [panel,clean_append]
  have front : Clean n (cap (triple o) (triple (o+18)) (triple (o+27))) := by
    simp only [Clean,cap,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    refine ⟨ok ?_ ?_ ?_ ?_ ?_ ?_,ok ?_ ?_ ?_ ?_ ?_ ?_,ok ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Strip.up,triple] <;> omega
  have side : Clean n (cap (triple (o+9)) (triple (o+36)) (triple (o+45))) := by
    simp only [Clean,cap,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    refine ⟨ok ?_ ?_ ?_ ?_ ?_ ?_,ok ?_ ?_ ?_ ?_ ?_ ?_,ok ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Strip.up,triple] <;> omega
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨clean_bundle (by omega),clean_bundle (by omega)⟩,clean_bundle (by omega)⟩,
    clean_bundle (by omega)⟩,clean_bundle (by omega)⟩,clean_bundle (by omega)⟩,front⟩,side⟩,
    clean_cap x ?_ ?_ h⟩,clean_cap y ?_ ?_ h⟩ <;> simp [rot,triple]

end SafeFind.Raw
