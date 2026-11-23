import PhysicalPnp.IsingParityWitness

/-! A rational Gram matrix built from the seven lines of the Fano plane and
the three nonconstant columns of a four-row Hadamard matrix. -/

namespace PhysicalPnp.IsingFano

abbrev Point := Fin 7
abbrev Line := Fin 7
abbrev Reading := Line × Fin 4

/-- Add one to each point index to obtain its nonzero three-bit label.
The XOR of the three labels in any listed line is zero. -/
def point : Line → Fin 3 → Point := ![
  ![0,1,2], ![0,3,4], ![0,5,6], ![1,3,5], ![1,4,6], ![2,3,6], ![2,4,5]]

def hadamard : Fin 4 → Fin 3 → ℤ := ![
  ![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

def coeff (s : Reading) (p : Point) : ℤ := ∑ j : Fin 3, if point s.1 j=p then hadamard s.2 j else 0

def gram (s t : Reading) : ℚ := (∑ p, coeff s p*coeff t p : ℤ)/3

theorem scaled (s t : Reading) : 3*gram s t=(∑ p, coeff s p*coeff t p : ℤ) := by
  unfold gram; ring

theorem symmetric (s t : Reading) : gram s t=gram t s := by simp [gram,mul_comm]

theorem distinct : ∀ l : Line, Function.Injective (point l) := by
  intro l i j
  exact (by decide : ∀ (l : Line) (i j : Fin 3), point l i=point l j → i=j) l i j

theorem diagonal (s : Reading) : gram s s=1 := by
  have norm : ∀ s : Reading, (∑ p, coeff s p*coeff s p)=3 := by
    decide +kernel
  rw [gram,norm]
  norm_num

def localSum (x : Reading → ℤ) (l : Line) := ∑ k, x (l,k)

def extract (x : Reading→ℤ) (l : Line) (j : Fin 3) := ∑ k, hadamard k j*x (l,k)

/-- The columns in a single line sum to zero and their pairwise inner
products recover four times one basis vector of the seven-point space. -/
theorem sum_coeff : ∀ (l : Line) (p : Point), localSum (fun s => coeff s p) l=0 := by
  decide +kernel

theorem extract_coeff : ∀ (l : Line) (j : Fin 3) (p : Point),
    extract (fun s => coeff s p) l j = if point l j=p then 4 else 0 := by
  decide +kernel

end PhysicalPnp.IsingFano
