import PhysicalPnp.FixedProcessorExactHadamard

/-! A normalized sign matrix with orthogonal rows yields the exact directed
distance needed at one quarter noise. Delete the common first column, choose
one of two complementary binary ports for each remaining sign, and duplicate it. -/
namespace PhysicalPnp.FixedProcessorExact

open HistoryBoundaryCodeCapacity (Cells)
open HistoryBoundaryCodeNoise (directed Distance Universal)

abbrev Port (m : ℕ) := Fin m × Bool × Bool

def address (m : ℕ) : Port m ≃ Fin (4*m) :=
  Encodable.fintypeEquivFin.trans (finCongr (by simp [Port]; omega))

private def rail (f : Fin m→Bool) : (Fin m × Bool) ↪ Port m where
  toFun p := (p.1,f p.1,p.2)
  inj' _ _ eq := Prod.ext (congrArg (fun p : Port m => p.1) eq) (congrArg (fun p : Port m => p.2.2) eq)

private def lit (f : Fin m→Bool) : Finset (Port m) := Finset.univ.map (rail f)

private theorem mem_lit (f : Fin m→Bool) (p : Port m) : p∈lit f ↔ p.2.1=f p.1 := by
  constructor
  · rintro h
    obtain ⟨_,_,rfl⟩ := Finset.mem_map.mp h
    rfl
  · rcases p with ⟨j,b,c⟩
    intro eq
    change b=f j at eq
    subst b
    exact Finset.mem_map.mpr ⟨(j,c),Finset.mem_univ _,rfl⟩

def rails (f : Fin m→Bool) : Cells (4*m) := (lit f).map (address m).toEmbedding

@[simp] theorem rail_weight (f : Fin m→Bool) : (rails f).card=2*m := by
  simp [rails,lit,Nat.mul_comm]

theorem rail_distance (f g : Fin m→Bool) :
    directed (rails f) (rails g)=2*(Finset.univ.filter (fun j=>f j ≠ g j)).card := by
  let diff := Finset.univ.filter (fun j=>f j≠g j)
  have changeNames : rails f \ rails g = (lit f \ lit g).map (address m).toEmbedding := by
    ext p
    simp only [rails,Finset.mem_sdiff,Finset.mem_map_equiv]
  have on (p : Port m) : p∈lit f \ lit g ↔ p.2.1=f p.1 ∧ p.2.1≠g p.1 := by simp only [Finset.mem_sdiff,mem_lit]
  have count : (lit f \ lit g).card=(diff ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_bij (fun p _=>(p.1,p.2.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨yes,no⟩ := (on p).mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes ▸ no⟩,Finset.mem_univ _⟩
    · intro p hp u hu eq
      have j := congrArg Prod.fst eq
      exact Prod.ext j (Prod.ext (((on p).mp hp).1.trans ((congrArg f j).trans ((on u).mp hu).1.symm))
        (congrArg (fun v : Fin m×Bool => v.2) eq))
    · rintro ⟨j,c⟩ h
      have different := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
      exact ⟨(j,f j,c),(on _).mpr ⟨rfl,different⟩,rfl⟩
  rw [directed,changeNames,Finset.card_map,count,Finset.card_product,Finset.card_univ,Fintype.card_bool,Nat.mul_comm]

private theorem corr_count (f g : Fin m→Bool) :
    corr f g = (m:ℤ)-2*((Finset.univ.filter (fun j=>f j≠g j)).card:ℤ) := by
  have point (j : Fin m) : sign (f j)*sign (g j)=1-2*(if f j≠g j then 1 else 0) := by
    cases f j <;> cases g j <;> decide
  simp only [corr,point,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

/-- Any two orthogonal sign rows with the same bordering entry generate
exactly m+1 directed differences on the 4m remaining binary ports. -/
theorem normalized_distance (f g : Fin (m+1)→Bool) (border : f 0=g 0) (orthogonal : corr f g=0) :
    directed (rails (fun j=>f j.succ)) (rails (fun j=>g j.succ))=m+1 := by
  rw [rail_distance]
  have split : sign (f 0)*sign (g 0)+corr (fun j : Fin m=>f j.succ) (fun j=>g j.succ)=0 := by
    simpa only [corr,Fin.sum_univ_succ (n:=m)] using orthogonal
  rw [corr_count,border] at split
  have square : sign (g 0)*sign (g 0)=1 := by cases g 0 <;> rfl
  rw [square] at split
  omega

def numberedCode (x : Fin 240) : Cells 956 := rails (fun j : Fin 239=>hadamard x j.succ)

theorem exact_distance (x y : Fin 240) (different : x≠y) : directed (numberedCode x) (numberedCode y)=240 :=
  normalized_distance (m:=239) (hadamard x) (hadamard y) (by simp) (by simpa [different] using gram x y)

end PhysicalPnp.FixedProcessorExact
