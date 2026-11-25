import PhysicalPnp.SharingCircle

/-! The counts use distinct junctions, with all duplicate checks removed.
The variable incidence graph is connected for every permutation of the
copy ports on a cyclic data rail. -/

namespace PhysicalPnp.SharingCircle

def incident (e σ : Order n) (u : Site n) : Finset (Junction n) :=
  Finset.univ.filter (fun j=>u∈(triple e σ j).sites)

theorem incident_data (e σ : Order n) (i : Fin n) :
    incident e σ (data i)={(i,0),(e.symm i,0),(i,1)} := by
  ext ⟨j,t⟩
  fin_cases t <;> simp [incident,triple,Triple.sites,data,copy,left,right,Prod.ext_iff]
  all_goals aesop (add simp [e.eq_symm_apply])

theorem incident_copy (e σ : Order n) (i : Fin n) :
    incident e σ (copy i)={(σ.symm i,0),(i,2)} := by
  ext ⟨j,t⟩
  fin_cases t <;> simp [incident,triple,Triple.sites,data,copy,left,right,Prod.ext_iff,
    σ.eq_symm_apply,eq_comm]

theorem incident_left (e σ : Order n) (i : Fin n) : incident e σ (left i)={(i,1),(i,2)} := by
  ext ⟨j,t⟩; fin_cases t <;> simp [incident,triple,Triple.sites,data,copy,left,right,Prod.ext_iff,eq_comm]

theorem incident_right (e σ : Order n) (i : Fin n) : incident e σ (right i)={(i,1),(i,2)} := by
  ext ⟨j,t⟩; fin_cases t <;> simp [incident,triple,Triple.sites,data,copy,left,right,Prod.ext_iff,eq_comm]

theorem degrees (e σ : Order n) (free : ∀i,e i≠i) (i : Fin n) :
    (incident e σ (data i)).card=3 ∧ (incident e σ (copy i)).card=2 ∧
    (incident e σ (left i)).card=2 ∧ (incident e σ (right i)).card=2 := by
  have off : i≠e.symm i := fun h=>free i ((e.eq_symm_apply).mp h)
  simp [incident_data,incident_copy,incident_left,incident_right,off,Prod.ext_iff]

theorem rot_free (n : ℕ) (many : 2≤n) (i : Fin n) : rot n i≠i := by
  cases n with
  | zero=>exact i.elim0
  | succ k=>
    intro e
    have val:=congrArg Fin.val e
    rw [rot,coe_finRotate] at val
    split_ifs at val with h
    · subst i; simp only [Fin.val_last] at val; omega
    · omega

theorem proper_triples (e σ : Order n) (free : ∀i,e i≠i) (j : Junction n) : (triple e σ j).sites.Nodup := by
  obtain ⟨i,t⟩:=j
  fin_cases t <;> simp [triple,Triple.sites,data,copy,left,right,Prod.ext_iff,(free i).symm]

private theorem identified (e σ : Order n) (i : Fin n) (j : Junction n) :
    ((triple e σ j).sites.toFinset=(triple e σ (i,0)).sites.toFinset → j=(i,0)) ∧
    ((triple e σ j).sites.toFinset=(triple e σ (i,1)).sites.toFinset → j=(i,1)) ∧
    ((triple e σ j).sites.toFinset=(triple e σ (i,2)).sites.toFinset → j=(i,2)) := by
  obtain ⟨h,t⟩:=j
  have member {a b : List (Site n)} (eq : a.toFinset=b.toFinset) (u : Site n) (mem : u∈b) : u∈a :=
    List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr mem)
  constructor
  · intro eq
    have seen:=member eq (copy (σ i)) (by simp [triple,Triple.sites])
    have seen':=member eq (data i) (by simp [triple,Triple.sites])
    fin_cases t <;> simp_all [triple,Triple.sites,data,copy,left,right,Prod.ext_iff]
  constructor
  · intro eq
    have seen:=member eq (left i) (by simp [triple,Triple.sites])
    have seen':=member eq (data i) (by simp [triple,Triple.sites])
    fin_cases t <;> simp_all [triple,Triple.sites,data,copy,left,right,Prod.ext_iff]
  · intro eq
    have seen:=member eq (left i) (by simp [triple,Triple.sites])
    have seen':=member eq (copy i) (by simp [triple,Triple.sites])
    fin_cases t <;> simp_all [triple,Triple.sites,data,copy,left,right,Prod.ext_iff]

theorem distinct_checks (e σ : Order n) : Function.Injective (fun j=>(triple e σ j).sites.toFinset) := by
  rintro j ⟨i,t⟩ same
  fin_cases t
  · exact (identified e σ i j).1 same
  · exact (identified e σ i j).2.1 same
  · exact (identified e σ i j).2.2 same

def Adj (e σ : Order n) (u v : Site n) := ∃j,u∈(triple e σ j).sites ∧ v∈(triple e σ j).sites
abbrev Path (e σ : Order n) := Relation.ReflTransGen (Adj e σ)

private theorem reverse {u v : Site n} (p : Path e σ u v) : Path e σ v u := by
  induction p with
  | refl=>exact .refl
  | tail _ h ih=>obtain ⟨j,l,r⟩:=h; exact (Relation.ReflTransGen.single ⟨j,r,l⟩).trans ih

private theorem reach_data (e σ : Order n) (u : Site n) : Path e σ (data u.1) u := by
  obtain ⟨i,t⟩:=u
  fin_cases t
  · exact .refl
  · exact (Relation.ReflTransGen.single (show Adj e σ (data i) (left i) from
      ⟨(i,1),by simp [triple,Triple.sites],by simp [triple,Triple.sites]⟩)).tail
      ⟨(i,2),by simp [triple,Triple.sites],by simp [triple,Triple.sites,copy]⟩
  · exact .single ⟨(i,1),by simp [triple,Triple.sites],by simp [triple,Triple.sites,left]⟩
  · exact .single ⟨(i,1),by simp [triple,Triple.sites],by simp [triple,Triple.sites,right]⟩

theorem connected (σ : Order n) (u v : Site n) : Path (rot n) σ u v := by
  cases n with
  | zero=>exact u.1.elim0
  | succ k=>
    have along (j : Fin (k+1)) : Path (rot (k+1)) σ (data 0) (data j) := by
      induction j using Fin.induction with
      | zero=>exact .refl
      | succ j ih=>
        have next : rot (k+1) j.castSucc=j.succ := finRotate_of_lt j.isLt
        exact ih.tail ⟨(j.castSucc,0),by simp [triple,Triple.sites],by simp [triple,Triple.sites,next]⟩
    exact ((reverse (reach_data _ _ u)).trans (reverse (along u.1))).trans ((along v.1).trans (reach_data _ _ v))

end PhysicalPnp.SharingCircle
