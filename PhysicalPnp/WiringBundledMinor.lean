import PhysicalPnp.WiringRectangularMinor

/-! A bundle may permute its outgoing lanes differently at every cell.
One wire continuing down each grid column suffices for the raw incidence
minor when the lanes of each cell lie consecutively on the data rail. -/
namespace PhysicalPnp.WiringIncidence

open SharingCircle

def fine (c : Fin m) (s : Fin (l+1)) : Fin (m*(l+1)) := finProdFinEquiv (c,s)

private theorem at_next_cell (c d : Fin m) (next : c.val+1=d.val) (l : ℕ) :
    rot (m*(l+1)) (fine c (Fin.last l)) = fine d (0 : Fin (l+1)) := by
  apply Fin.ext
  have step := WiringRectangular.stride_val (m*(l+1)) 1 (fine c (Fin.last l))
  rw [show WiringRectangular.stride (m*(l+1)) 1=rot _ by simp [WiringRectangular.stride]] at step
  rw [step]
  have index : (fine c (Fin.last l)).val+1=(fine d (0 : Fin (l+1))).val := by
    change l+(l+1)*c.val+1=0+(l+1)*d.val
    rw [←next,Nat.mul_succ]
    omega
  rw [index,Nat.mod_eq_of_lt (fine d (0 : Fin (l+1))).isLt]

def piece (c : Fin m) (p : Fin (l+1) × Port) := node (fine c p.1) p.2

private theorem group_connected (σ : Order (m*(l+1))) (c : Fin m) (s : Fin (l+1)) (p : Port) :
    Relation.ReflTransGen (fun a b => Edge (named (rot _) σ) (piece c a) (piece c b))
      (0,.data) (s,p) := by
  let R (a b : Fin (l+1) × Port) := Edge (named (rot _) σ) (piece c a) (piece c b)
  have within (v : Fin (l+1)) (q : Port) : Relation.ReflTransGen R (v,.data) (v,q) :=
    Relation.ReflTransGen.lift (fun j => (v,j)) (fun _ _ h => h) (connected (rot _) σ (fine c v) q)
  have reach (v : Fin (l+1)) : Relation.ReflTransGen R (0,.data) (v,.data) := by
    refine Fin.induction ?_ (fun j ih => ?_) v
    · exact .refl
    · have shift : rot _ (fine c j.castSucc)=fine c j.succ :=
        east (show m*(l+1)=m*(l+1) from rfl) c _ _ rfl
      have link : R (j.castSucc,.main) (j.succ,.data) := by
        change Edge _ (node (fine c j.castSucc) .main) (node (fine c j.succ) .data)
        rw [←shift]
        exact rail (rot _) σ _
      exact (ih.trans (within _ _)).tail link
  exact (reach s).trans (within s p)

def groupedRectangle (size : h*w=m) (σ : Order (m*(l+1)))
    (down : ∀ (r s : Fin h) (c : Fin w), r.val+1=s.val → ∃ v : Fin (l+1),
      σ (fine (rowMajor size (r,c)) 0)=fine (rowMajor size (s,c)) v) :
    Rectangle (named (rot _) σ) h w where
  Piece := Fin (l+1) × Port
  base := (0,.data)
  box pos := piece (rowMajor size pos)
  disjoint i j p q eq := by
    apply (rowMajor size).injective
    have a : fine (rowMajor size i) p.1 = fine (rowMajor size j) q.1 :=
      Fin.ext (by simpa only [piece,owns] using congrArg owner eq)
    exact congrArg Prod.fst (finProdFinEquiv.injective a)
  paths i p := group_connected σ (rowMajor size i) p.1 p.2
  horizontal r c d neighbor := by
    refine ⟨(Fin.last l,.main),(0,.data),?_⟩
    have next : (rowMajor size (r,c)).val+1=(rowMajor size (r,d)).val := by simp only [address_val]; omega
    have edge := rail (rot _) σ (fine (rowMajor size (r,c)) (Fin.last l))
    rwa [at_next_cell _ _ next] at edge
  vertical r s c neighbor := by
    obtain ⟨v,whereTo⟩ := down r s c neighbor
    refine ⟨(0,.main),(v,.copy),?_⟩
    have edge := wire (rot _) σ (fine (rowMajor size (r,c)) 0)
    rwa [whereTo] at edge

end PhysicalPnp.WiringIncidence
