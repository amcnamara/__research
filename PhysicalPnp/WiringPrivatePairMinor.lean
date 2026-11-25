import PhysicalPnp.WiringPrivatePairCircle
import PhysicalPnp.WiringBundledMinor
import PhysicalPnp.WiringCrossingDefectFamily

/-! The simplified CNF still has the open square as a minor of its ordinary
clause/variable incidence graph. The branch sets use only retained data
names and positive clause occurrences. -/
namespace PhysicalPnp.WiringPrivatePair.Minor

open Std.Sat (CNF)
open SharingCircle (Order Triple data rot)
open WiringResidue (move)
open WiringIncidence (Rectangle Edge Vertex fine rowMajor)
open private at_next_cell from PhysicalPnp.WiringBundledMinor

def name (i : Fin n) := WiringIncidence.varName (data i)
def ordinary (e σ : Order n) : CNF ℕ := WiringResidue.formula ((Circle.core e σ).map (move name))

private theorem rowAt (e σ : Order n) (i : Fin n) : (ordinary e σ)[4*i.val]?=
    some [(name i,true),(name (e i),true),(name (σ i),true)] := by
  let emit (j : Fin n) := (Triple.mk (name j) (name (e j)) (name (σ j))).rows
  have atIndex (xs : List (Fin n)) (k : ℕ) (j : Fin n) (entry : xs[k]?=some j) :
      (xs.flatMap emit)[4*k]?=some [(name j,true),(name (e j),true),(name (σ j),true)] := by
    induction xs generalizing k with
    | nil=>simp at entry
    | cons t ts ih=>
      cases k with
      | zero=>obtain rfl : t=j := by simpa using entry
              rfl
      | succ k=>
        rw [List.flatMap_cons,List.getElem?_append_right (by change 4≤4*(k+1);omega),
          show 4*(k+1)-(emit t).length=4*k by change 4*(k+1)-4=4*k;omega]
        exact ih k (by simpa using entry)
  have out := atIndex (List.finRange n) i.val i (by simp)
  simpa only [ordinary,WiringResidue.formula,Circle.core,List.flatMap_map,List.map_map] using out

private def node (i : Fin n) : Bool → Vertex
  | false=>.inl (name i)
  | true=>.inr (4*i.val)

private def owner : Vertex → ℕ := Sum.elim (·/4) (·/4)

private theorem owns (i : Fin n) (b : Bool) : owner (node i b)=i.val := by
  cases b <;> simp [node,owner,name,WiringIncidence.varName,data,finProdFinEquiv]

private theorem roots (e σ : Order n) (i j : Fin n) (atRow : j=i ∨ j=e i ∨ j=σ i) :
    Edge (ordinary e σ) (node i true) (node j false) := by
  refine ⟨_,rowAt e σ i,true,?_⟩
  rcases atRow with rfl|rfl|rfl <;> simp

private def box (c : Fin m) (v : Fin (l+1) × Bool) := node (fine c v.1) v.2

private theorem connected (σ : Order (m*(l+1))) (c : Fin m) (i : Fin (l+1)) (b : Bool) :
    Relation.ReflTransGen (fun a z=>Edge (ordinary (rot _) σ) (box c a) (box c z)) (0,false) (i,b) := by
  let R (a z : Fin (l+1) × Bool) := Edge (ordinary (rot _) σ) (box c a) (box c z)
  have within (s : Fin (l+1)) : R (s,false) (s,true) := WiringIncidence.edge_symm _ (roots _ _ _ _ (.inl rfl))
  have reach (s : Fin (l+1)) : Relation.ReflTransGen R (0,false) (s,false) := by
    refine Fin.induction .refl (fun j ih=>?_) s
    have shift : rot _ (fine c j.castSucc)=fine c j.succ :=
      WiringIncidence.east (show m*(l+1)=m*(l+1) from rfl) c _ _ rfl
    exact (ih.tail (within _)).tail (roots _ _ _ _ (.inr (.inl shift.symm)))
  cases b
  · exact reach i
  · exact (reach i).tail (within i)

/-- A rail across adjacent lanes and one downward wire per coarse cell
suffice after removing every private pair and merging its two heads. -/
def square (size : h*w=m) (σ : Order (m*(l+1)))
    (down : ∀ (r s : Fin h) (c : Fin w), r.val+1=s.val → ∃ v : Fin (l+1),
      σ (fine (rowMajor size (r,c)) 0)=fine (rowMajor size (s,c)) v) :
    Rectangle (ordinary (rot _) σ) h w where
  Piece := Fin (l+1) × Bool
  base := (0,false)
  box p := box (rowMajor size p)
  disjoint i j v z eq := by
    apply (rowMajor size).injective
    have atSite : fine (rowMajor size i) v.1=fine (rowMajor size j) z.1 :=
      Fin.ext (by simpa only [box,owns] using congrArg owner eq)
    exact congrArg Prod.fst (finProdFinEquiv.injective atSite)
  paths i p := connected σ (rowMajor size i) p.1 p.2
  horizontal r c d neighbor := by
    have next : (rowMajor size (r,c)).val+1=(rowMajor size (r,d)).val := by
      simp only [WiringIncidence.address_val];omega
    refine ⟨(Fin.last l,true),(0,false),roots _ _ _ _ (.inr (.inl ?_))⟩
    exact (at_next_cell _ _ next l).symm
  vertical r s c neighbor := by
    obtain ⟨v,hv⟩ := down r s c neighbor
    exact ⟨(0,true),(v,false),roots _ _ _ _ (.inr (.inr hv.symm))⟩

open WiringCrossingDefect (side cells program copyMap port table)

def residual_square (j : ℕ) (b : Bool) :
    Rectangle (ordinary (rot (cells j*6)) (program j b)) (side j) (side j) := by
  apply square (show side j*side j=cells j from rfl)
  intro r s c near
  let i:=rowMajor (show side j*side j=cells j from rfl) (r,c)
  refine ⟨table b (WiringCrossingDefect.twist i.val) 0,?_⟩
  change copyMap _ _ b (port i 0)=port _ _
  rw [WiringCrossingDefect.copy_port]
  exact congrArg (fun k=>port k _) (WiringIncidence.south rfl r s c near)

end PhysicalPnp.WiringPrivatePair.Minor
