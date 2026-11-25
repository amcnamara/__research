import PhysicalPnp.SharingCircleSize

/-! Explicit branch sets in the ordinary clause/variable incidence graph
of the parsed SAT file. Vertex names are the actual natural variable name
or the zero-based ordinal of a clause occurrence, including duplicates. -/
namespace PhysicalPnp.WiringIncidence

open Std.Sat (CNF)
open SharingCircle

abbrev Vertex := ℕ ⊕ ℕ

def Edge (F : CNF ℕ) : Vertex → Vertex → Prop
  | .inl u, .inr j | .inr j, .inl u => ∃ c, F[j]?=some c ∧ ∃ b, (u,b)∈c
  | _, _ => False

theorem edge_symm (F : CNF ℕ) {u v : Vertex} (h : Edge F u v) : Edge F v u := by
  cases u <;> cases v <;> exact h

def named (e σ : Order n) := (coded e σ).relabel Fin.val

theorem parsed (e σ : Order n) : HistoryCNF.parse (word e σ)=some (named e σ) :=
  HistoryCNF.parse_serialize _

private theorem block_at (f : α → List β) (sizes : ∀ x, (f x).length=12) (xs : List α)
    (j : ℕ) (x : α) (found : xs[j]?=some x) (k : ℕ) (small : k<12) :
    (xs.flatMap f)[12*j+k]?=(f x)[k]? := by
  induction xs generalizing j with
  | nil => simp at found
  | cons y ys ih =>
    cases j with
    | zero =>
      obtain rfl : y=x := by simpa using found
      simp only [Nat.mul_zero,Nat.zero_add,List.flatMap_cons]
      exact List.getElem?_append_left (by rw [sizes]; exact small)
    | succ j =>
      rw [List.flatMap_cons,List.getElem?_append_right (by rw [sizes]; omega),sizes,
        show 12*(j+1)+k-12=12*j+k by omega]
      exact ih j (by simpa using found)

def varName (s : Site n) : ℕ := (finProdFinEquiv s).val

theorem row_at (e σ : Order n) (i : Fin n) (t : Fin 3) :
    (named e σ)[12*i.val+4*t.val]? =
      some ((triple e σ (i,t)).sites.map (fun s => (varName s,true))) := by
  have sizes (j : Fin n) : (block e σ j).length=12 := rfl
  have hit := block_at (block e σ) sizes (List.finRange n) i.val i (by simp)
    (4*t.val) (by have h:=t.isLt; omega)
  change ((formula e σ).map (CNF.Clause.relabel finProdFinEquiv) |>.map (CNF.Clause.relabel Fin.val))[_]? = _
  simp only [List.getElem?_map,formula,hit,Option.map_map]
  fin_cases t <;> rfl

inductive Port where
  | data | copy | aux | main | firstLink | secondLink
  deriving DecidableEq

def node (i : Fin n) : Port → Vertex
  | .data => .inl (varName (data i))
  | .copy => .inl (varName (copy i))
  | .aux => .inl (varName (left i))
  | .main => .inr (12*i.val)
  | .firstLink => .inr (12*i.val+4)
  | .secondLink => .inr (12*i.val+8)

def owner : Vertex → ℕ
  | .inl name => name/4
  | .inr row => row/12

theorem owns (i : Fin n) (p : Port) : owner (node i p)=i.val := by
  cases p <;> simp [node,owner,varName,data,copy,left,finProdFinEquiv] <;> omega

private theorem touches (e σ : Order n) (i : Fin n) (t : Fin 3) (s : Site n)
    (mem : s∈(triple e σ (i,t)).sites) :
    Edge (named e σ) (.inr (12*i.val+4*t.val)) (.inl (varName s)) := by
  exact ⟨_,row_at e σ i t,true,List.mem_map.mpr ⟨s,mem,rfl⟩⟩

def internal (e σ : Order n) (i : Fin n) (p q : Port) :=
  Edge (named e σ) (node i p) (node i q)

theorem connected (e σ : Order n) (i : Fin n) (p : Port) :
    Relation.ReflTransGen (internal e σ i) .data p := by
  have main : internal e σ i .data .main := edge_symm _ (touches e σ i 0 _ (by simp [triple,Triple.sites]))
  have first : internal e σ i .data .firstLink := edge_symm _ (touches e σ i 1 _ (by simp [triple,Triple.sites]))
  have aux : internal e σ i .firstLink .aux := touches e σ i 1 _ (by simp [triple,Triple.sites])
  have second : internal e σ i .aux .secondLink := edge_symm _ (touches e σ i 2 _ (by simp [triple,Triple.sites]))
  have copy : internal e σ i .secondLink .copy := touches e σ i 2 _ (by simp [triple,Triple.sites])
  have leftPath := (Relation.ReflTransGen.single first).tail aux
  cases p with
  | data => exact .refl
  | main => exact .single main
  | firstLink => exact .single first
  | aux => exact leftPath
  | secondLink => exact leftPath.tail second
  | copy => exact (leftPath.tail second).tail copy

theorem rail (e σ : Order n) (i : Fin n) :
    Edge (named e σ) (node i .main) (node (e i) .data) :=
  touches e σ i 0 _ (by simp [triple,Triple.sites])

theorem wire (e σ : Order n) (i : Fin n) :
    Edge (named e σ) (node i .main) (node (σ i) .copy) :=
  touches e σ i 0 _ (by simp [triple,Triple.sites])

/-- Explicit nonempty connected and disjoint branch sets, with a crossing
edge for each horizontal and vertical edge of the open rectangle. -/
structure Rectangle (F : CNF ℕ) (h w : ℕ) where
  Piece : Type
  base : Piece
  box : Fin h × Fin w → Piece → Vertex
  disjoint : ∀ i j p q, box i p=box j q → i=j
  paths : ∀ i p, Relation.ReflTransGen (fun a b => Edge F (box i a) (box i b)) base p
  horizontal : ∀ r c d, c.val+1=d.val → ∃ p q, Edge F (box (r,c) p) (box (r,d) q)
  vertical : ∀ r s c, r.val+1=s.val → ∃ p q, Edge F (box (r,c) p) (box (s,c) q)

def rectangle (e σ : Order n) (atSite : Fin h × Fin w ↪ Fin n)
    (east : ∀ r c d, c.val+1=d.val → e (atSite (r,c))=atSite (r,d))
    (south : ∀ r s c, r.val+1=s.val → σ (atSite (r,c))=atSite (s,c)) :
    Rectangle (named e σ) h w where
  Piece := Port
  base := .data
  box i := node (atSite i)
  disjoint i j p q same := by
    apply atSite.injective
    apply Fin.ext
    simpa only [owns] using congrArg owner same
  paths i p := connected e σ (atSite i) p
  horizontal r c d neighbor := ⟨.main,.data,east r c d neighbor ▸ rail e σ (atSite (r,c))⟩
  vertical r s c neighbor := ⟨.main,.copy,south r s c neighbor ▸ wire e σ (atSite (r,c))⟩

end PhysicalPnp.WiringIncidence
