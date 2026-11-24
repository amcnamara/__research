import PhysicalPnp.TourSwitchPairedBlocked
import PhysicalPnp.TourSwitchFrontierReaderWork

/-! On the ordinary layer-major bit file the parser's default order attains
the largest possible bag. A block-major permutation of those same numeric
roots bounds the color-table dimension by 64. -/
namespace PhysicalPnp.TourSwitchPaired.Geometry

open TourSwitchParse (Board Directory Represents)
open TourSwitchWeights.Paired (Key naming key)
open TourSwitchFrontier (groups width widthAt dimensionAt orderFor named)
variable {n m : ℕ} {B : Board (n+1)}

private theorem sorted_cut (xs : List (Fin n)) (ordered : xs.Pairwise (·≤·)) (k : ℕ) :
    xs.filter (fun i=>decide (i.val<k)) ++ xs.filter (fun i=>decide (k ≤ i.val))=xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp ordered
    by_cases lo : i.val<k
    · simpa [lo,Nat.not_le.mpr lo] using congrArg (i :: ·) (ih tail)
    · have clear : xs.filter (fun i=>decide (i.val<k))=[] := List.filter_eq_nil_iff.mpr
        (fun j hj=>by have h : i.val≤j.val := before j hj; simp [Nat.not_lt.mpr (le_trans (Nat.le_of_not_lt lo) h)])
      have high : xs.filter (fun i=>decide (k ≤ i.val))=xs := List.filter_eq_self.mpr
        (fun j hj=>decide_eq_true (le_trans (Nat.le_of_not_lt lo) (before j hj)))
      simp [lo,Nat.le_of_not_lt lo,clear,high]

theorem default_full (D : Directory B) (e : Fin (n+1)≃Vertex m) (spec : Represents B (matrix e))
    (k : ℕ) (separated : ∀v,(e v).1=0 ↔ v.val<k) : width (groups D D.roots)=n := by
  let low := D.roots.filter (fun r=>decide (r.val<k))
  let high := D.roots.filter (fun r=>decide (k ≤ r.val))
  have halves : low++high=D.roots := sorted_cut D.roots ((List.pairwise_le_finRange _).filter _) k
  have inRoots (a : Key m) : rootAt D e a∈D.roots := (D.mem_roots _).2 (D.root_root _)
  have layer (a : Key m) : (e (rootAt D e a)).1=a.1 :=
    congrArg Prod.fst ((naming D e spec).apply_symm_apply a)
  rw [←halves]
  apply width_blocked_of_mem D e spec
  · intro i
    exact List.mem_filter.mpr ⟨inRoots _,decide_eq_true ((separated _).1 (layer (0,i)))⟩
  · intro i
    have ne : (e (rootAt D e (1,i))).1≠0 := by rw [layer]; exact (by decide : (1 : Fin 2)≠0)
    exact List.mem_filter.mpr ⟨inRoots _,decide_eq_true (Nat.le_of_not_lt (fun h=>ne ((separated _).2 h)))⟩

abbrev lastIndex (m : ℕ) := 6*m+5

theorem size_eq (m : ℕ) : lastIndex m+1=Size m := by unfold lastIndex Size; omega

def labels (m : ℕ) : Fin (lastIndex m+1)≃Vertex m := (finCongr (size_eq m)).trans (number m).symm

private theorem encode_cast {v : ℕ} (h : v=Size m) :
    TourSwitchWord.encode (matrix ((finCongr h).trans (number m).symm))=word m := by subst v; rfl

theorem encode_labels (m : ℕ) : TourSwitchWord.encode (matrix (labels m))=word m :=
  encode_cast (size_eq m)

private theorem number_prefix (v : Vertex m) : v.1=0 ↔ (number m v).val<3*(m+1) := by
  obtain ⟨l,a,i⟩ := v
  let pos : Fin (3*(m+1)) := finProdFinEquiv (a,i)
  change l=0 ↔ pos.val+3*(m+1)*l.val<3*(m+1)
  have h := pos.isLt
  fin_cases l <;> norm_num

private theorem labels_prefix (i : Fin (lastIndex m+1)) : (labels m i).1=0 ↔ i.val<3*(m+1) := by
  simpa [labels] using number_prefix (labels m i)

private theorem labels_zero (m : ℕ) : labels m 0=(0,0,0) := by
  apply (number m).injective
  simp only [labels,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

/-- The optional order is computed by parsing the word and addressing
the first row of each canonically numbered three-row block. -/
def hint (m : ℕ) (w : Word) : Option (List ℕ) :=
  (TourSwitchParse.parse (lastIndex m+1) w).map (fun B=>(order B.directory (labels m)).map Fin.val)

theorem raw_widths (m : ℕ) :
    widthAt none (lastIndex m+1) (word m)=lastIndex m ∧
    widthAt (hint m (word m)) (lastIndex m+1) (word m)≤6 := by
  let e := labels m
  have parser := (TourSwitchParse.parse_isSome (lastIndex m+1) (word m)).2 (by
    rw [←encode_labels m]
    exact ⟨TourSwitchWord.encode_length _,by rw [TourSwitchWord.matrix_encode]; exact regular _⟩)
  obtain ⟨B,hit⟩ := Option.isSome_iff_exists.mp parser
  have spec : Represents B (matrix e) := by
    have correct := TourSwitchParse.parse_spec _ _ _ hit
    rwa [←encode_labels m,TourSwitchWord.matrix_encode] at correct
  simp only [widthAt,hint,hit]
  change width (groups B.directory B.directory.roots)=_ ∧
    width (groups B.directory (orderFor B.directory (some ((order B.directory e).map Fin.val))))≤6
  rw [TourSwitchFrontier.orderFor_named _ _ (order_perm _ e spec)]
  exact ⟨default_full B.directory e spec _ labels_prefix,width_six _ e spec (labels_zero m)⟩

theorem raw_dimensions (m : ℕ) :
    dimensionAt none (lastIndex m+1) (word m)=2^(6*(m+1)-1) ∧
    dimensionAt (hint m (word m)) (lastIndex m+1) (word m)≤64 := by
  rw [TourSwitchFrontier.dimensionAt_pow,TourSwitchFrontier.dimensionAt_pow,(raw_widths m).1]
  exact ⟨rfl,Nat.pow_le_pow_right (by decide) (raw_widths m).2⟩

end PhysicalPnp.TourSwitchPaired.Geometry
