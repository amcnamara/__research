import PhysicalPnp.HistoryHornRaw
import PhysicalPnp.HistoryWriterHornGeometry

/-! Exact, algorithm-specific search cost on the native history itself.
At each witness slot, two choices in the first exceptional clause and
three in the second multiply the generated Horn leaves by six. -/
namespace PhysicalPnp.HistoryWriter.Horn

open Std.Sat Logical LocalCNF SpectralRawFormula
open private exceptional from PhysicalPnp.HistoryHornBranches
open private bits from PhysicalPnp.HistoryHornSolver

private def weight (c : CNF.Clause α) := if exceptional c then c.length else 1
private def product (F : CNF α) := (F.map weight).prod

private theorem branch_product (F : CNF α) : (branches F).length = product F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have size : (alternatives c).length = weight c := by
      unfold alternatives weight
      split <;> simp
    simp [branches,List.length_flatMap,List.map_map,Function.comp_def,size,ih,product]

private theorem product_append (F G : CNF α) : product (F++G) = product F * product G := by
  simp [product]

private theorem product_each (f : Fin n → CNF α) (v : ℕ) (h : ∀ j, product (f j) = v) :
    product (each f) = v^n := by
  induction n with
  | zero => simp [product,each]
  | succ n ih =>
    rw [each,List.ofFn_succ,List.flatten_cons,product_append,h 0,pow_succ]
    change v * product (each fun i => f i.succ) = _
    rw [ih _ (fun i => h i.succ),Nat.mul_comm]

private theorem product_one (f : Fin n → CNF α) (h : ∀ j, product (f j) = 1) : product (each f) = 1 :=
  (product_each f 1 h).trans (one_pow n)

private theorem product_relabel (F : CNF α) (g : α → β) : product (F.relabel g) = product F := by
  simp [product,weight,exceptional,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def,Prod.map_def]
  congr 2
  funext c
  simp [weight,exceptional]

theorem history_leaves (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ) :
    let F := BinarySATRaw.meaning (raw D e x w d z)
    (branches (pack F).formula).length = 6^w := by
  let S : CNF Word := raw D e x w d z
  let F := BinarySATRaw.meaning S
  change (branches (pack F).formula).length = _
  rw [branch_product,←product_relabel (pack F).formula (pack F).names.get,restore]
  change product (S.relabel Tuple.number) = _
  rw [product_relabel]
  have hb : product (boundary w) = 1 := by
    apply product_one; intro j; dsimp only; split <;> rfl
  have hl : product (left D e d) = 1 := product_one _ (fun _ => rfl)
  have hi : product (inputs D e x d) = 1 := product_one _ (fun _ => rfl)
  have hr : product (right D e x.length w d z) = 1 := product_one _ (fun _ => rfl)
  have hc : product (cert D e x.length w d) = 6^w := product_each _ 6 (fun _ => rfl)
  have ho : product (outputs D e d) = 1 := by
    apply product_one; intro j; dsimp only; split <;> rfl
  have bulk : product (Tuple.formula e D.tick d) = 1 := by
    rw [Tuple.formula,product_relabel,transitions]
    repeat' (apply product_one; intro)
    rfl
  simp [S,raw,product_append,hb,hl,hi,hr,hc,ho,bulk,show product (delimiter D e x.length d)=1 from rfl]

private theorem first_scan (G : CNF (Fin n)) :
    1 ≤ (counted G (n+1) ∅).2 := by
  rw [counted]
  split
  · rfl
  · split
    · rfl
    · exact Nat.succ_le_succ (Nat.zero_le _)

private theorem rejected (list : List (CNF (Fin n))) (no : (visit list).1 = false) :
    list.length ≤ (visit list).2 := by
  induction list with
  | nil => exact Nat.zero_le _
  | cons G rest ih =>
    rw [visit] at no ⊢
    dsimp only at no ⊢
    split at no
    · contradiction
    · rename_i miss
      rw [if_neg miss]
      have next := ih no
      have tick := first_scan G
      simp only [List.length_cons]; omega

theorem rejecting_scans (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ)
    (no : HistoryCNF.binarySATLanguage (file D e x w d z) = false) :
    6^w ≤ (read (file D e x w d z)).2 := by
  have wrong := (read_correct (file D e x w d z)).trans no
  simp only [read,SpectralRawFormula.parse,Logical.parse,Option.map_some] at wrong ⊢
  exact (history_leaves D e x w d z).symm.le.trans (rejected _ wrong)

end PhysicalPnp.HistoryWriter.Horn
