import PhysicalPnp.TourSwitchPairedDiscoveryWidth
import PhysicalPnp.TourSwitchPairedOrderRaw

/-! Starting from just adjacency bits, infer the side, parse its matching,
discover the cyclic order, and give the existing frontier reader ordinary
numeric root addresses. Its own check of an optional order applies on every
file. The seven-site theorem concerns intact paired graphs. -/
namespace PhysicalPnp.TourSwitchPairedDiscovery

open TourSwitchPaired (Vertex matrix)
open TourSwitchParse (Board parse prepare)
open TourSwitchWord (side encode)
open GroundReadoutBinarySolver (Meter)

/-- In the indexed cost model, each of the three Boolean products tries at
most n³ middle vertices. For each prospective start, target testing examines
at most n² pairs. Both scans for each partner and successor use at most n
vertices. The stored grid, transpose, temporary grids and target lists are
charged as well. We also charge for rebuilding the parser's root vector. -/
def discoveryCost (v count : ℕ) :=
  48*(v+1)^3 + 50*(v+1)^2 + 35*(v+1)*(count+1) + TourSwitchParse.orbitAllowance v + 25

theorem product_trials (v : ℕ) :
    (∑ _i : Fin v, ∑ _j : Fin v, (List.finRange v).length) = v^3 := by simp [pow_succ,Nat.mul_assoc]

theorem start_pairs (T : Groups v) : (∑i : Fin v, (targets T i).length^2) ≤ v^3 := by
  calc
    _ ≤ ∑ _i : Fin v, v^2 := Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left
      (by simpa [targets] using List.length_filter_le (get T.arrow i) (List.finRange v)) _
    _ = _ := by simp [pow_succ,Nat.mul_comm]

theorem discoveryCost_le (fit : count ≤ v) : discoveryCost v count ≤ 400*(v+1)^3 := by
  unfold discoveryCost TourSwitchParse.orbitAllowance
  have le := Nat.mul_le_mul_left (35*(v+1)) (Nat.succ_le_succ fit)
  nlinarith [Nat.zero_le v,Nat.zero_le (v^2),Nat.zero_le (v^3)]

/-- The public shape is n=6b. Every raw matrix access below indexes an
array constructed once for the grouping pass, in addition to the parser's
own array. Zero/nonmatching dimensions yield no proposed order. -/
def reportAt : ℕ → Word → Meter (Option (List ℕ))
  | 0, _ => ⟨none,1⟩
  | n+1, w =>
    let v := n+1
    let m := v/6-1
    if v≠6*(m+1) then ⟨none,8⟩ else
      let main := prepare v w
      match main.value with
      | none => ⟨none,main.steps+10⟩
      | some s =>
        let data := w.toArray
        let names := (propose s.board m (TourSwitchParse.bytes v data)).map (List.map Fin.val)
        ⟨names,main.steps+5*data.size+discoveryCost v (m+1)+12⟩

def report (w : Word) : Meter (Option (List ℕ)) :=
  let L := w.length
  let job := reportAt (side L) w
  ⟨job.value,TourSwitchRawBranch.sideAllowance L+job.steps+2⟩

def hint (w : Word) := (report w).value

theorem reportAt_value (w : Word) (shape : n+1=6*(m+1)) :
    (reportAt (n+1) w).value = (parse (n+1) w).bind (fun B =>
      (propose B m (TourSwitchParse.matrix (n+1) w)).map (List.map Fin.val)) := by
  have count : (n+1)/6-1=m := by omega
  unfold reportAt
  dsimp only
  rw [count,if_neg (not_not_intro shape),TourSwitchParse.prepare_value]
  cases parse (n+1) w <;> rfl

theorem reportAt_steps (v : ℕ) (w : Word) :
    (reportAt v w).steps ≤ 9*w.length + 900*(v+1)^3 + 18 := by
  cases v with
  | zero => simp [reportAt]
  | succ n =>
    have pc := TourSwitchParse.prepare_steps (n+1) w
    unfold reportAt
    dsimp only
    by_cases fit : n+1=6*((n+1)/6-1+1)
    · have dc := discoveryCost_le (v:=n+1) (count:=(n+1)/6-1+1) (by omega)
      rw [if_neg (not_not_intro fit)]
      cases (prepare (n+1) w).value <;> simp only [List.size_toArray] <;> omega
    · rw [if_pos fit]
      change 8 ≤ _
      omega

theorem report_steps (w : Word) :
    (report w).steps ≤ TourSwitchRawBranch.sideAllowance w.length + 9*w.length +
      900*(side w.length+1)^3 + 20 := by
  change TourSwitchRawBranch.sideAllowance _ + (reportAt _ _).steps + 2 ≤ _
  have := reportAt_steps (side w.length) w
  omega

private theorem card_sites (e : Fin (n+1) ≃ Vertex m) : n+1=6*(m+1) := by
  have eq := Fintype.card_congr e
  simp [Vertex,TourSwitchLaneIndex.Dot,TourSwitchLaneIndex.Block] at eq
  omega

/-- The addresses returned by a raw run name every parser root exactly
once. Their frontier guarantee holds for every hidden relabeling. -/
theorem named (e : Fin (n+1) ≃ Vertex m) :
    let w := encode (matrix e)
    ∃ (B : Board (n+1)) (rs : List (Fin (n+1))), parse (n+1) w = some B ∧
      hint w = some (rs.map Fin.val) ∧ rs.Perm B.directory.roots ∧
      TourSwitchFrontier.width (TourSwitchFrontier.groups B.directory rs) ≤ 7 := by
  let w := encode (matrix e)
  have shape := card_sites e
  have sideEq : side w.length=n+1 := by simp [w]
  have has := (TourSwitchParse.parse_isSome (n+1) w).2
    ⟨TourSwitchWord.encode_length _, by rw [TourSwitchWord.matrix_encode]; exact TourSwitchPaired.regular _⟩
  obtain ⟨B,hit⟩ := Option.isSome_iff_exists.mp has
  have spec := TourSwitchParse.parse_spec _ _ _ hit
  rw [TourSwitchWord.matrix_encode] at spec
  obtain ⟨rs,discovered,perm,small⟩ := propose_seven B e spec
  have named : hint w=some (rs.map Fin.val) := by
    change (reportAt (side w.length) w).value=_
    rw [sideEq,reportAt_value w shape,hit]
    change (propose B m (TourSwitchParse.matrix (n+1) w)).map _ = _
    rw [TourSwitchWord.matrix_encode,discovered]
    rfl
  exact ⟨B,rs,hit,named,perm,small⟩

theorem raw_width (e : Fin (n+1) ≃ Vertex m) :
    let w := encode (matrix e)
    TourSwitchFrontier.widthAt (hint w) (side w.length) w ≤ 7 := by
  obtain ⟨_,rs,hit,found,perm,small⟩ := named e
  change TourSwitchFrontier.widthAt _ _ _ ≤ 7
  rw [found,TourSwitchFrontier.widthAt_chosen _ hit rs perm]
  exact small

theorem hint_length (e : Fin (n+1) ≃ Vertex m) :
    TourSwitchFrontier.hintLength (hint (encode (matrix e))) ≤ n+1 := by
  obtain ⟨B,rs,_,found,perm,_⟩ := named e
  rw [found]
  change (rs.map Fin.val).length ≤ n+1
  rw [List.length_map,perm.length_eq]
  simpa only [TourSwitchParse.Directory.roots,List.length_finRange] using
    List.length_filter_le (fun i => B.directory.root i == i) (List.finRange (n+1))

theorem raw_dimension (e : Fin (n+1) ≃ Vertex m) :
    let w := encode (matrix e)
    TourSwitchFrontier.dimensionAt (hint w) (side w.length) w ≤ 128 := by
  simp only [TourSwitchFrontier.dimensionAt_pow]
  exact Nat.pow_le_pow_right (by decide) (raw_width e)

end PhysicalPnp.TourSwitchPairedDiscovery
