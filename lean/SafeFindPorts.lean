import SafeFindAccumulator

/-! Scan in the same edge order at each site as the matrix printer.
Use the per-label inverse only to prove that each incidence occurs. -/
namespace SafeFind.Strip

def leftEnd (a i k : ℕ) :=
  if decide (i < area a) then here a i else src a (here a (i-area a)) k

def edgeAt (a : ℕ) (p : Point) (k : ℕ) := 9 * site a p + k
def indices (a i : ℕ) :=
  (List.range 9).map fun k => edgeAt a (leftEnd a i k) k
def ports (a i : ℕ) :=
  let set := indices a i
  (List.range (9*area a)).filter (fun e => set.any (fun j => j == e))

variable {a i k e : ℕ} {p : Point}

theorem left_inside (ha : 0<a) (hi : i<sites a) (k : ℕ) :
    Inside a (leftEnd a i k) := by
  unfold sites at hi
  unfold leftEnd
  split
  · next h => exact inside_here ha (decide_eq_true_eq.mp h)
  · next h =>
    have d := mt decide_eq_true_eq.mpr h
    exact in_src (inside_here ha (by omega)) _

theorem edge_lt (hp : Inside a p) (hk : k<9) : edgeAt a p k < 9*area a := by
  have h := site_lt hp
  unfold edgeAt
  omega

theorem edge_iff (ha : 0<a) (hi : i<sites a) (hp : Inside a p) (hk : k<9) :
    edgeAt a p k ∈ indices a i ↔ i=site a p ∨ i=area a + site a (dest a p k) := by
  have e := site_lt hp
  have d := site_lt (in_dest hp k)
  constructor
  · intro mem
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hj
    unfold edgeAt at eq
    have same : j=k := by omega
    subst j
    have ps : site a (leftEnd a i k) = site a p := by omega
    have peq := congrArg (here a) ps
    rw [here_site (left_inside ha hi k),here_site hp] at peq
    unfold leftEnd at peq
    by_cases h : i < area a
    · rw [if_pos (decide_eq_true h)] at peq
      exact .inl (by rw [←peq,site_here])
    · rw [if_neg (mt decide_eq_true_eq.mp h)] at peq
      have right := congrArg (dest a · k) peq
      unfold sites at hi
      dsimp only at right
      rw [dest_src (inside_here ha (by omega : i-area a < area a)) hk] at right
      right
      rw [←right,site_here]
      omega
  · intro h
    refine List.mem_map.mpr ⟨k,List.mem_range.mpr hk,?_⟩
    unfold leftEnd
    rcases h with rfl|rfl
    · rw [if_pos (decide_eq_true e),here_site hp]
    · rw [if_neg (by simp),Nat.add_sub_cancel_left,here_site (in_dest hp k),src_dest hp hk]

theorem indices_small (ha : 0<a) (hi : i<sites a) (mem : e ∈ indices a i) :
    e<9*area a := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  exact edge_lt (left_inside ha hi k) (List.mem_range.mp hk)

theorem ports_perm (ha : 0<a) (hi : i<sites a) : (ports a i).Perm (indices a i) := by
  have un : (indices a i).Nodup := by
    refine List.nodup_range.map_on ?_
    intro x hx y hy eq
    have ax := List.mem_range.mp hx
    have ay := List.mem_range.mp hy
    unfold edgeAt at eq
    omega
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) un).mpr
  intro e
  simp only [ports,List.mem_filter,List.mem_range,List.any_eq_true,beq_iff_eq,
    exists_eq_right]
  exact and_iff_right_of_imp (indices_small ha hi)

theorem ports_size (ha : 0<a) (hi : i<sites a) : (ports a i).length = 9 := by
  rw [(ports_perm ha hi).length_eq,indices,List.length_map,List.length_range]

theorem port_small (h : e ∈ ports a i) : e < 9*area a :=
  List.mem_range.mp (List.mem_filter.mp h).1

theorem ordered (ha : 0<a) (hi : i<sites a) (u : ℕ → ℕ) :
    ((ports a i).map u).sum =
      totalOn 9 (fun k => u (edgeAt a (leftEnd a i k) k)) := by
  rw [((ports_perm ha hi).map u).sum_eq,indices,List.map_map]
  rfl

theorem leftEnd.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => leftEnd (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ => leftEnd p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold leftEnd
  find_prog

theorem edgeAt.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Point} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => edgeAt (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Point × ℕ => edgeAt p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold edgeAt
  find_prog

theorem indices.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => indices (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => indices p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold indices
  find_prog

theorem ports.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => ports (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => ports p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold ports
  find_prog

end SafeFind.Strip
