import PhysicalPnp.ShellReadout

/-! Two Boolean tracks per site, independently clocked toward public stops
on one shell edge. Both experiments use the same stationary local program,
loader, and observer. Only the reversible encoding and sample time differ. -/

namespace PhysicalPnp.ShellReadout

private def advance (g i : Axis n) : Axis n :=
  if h : i.val < g.val then ⟨i.val+1,by have := g.isLt; omega⟩ else i

private def hop (g : Axis n) (s : Site n) : Site n :=
  if s = edge s.val.1 then edge (advance g s.val.1) else s

@[simp] private theorem hop_edge (g i : Axis n) : hop g (edge i) = edge (advance g i) := by
  simp [hop,edge]

private theorem hop_near (g : Axis n) (s : Site n) : dist s (hop g s) ≤ 1 := by
  by_cases onEdge : s = edge s.val.1
  · obtain ⟨i,rfl⟩ : ∃ i : Axis n, s=edge i := ⟨_,onEdge⟩
    rw [hop_edge,dist_edge]
    by_cases h : i.val < g.val <;> simp [advance,h,Nat.dist]
  · simp [hop,onEdge]

/-- Each track copies its next neighbor on the edge until it reaches its
public stop. All off-edge sites retain their state. -/
def wires (a b : Axis n) (seed : Site n → Bool → Bool × Bool) (observe : Bool × Bool → Bool) :
    Controller n (Bool × Bool) where
  load := seed
  update _ past s := ((past (hop a s)).1,(past (hop b s)).2)
  nearest _ _ _ s localEq := by rw [localEq _ (hop_near a s),localEq _ (hop_near b s)]
  observe := observe

private def atTick (g i : Axis n) (t : ℕ) : Axis n :=
  ⟨max i.val (min g.val (i.val+t)),by have := g.isLt; have := i.isLt; omega⟩

@[simp] private theorem at_zero (g i : Axis n) : atTick g i 0 = i := by
  apply Fin.ext
  change max i.val (min g.val (i.val+0)) = i.val
  omega

private theorem at_next (g i : Axis n) (t : ℕ) : atTick g (advance g i) t = atTick g i (t+1) := by
  apply Fin.ext
  by_cases h : i.val < g.val <;> simp only [atTick,advance,h,↓reduceDIte] <;> omega

private theorem streams (a b : Axis n) (seed : Site n → Bool → Bool × Bool) (observe : Bool × Bool → Bool)
    (x : Record n) (t : ℕ) (i : Axis n) :
    (wires a b seed observe).run x t (edge i) =
      ((seed (edge (atTick a i t)) (x (edge (atTick a i t)))).1,
       (seed (edge (atTick b i t)) (x (edge (atTick b i t)))).2) := by
  induction t generalizing i with
  | zero => simp [Controller.run,wires]
  | succ t ih =>
    change (((wires a b seed observe).run x t (hop a (edge i))).1,
      ((wires a b seed observe).run x t (hop b (edge i))).2) = _
    rw [hop_edge,hop_edge,ih (advance a i),ih (advance b i),at_next,at_next]

theorem collected (a b : Axis n) (seed : Site n → Bool → Bool × Bool)
    (observe : Bool × Bool → Bool) (x : Record n) (t : ℕ) (ta : a.val ≤ t) (tb : b.val ≤ t) :
    (wires a b seed observe).read x t =
      observe ((seed (edge a) (x (edge a))).1,(seed (edge b) (x (edge b))).2) := by
  have stop (j : Axis n) (bound : j.val ≤ t) : atTick j 0 t = j := by
    apply Fin.ext
    change max 0 (min j.val (0+t)) = j.val
    omega
  change observe ((wires a b seed observe).run x t (edge 0)) = _
  rw [streams,stop a ta,stop b tb]

/-- A common four-state reader. Only the far site starts with a marked
second track. The origin reports XOR of its two tracks at every clock. -/
def instrument (n : ℕ) : Controller n (Bool × Bool) :=
  wires 0 (Fin.last (n+1)) (fun v b => (b,if v=far n then b else false)) (fun q => q.1 ^^ q.2)

theorem near_now (x : Record n) : (instrument n).read x 0 = x (origin n) := by
  simp [instrument,Controller.read,Controller.run,wires,Ne.symm (far_ne_origin _)]

theorem arrives (x : Record n) (t : ℕ) (enough : n+1 ≤ t) :
    (instrument n).read x t = (x (origin n) ^^ x (far n)) := by
  rw [instrument,collected _ _ _ _ x t (Nat.zero_le t) enough]
  simp [origin,far]

theorem mixed_arrives (x : Record n) (t : ℕ) (enough : n+1 ≤ t) :
    (instrument n).read (encoding n x) t = x (origin n) := by
  rw [arrives _ _ enough,← decode_origin,Equiv.symm_apply_apply]

/-- An exact time threshold, with one four-state reader attaining it. The
lower bound `mixed_lower` also permits any larger local state alphabet. -/
theorem mixed_time_iff (n t : ℕ) :
    (∃ D : Controller n (Bool × Bool), ∀ x : Record n, D.read (encoding n x) t = x (origin n))
      ↔ n+1 ≤ t :=
  ⟨fun ⟨D,h⟩ => mixed_lower D t h,fun h => ⟨instrument n,fun x => mixed_arrives x t h⟩⟩

end PhysicalPnp.ShellReadout
