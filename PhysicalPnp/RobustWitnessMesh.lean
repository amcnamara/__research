import PhysicalPnp.RobustWitnessField

/-! A one-dimensional piecewise-linear witness field. A data bit authorizes
one unit interval with a descending and an ascending affine zero; all other
intervals have constant value one. Adjacent intervals share the endpoint
value one. The displayed mesh has one midpoint per assignment. -/
namespace PhysicalPnp.RobustWitness.Mesh

open Set

def amplitude (b : Bool) : ℤ := if b then -1 else 1

def vertices : List Bool→List ℤ
  | []=>[1]
  | b::bs=>1::amplitude b::vertices bs

theorem vertices_length (bs : List Bool) : (vertices bs).length=2*bs.length+1 := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>simp only [vertices,List.length_cons,ih];omega

theorem vertex_at (bs : List Bool) (i : ℕ) (inside : i<bs.length) :
    (vertices bs)[2*i]?=some 1 ∧ (vertices bs)[2*i+1]?=(bs[i]?).map amplitude := by
  induction bs generalizing i with
  | nil=>simp at inside
  | cons b bs ih=>
    cases i with
    | zero=>exact ⟨rfl,rfl⟩
    | succ i=>simpa [vertices,Nat.mul_add,Nat.add_assoc] using ih i (Nat.lt_of_succ_lt_succ inside)

noncomputable section

def profile (i : ℕ) (x : ℝ) := min 1 (4*|x-((i:ℝ)+1/2)|-1)

private def envelope (a : Vector Bool m) : List (Fin m)→ℝ→ℝ
  | [],_=>1
  | i::is_,x=>let rest:=envelope a is_ x;if a.get i then min (profile i.val x) rest else rest

def curve (a : Vector Bool m) := envelope a (List.finRange m)
def normalized (a : Vector Bool m) (x : ℝ) := curve a ((m:ℝ)*x)

private theorem profile_le (i : ℕ) (x : ℝ) : profile i x≤1:=min_le_left ..

private theorem off_cell {i j : ℕ} (diff : i≠j) {x : ℝ} (hx : x∈Icc (j:ℝ) (j+1)) : profile i x=1 := by
  apply min_eq_left
  obtain ⟨lo,hi⟩:=hx
  rcases lt_or_gt_of_ne diff with less|more
  · have sep : (i:ℝ)+1≤j:=by exact_mod_cast Nat.succ_le_of_lt less
    rw [abs_of_nonneg (by linarith)];linarith
  · have sep : (j:ℝ)+1 ≤ (i:ℝ) :=by exact_mod_cast Nat.succ_le_of_lt more
    rw [abs_of_nonpos (by linarith)];linarith

private theorem envelope_cell (a : Vector Bool m) (j : Fin m) {x : ℝ} (hx : x∈Icc (j.val:ℝ) (j.val+1))
    (ids : List (Fin m)) : envelope a ids x=(if j∈ids ∧ a.get j=true then profile j.val x else 1) := by
  induction ids with
  | nil=>simp [envelope]
  | cons i ids ih=>
    by_cases same:i=j
    · subst i
      cases h:a.get j <;> by_cases mem:j∈ids <;> simp [envelope,ih,h,mem,min_eq_left (profile_le ..)]
    · have off:=off_cell (fun h=>same (Fin.ext h)) hx
      cases h:a.get i <;> by_cases mem:j∈ids ∧ a.get j=true <;>
        simp [envelope,ih,off,h,mem,Ne.symm same,min_eq_right (profile_le ..)]

theorem on_cell (a : Vector Bool m) (j : Fin m) {x : ℝ} (hx : x∈Icc (j.val:ℝ) (j.val+1)) :
    curve a x=if a.get j then profile j.val x else 1 := by simp [curve,envelope_cell a j hx]

theorem left_piece (j : ℕ) {x : ℝ} (hx : x∈Icc (j:ℝ) (j+1/2)) : profile j x=1-4*(x-j) := by
  obtain ⟨l,h⟩:=hx
  unfold profile;rw [abs_of_nonpos (by linarith),min_eq_right (by linarith)];ring

theorem right_piece (j : ℕ) {x : ℝ} (hx : x∈Icc ((j:ℝ)+1/2) (j+1)) : profile j x=4*(x-(j+1/2))-1 := by
  obtain ⟨l,h⟩:=hx
  unfold profile;rw [abs_of_nonneg (by linarith),min_eq_right (by linarith)]

/-- These are precisely the two unperturbed roots on an accepting cell.
The affine slopes on its two halves are respectively -4 and +4. -/
theorem zeros (a : Vector Bool m) (j : Fin m) {x : ℝ} (hx : x∈Icc (j.val:ℝ) (j.val+1)) :
    curve a x=0 ↔ a.get j=true ∧ (x=j.val+1/4 ∨ x=j.val+3/4) := by
  rw [on_cell a j hx]
  cases h:a.get j with
  | false=>norm_num
  | true=>
    simp only [if_true,true_and]
    rcases le_total x ((j.val:ℝ)+1/2) with l|r
    · rw [left_piece j.val ⟨hx.1,l⟩];constructor
      · intro eq;left;linarith
      · rintro (eq|eq) <;> linarith
    · rw [right_piece j.val ⟨r,hx.2⟩];constructor
      · intro eq;right;linarith
      · rintro (eq|eq) <;> linarith

theorem knots (a : Vector Bool m) (j : Fin m) :
    curve a j.val=1 ∧ curve a (j.val+1/2)=(amplitude (a.get j):ℝ) ∧ curve a (j.val+1)=1 := by
  have l : (j.val:ℝ)∈Icc (j.val:ℝ) (j.val+1) := by constructor <;> linarith
  have h : (j.val:ℝ)+1/2∈Icc (j.val:ℝ) (j.val+1) := by constructor <;> linarith
  have r : (j.val:ℝ)+1∈Icc (j.val:ℝ) (j.val+1) := by constructor <;> linarith
  rw [on_cell a j l,on_cell a j h,on_cell a j r]
  have p₀ : profile j.val j.val=1 := by rw [left_piece _ ⟨le_rfl,by linarith⟩];ring
  have p₁ : profile j.val (j.val+1/2)= -1 := by rw [left_piece _ ⟨by linarith,le_rfl⟩];ring
  have p₂ : profile j.val (j.val+1)=1 := by rw [right_piece _ ⟨by linarith,le_rfl⟩];ring
  cases e:a.get j <;> norm_num [amplitude,p₀,p₁,p₂]

private theorem profile_error (i : ℕ) (x y : ℝ) : |profile i x-profile i y|≤4*|x-y| := by
  have h:=abs_abs_sub_abs_le_abs_sub (x-((i:ℝ)+1/2)) (y-((i:ℝ)+1/2))
  rw [sub_sub_sub_cancel_right] at h
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simp) ?_)
  rw [sub_sub_sub_cancel_right,←mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

private theorem envelope_error (a : Vector Bool m) (ids : List (Fin m)) (x y : ℝ) :
    |envelope a ids x-envelope a ids y|≤4*|x-y| := by
  induction ids with
  | nil=>simp [envelope]
  | cons i ids ih=>
    cases h:a.get i
    · simpa [envelope,h] using ih
    · simpa [envelope,h] using (abs_min_sub_min_le_max ..).trans (max_le (profile_error i.val x y) ih)

theorem error (a : Vector Bool m) (x y : ℝ) : |curve a x-curve a y|≤4*|x-y|:=envelope_error ..

theorem normalized_error (a : Vector Bool m) (x y : ℝ) : |normalized a x-normalized a y|≤(4*m)*|x-y| := by
  have h:=error a ((m:ℝ)*x) ((m:ℝ)*y)
  rw [←mul_sub,abs_mul,show |(m:ℝ)|=(m:ℝ) by exact abs_of_nonneg (Nat.cast_nonneg _),←mul_assoc] at h;exact h

theorem continuous (a : Vector Bool m) : Continuous (curve a) :=
  (show LipschitzWith 4 (curve a) from LipschitzWith.of_dist_le_mul (by simpa [Real.dist_eq] using error a)).continuous

theorem blank (a : Vector Bool m) (off : ∀i,a.get i=false) (x : ℝ) : curve a x=1 := by
  have same (ids : List (Fin m)) : envelope a ids x=1 := by
    induction ids with
    | nil=>rfl
    | cons i ids ih=>simp [envelope,off,ih]
  exact same _

private theorem cross {c d : ℝ} (order : c≤d) {g : ℝ→ℝ} (cont : ContinuousOn g (Icc c d))
    (different : (g c<0 ∧ 0<g d) ∨ (0<g c ∧ g d<0)) : ∃x∈Ioo c d,g x=0 := by
  rcases different with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨x,⟨lo,hi⟩,eq⟩:=intermediate_value_Icc order cont (show 0∈Icc _ _ from ⟨l.le,r.le⟩)
    exact ⟨x,⟨lt_of_le_of_ne lo (fun h=>l.ne (h ▸ eq)),lt_of_le_of_ne hi (fun h=>r.ne' (h ▸ eq))⟩,eq⟩
  · obtain ⟨x,⟨lo,hi⟩,eq⟩:=intermediate_value_Icc' order cont (show 0∈Icc _ _ from ⟨r.le,l.le⟩)
    exact ⟨x,⟨lt_of_le_of_ne lo (fun h=>l.ne' (h ▸ eq)),lt_of_le_of_ne hi (fun h=>r.ne (h ▸ eq))⟩,eq⟩

/-- Every accepting row protects separate descending and ascending zeroes
against any continuous error of size strictly below one on the closed mesh. -/
theorem robust_pair (a : Vector Bool m) (j : Fin m) (on_ : a.get j=true) (g : ℝ→ℝ)
    (cont : ContinuousOn g (Icc 0 m)) (close : ∀x∈Icc (0:ℝ) m,|g x-curve a x|<1) :
    (∃x∈Ioo (j.val:ℝ) (j.val+1/2),g x=0) ∧ (∃x∈Ioo ((j.val:ℝ)+1/2) (j.val+1),g x=0) := by
  have left : (0:ℝ)≤j.val:=Nat.cast_nonneg _
  have right : (j.val:ℝ)+1≤m:=by exact_mod_cast j.isLt
  have lle : (j.val:ℝ)≤j.val+1/2:=by linarith
  have rle : (j.val:ℝ)+1/2≤j.val+1:=by linarith
  obtain ⟨kn₀,kn₁,kn₂⟩:=knots a j
  rw [on_] at kn₁
  have l:=close j.val ⟨left,(lle.trans rle).trans right⟩
  have c:=close (j.val+1/2) ⟨left.trans lle,rle.trans right⟩
  have r:=close (j.val+1) ⟨left.trans (lle.trans rle),right⟩
  rw [kn₀] at l;rw [kn₁] at c;rw [kn₂] at r
  change |g (j.val+1/2)-((-1:ℤ):ℝ)|<1 at c
  have lo:= (abs_lt.mp l).1;have mid:= (abs_lt.mp c).2;have hi:= (abs_lt.mp r).1
  norm_num at mid
  exact ⟨cross lle (cont.mono (Icc_subset_Icc left (rle.trans right))) (.inr ⟨by linarith,by linarith⟩),
    cross rle (cont.mono (Icc_subset_Icc (left.trans lle) right)) (.inl ⟨by linarith,by linarith⟩)⟩

theorem normalized_at (a : Vector Bool m) (pos : 0<m) (x : ℝ) : normalized a (x/m)=curve a x := by
  unfold normalized
  rw [mul_div_cancel₀ _ (by exact_mod_cast pos.ne' : (m:ℝ)≠0)]

private theorem unit_of_mesh {m : ℕ} (pos : 0<m) {x : ℝ} (h : x∈Icc (0:ℝ) m) : x/m∈Icc (0:ℝ) 1 := by
  have mpos : (0:ℝ)<m:=by exact_mod_cast pos
  exact ⟨div_nonneg h.1 mpos.le,(div_le_iff₀ mpos).mpr (by simpa using h.2)⟩

/-- Unit-length domain with the same perturbation tolerance and a separate
crossing for every set bit. Positive conclusions use the IVT on the actual
piecewise-linear field compared with an arbitrary continuous function. -/
theorem normalized_robust (a : Vector Bool m) (pos : 0<m) (g : ℝ→ℝ) (cont : ContinuousOn g (Icc 0 1))
    (close : ∀x∈Icc (0:ℝ) 1,|g x-normalized a x|<1) :
    (∃x∈Icc (0:ℝ) 1,g x=0) ↔ ∃j,a.get j=true := by
  constructor
  · rintro ⟨x,inside,zero⟩
    by_contra! off
    have gap:=close x inside
    rw [zero,normalized,blank a (fun i=>Bool.eq_false_iff.mpr (off i))] at gap;norm_num at gap
  · rintro ⟨j,hit⟩
    let G (x : ℝ):=g (x/m)
    have honest : ContinuousOn G (Icc 0 m) := cont.comp (continuous_id.div_const _).continuousOn (fun _ hx=>unit_of_mesh pos hx)
    have precise (x : ℝ) (hx : x∈Icc (0:ℝ) m) : |G x-curve a x|<1 := by
      rw [←normalized_at a pos x];exact close _ (unit_of_mesh pos hx)
    obtain ⟨⟨x,hx,zero⟩,_⟩:=robust_pair a j hit G honest precise
    have lo : (0:ℝ)≤j.val := Nat.cast_nonneg _
    have hi : (j.val:ℝ)+1≤m:=by exact_mod_cast j.isLt
    exact ⟨x/m,unit_of_mesh pos ⟨lo.trans hx.1.le,by linarith [hx.2]⟩,zero⟩

/-- If there is a live cell the normalized Lipschitz cost `4*m` is sharp,
even when distances are tested only on the unit interval. -/
theorem slope_lower (a : Vector Bool m) (j : Fin m) (hit : a.get j=true) (K : ℝ)
    (budget : ∀x∈Icc (0:ℝ) 1,∀y∈Icc (0:ℝ) 1,|normalized a x-normalized a y|≤K*|x-y|) : 4*(m:ℝ)≤K := by
  have pos:=j.pos
  have mpos : (0:ℝ)<m:=by exact_mod_cast pos
  have lo : (0:ℝ)≤j.val:=Nat.cast_nonneg _
  have hi : (j.val:ℝ)+1≤m:=by exact_mod_cast j.isLt
  have l:=(unit_of_mesh pos (x:=(j.val:ℝ)) ⟨lo,by linarith⟩)
  have c:=(unit_of_mesh pos (x:=(j.val:ℝ)+1/2) ⟨by linarith,by linarith⟩)
  have h:=budget _ l _ c
  obtain ⟨first,mid,_⟩:=knots a j
  rw [hit] at mid
  rw [normalized_at a pos,normalized_at a pos,first,mid,←sub_div,show (j.val:ℝ)-(j.val+1/2)= -(1/2) by ring,
    abs_div,abs_neg,abs_of_nonneg mpos.le] at h
  norm_num [amplitude,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at h
  have h':=(le_div_iff₀ mpos).mp (show (2:ℝ)≤(K*(1/2))/m by convert h using 1;ring)
  linarith

end
end PhysicalPnp.RobustWitness.Mesh
