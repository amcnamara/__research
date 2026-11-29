import RobustNumbering

/-! Reversing each labeled MGG shear on the actual row-major vertex list. -/
namespace RobustLift.MGG

def forward (j : Fin 4) : Fin 8 := ⟨j.val, by omega⟩
def backward (j : Fin 4) : Fin 8 := ⟨j.val+4, by omega⟩

private theorem coords {s : Nat} (hs : 0<s) (x y : Nat) (hy : y<s) :
    (x*s+y)/s=x ∧ (x*s+y)%s=y := by
  rw [Nat.mul_comm x s,Nat.mul_add_div hs,Nat.mul_add_mod,Nat.div_eq_of_lt hy,Nat.mod_eq_of_lt hy]
  exact ⟨Nat.add_zero _,rfl⟩

private theorem shifts {s a d : Nat} (ha : a<s) (hd : d≤3*s) :
    ((a+d)%s+3*s-d)%s=a ∧ ((a+3*s-d)%s+d)%s=a := by
  have h (b : Nat) : b+3*s-d=b+(3*s-d) := by omega
  constructor
  · rw [h,Nat.mod_add_mod,show a+d+(3*s-d)=a+3*s by omega,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_add_mod,show a+3*s-d+d=a+3*s by omega,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt ha]

private theorem horizontal {s x y k : Nat} (hs : 0<s) (hx : x<s) (hy : y<s) (hk : k<2) :
    let d := 2*y+k
    let u := ((x+d)%s)*s+y
    let w := ((x+3*s-d)%s)*s+y
    ((u/s+3*s-(2*(u%s)+k))%s)*s+u%s=x*s+y ∧
      ((w/s+2*(w%s)+k)%s)*s+w%s=x*s+y := by
  dsimp only
  rw [(coords hs _ y hy).1,(coords hs _ y hy).2,(coords hs _ y hy).1,(coords hs _ y hy).2,
    Nat.add_assoc, (shifts hx (d:=2*y+k) (by omega)).1, (shifts hx (d:=2*y+k) (by omega)).2]
  exact ⟨rfl,rfl⟩

private theorem vertical {s x y k : Nat} (hs : 0<s) (hx : x<s) (hy : y<s) (hk : k<2) :
    let d := 2*x+k
    let u := x*s+(y+d)%s
    let w := x*s+(y+3*s-d)%s
    (u/s)*s+(u%s+3*s-(2*(u/s)+k))%s=x*s+y ∧
      (w/s)*s+(w%s+2*(w/s)+k)%s=x*s+y := by
  dsimp only
  rw [(coords hs x _ (Nat.mod_lt _ hs)).1,(coords hs x _ (Nat.mod_lt _ hs)).2,
    (coords hs x _ (Nat.mod_lt _ hs)).1,(coords hs x _ (Nat.mod_lt _ hs)).2,
    Nat.add_assoc _ (2*_) k, (shifts hy (d:=2*x+k) (by omega)).1,
    (shifts hy (d:=2*x+k) (by omega)).2]
  exact ⟨rfl,rfl⟩

theorem reverse_steps (s v : Nat) (hs : 0<s) (hv : v∈vertices s) (j : Fin 4) :
    neighbor s (neighbor s v (forward j)) (backward j)=v ∧
    neighbor s (neighbor s v (backward j)) (forward j)=v := by
  let x := v/s
  let y := v%s
  have hx : x<s := (Nat.div_lt_iff_lt_mul hs).mpr (List.mem_range.mp hv)
  have hy : y<s := Nat.mod_lt _ hs
  have hxy : x*s+y=v := by simpa [x,y,Nat.mul_comm] using Nat.div_add_mod v s
  have fj : j.val%4=j.val := Nat.mod_eq_of_lt j.isLt
  have bj : (j.val+4)%4=j.val := by omega
  have back : ¬j.val+4<4 := by omega
  simp only [neighbor,forward,backward,fj,bj,j.isLt,back,if_true,if_false]
  change ((if j.val<2 then _ else _)=v ∧ (if j.val<2 then _ else _)=v)
  by_cases h : j.val<2
  · simp only [h,if_true,Nat.add_assoc _ (2*_) _]
    simpa only [hxy,Nat.add_assoc _ (2*_) _] using horizontal hs hx hy (k:=j.val%2) (Nat.mod_lt _ (by decide))
  · simp only [h,if_false,Nat.add_assoc _ (2*_) _]
    simpa only [hxy,Nat.add_assoc _ (2*_) _] using vertical hs hx hy (k:=j.val%2) (Nat.mod_lt _ (by decide))

private theorem count_unique (xs : List Nat) (u : xs.Nodup) (a : Nat) :
    xs.count a = if a∈xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨away,tail⟩ := List.nodup_cons.mp u
    by_cases same : a=b
    · subst b; simp [List.count_cons,ih tail,away]
    · simp [List.count_cons,ih tail,same,Ne.symm same]

theorem forward_perm (s : Nat) (hs : 0<s) (j : Fin 4) :
    ((vertices s).map (fun v => neighbor s v (forward j))).Perm (vertices s) := by
  let p := fun v => neighbor s v (forward j)
  let r := fun v => neighbor s v (backward j)
  have inject : ∀ a∈vertices s, ∀ b∈vertices s, p a=p b → a=b := by
    intro a ha b hb ab
    exact (reverse_steps s a hs ha j).1.symm.trans ((congrArg r ab).trans (reverse_steps s b hs hb j).1)
  have u : (vertices s).Nodup := List.nodup_range
  have same (v : Nat) : v∈(vertices s).map p ↔ v∈vertices s := by
    constructor
    · intro hit
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hit
      exact neighbor_mem _ _ hs ha _
    · intro hv
      exact List.mem_map.mpr ⟨r v,neighbor_mem _ _ hs hv _,(reverse_steps s v hs hv j).2⟩
  apply List.perm_iff_count.mpr
  intro v
  rw [count_unique _ (nodup_map_on _ p u inject),count_unique _ u]
  simp only [same]

def zsum (f : α → Int) : List α → Int
  | [] => 0
  | x::xs => f x + zsum f xs

theorem zcongr (xs : List α) (f g : α → Int) (h : ∀ x∈xs, f x=g x) : zsum f xs=zsum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [zsum,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem zadd (xs : List α) (f g : α → Int) : zsum (fun x => f x+g x) xs=zsum f xs+zsum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [zsum,ih]; omega

theorem zswap (xs : List α) (ys : List β) (f : α → β → Int) :
    zsum (fun x => zsum (f x) ys) xs=zsum (fun y => zsum (fun x => f x y) xs) ys := by
  induction xs with
  | nil => induction ys with
           | nil => rfl
           | cons _ _ ih => simpa only [zsum,Int.zero_add] using ih
  | cons x xs ih => simp only [zsum,zadd,ih]

theorem zscale (xs : List α) (a : Int) (f : α → Int) :
    zsum (fun x => a*f x) xs=a*zsum f xs := by
  induction xs with
  | nil => simp [zsum]
  | cons x xs ih => simp [zsum,ih,Int.mul_add]

theorem zconst (xs : List α) (k : Int) : zsum (fun _ => k) xs=(xs.length:Int)*k := by
  induction xs with
  | nil => simp [zsum]
  | cons x xs ih => simp [zsum,ih,Int.add_mul,Int.add_comm]

theorem znat (xs : List α) (f : α → Nat) : zsum (fun x => (f x:Int)) xs=(total f xs:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [zsum,total,ih]

private theorem zperm {xs ys : List α} (p : xs.Perm ys) (f : α → Int) : zsum f xs=zsum f ys := by
  induction p with
  | nil => rfl
  | cons a h ih => simp [zsum,ih]
  | swap a b tail => simp only [zsum]; omega
  | trans _ _ a b => exact a.trans b

private theorem zmap (xs : List α) (f : β → Int) (p : α → β) :
    zsum f (xs.map p)=zsum (fun x => f (p x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [zsum,ih]

def arcs (s : Nat) (h : Nat → Nat → Int) := zsum (fun j =>
  zsum (fun v => h v (neighbor s v j)) (vertices s)) (List.finRange 8)

def positives (s : Nat) (h : Nat → Nat → Int) := zsum (fun j =>
  zsum (fun v => h v (neighbor s v (forward j))) (vertices s)) (List.finRange 4)

private theorem split8 (f : Fin 8 → Int) :
    zsum f (List.finRange 8)=zsum (fun j => f (forward j)+f (backward j)) (List.finRange 4) := by
  change f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+0)))))))=
    (f 0+f 4)+((f 1+f 5)+((f 2+f 6)+((f 3+f 7)+0)))
  omega

/-- Each forward slot pairs with its own reverse, even for loops and repeated endpoints. -/
theorem arcs_as_forward (s : Nat) (hs : 0<s) (h : Nat → Nat → Int) :
    arcs s h=positives s (fun v u => h v u+h u v) := by
  unfold arcs positives
  rw [split8]
  apply zcongr; intro j _
  rw [zadd]
  congr 1
  let f := fun u => h u (neighbor s u (backward j))
  rw [←zperm (forward_perm s hs j) f,zmap]
  apply zcongr; intro v hv
  exact congrArg (h (neighbor s v (forward j))) (reverse_steps s v hs hv j).1

/-- The four Isabelle AFP labels, in its horizontal, vertical, shifted-horizontal,
    shifted-vertical order. The arithmetic is integer Euclidean remainder. -/
def afpStep (s : Nat) (point : Int × Int) (l : Fin 4) (sign : Int) : Int × Int :=
  let (x,y) := point
  if l.val%2=0 then ((x+sign*(2*y+(l.val/2 : Nat)))%s,y)
  else (x,(y+sign*(2*x+(l.val/2 : Nat)))%s)

def afpIndex (s v : Nat) (l : Fin 4) (sign : Int) :=
  let p := afpStep s ((v/s : Nat),(v%s : Nat)) l sign
  p.1.toNat*s+p.2.toNat

def afpLabel (j : Fin 4) : Fin 4 := ⟨j.val/2+2*(j.val%2),by omega⟩

private theorem plus_int (s a b k : Nat) :
    (((a:Int)+(2*(b:Int)+(k:Int)))%(s:Int)).toNat=(a+2*b+k)%s := by
  have h : (↑(a+(2*b+k)):Int)=(a:Int)+(2*(b:Int)+(k:Int)) := by simp
  rw [←h,←Int.ofNat_emod,Nat.add_assoc]
  rfl

private theorem minus_int (s a b k : Nat) (hb : b<s) (hk : k<2) :
    (((a:Int)-(2*(b:Int)+(k:Int)))%(s:Int)).toNat=(a+3*s-(2*b+k))%s := by
  have hd : 2*b+k≤a+3*s := by omega
  have cast : (↑(a+3*s-(2*b+k)):Int)=((a:Int)-(2*(b:Int)+(k:Int)))+3*(s:Int) := by
    rw [Int.ofNat_sub hd]
    simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int,Int.reduceOfNat]
    omega
  have modcast := congrArg (fun x : Int => x%(s:Int)) cast
  dsimp only at modcast
  rw [←Int.ofNat_emod,Int.add_mul_emod_self] at modcast
  rw [←modcast]; rfl

theorem afp_slots (s v : Nat) (hs : 0<s) (hv : v∈vertices s) (j : Fin 4) :
    afpIndex s v (afpLabel j) 1=neighbor s v (forward j) ∧
    afpIndex s v (afpLabel j) (-1)=neighbor s v (backward j) := by
  have hx : v/s<s := (Nat.div_lt_iff_lt_mul hs).mpr (List.mem_range.mp hv)
  have hy := Nat.mod_lt v hs
  have left : (j.val/2+2*(j.val%2))%2=0 ↔ j.val<2 := by omega
  have offset : (j.val/2+2*(j.val%2))/2=j.val%2 := by omega
  have small : j.val%4=j.val := Nat.mod_eq_of_lt j.isLt
  have extra : (j.val+4)%4=j.val := by omega
  have large : ¬j.val+4<4 := by omega
  have hk : j.val%2<2 := Nat.mod_lt _ (by decide)
  simp only [afpIndex,afpStep,afpLabel,neighbor,forward,backward,left,offset,
    small,extra,j.isLt,large,if_true,if_false]
  by_cases h : j.val<2 <;>
    simp only [h,if_true,if_false,Int.one_mul,Int.neg_one_mul,←Int.sub_eq_add_neg,
      plus_int,minus_int _ _ _ _ hx hk,minus_int _ _ _ _ hy hk] <;> exact ⟨rfl,rfl⟩

def afpArcs (s : Nat) (h : Nat → Nat → Int) := zsum (fun l =>
  zsum (fun v => h v (afpIndex s v l 1)+h v (afpIndex s v l (-1))) (vertices s)) (List.finRange 4)

private theorem permute_labels (f : Fin 4 → Int) :
    zsum (fun j => f (afpLabel j)) (List.finRange 4)=zsum f (List.finRange 4) := by
  change f 0+(f 2+(f 1+(f 3+0)))=f 0+(f 1+(f 2+(f 3+0)))
  omega

theorem afp_arcs_eq (s : Nat) (hs : 0<s) (h : Nat → Nat → Int) : afpArcs s h=arcs s h := by
  unfold afpArcs arcs
  rw [←permute_labels,split8]
  apply zcongr; intro j _
  rw [←zadd]
  apply zcongr; intro v hv
  rw [(afp_slots s v hs hv j).1,(afp_slots s v hs hv j).2]

end RobustLift.MGG
