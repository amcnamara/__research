import PhysicalPnp.FixedBathTickets

/-! Running a finite stochastic transition driven by uniform integer tickets
from a fixed number of independent fair bits. The fallback on exhausted
retries is a self-loop. The output is an actual deterministic function of
the supplied binary tape. -/
namespace PhysicalPnp.WarmCoinSampler

open FixedBathTickets (bits Block)
variable {A X : Type*}

noncomputable def mean [Fintype A] (f : A→ℝ) := (∑ a,f a)/(Fintype.card A:ℝ)

theorem mean_const [Fintype A] [Nonempty A] (c : ℝ) : mean (fun _ : A => c)=c := by
  have : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean,this]

theorem mean_le [Fintype A] {f g : A→ℝ} (h : ∀ a,f a≤g a) : mean f≤mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _=>h a)) (by positivity)

theorem mean_band [Fintype A] [Nonempty A] {f : A→ℝ} (band : ∀a,f a∈Set.Icc (0:ℝ) 1) :
    mean f∈Set.Icc (0:ℝ) 1 := by
  constructor
  · simpa only [mean_const] using mean_le (f:=fun _=>0) (fun a=>(band a).1)
  · simpa only [mean_const] using mean_le (g:=fun _=>1) (fun a=>(band a).2)

theorem mean_add [Fintype A] (f g : A→ℝ) : mean (fun a => f a+g a)=mean f+mean g := by
  simp only [mean,Finset.sum_add_distrib,add_div]

theorem mean_close [Fintype A] [Nonempty A] {f g : A→ℝ} {d : ℝ} (close : ∀a,|f a-g a|≤d) :
    |mean f-mean g|≤d := by
  rw [abs_sub_le_iff]
  constructor
  · have h := mean_le (f:=f) (g:=fun a=>g a+d) (fun a=>by dsimp; have := (abs_sub_le_iff.mp (close a)).1; linarith)
    rw [mean_add,mean_const] at h; linarith
  · have h := mean_le (f:=g) (g:=fun a=>f a+d) (fun a=>by dsimp; have := (abs_sub_le_iff.mp (close a)).2; linarith)
    rw [mean_add,mean_const] at h; linarith

theorem mean_equiv {B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    mean (fun a=>f (e a))=mean f := by simp only [mean,e.sum_comp,Fintype.card_congr e]

theorem mean_head [Fintype A] (r : ℕ) (f : (Fin (r+1)→A)→ℝ) :
    mean f=mean (fun first : A => mean (fun rest : Fin r→A => f (Fin.cons first rest))) := by
  simp only [mean,←Finset.sum_div,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,pow_succ,div_div]
  rw [←(Fin.consEquiv (fun _ : Fin (r+1)=>A)).sum_comp f,Fintype.sum_prod_type]
  simp only [Nat.cast_mul,Nat.cast_pow]
  rfl

private theorem accepted_sum {M : ℕ} (g : Fin M→ℝ) :
    (∑ u : Block M,(FixedBathTickets.draw M u).elim 0 g)=∑i,g i := by
  have expand (u : Block M) : (FixedBathTickets.draw M u).elim 0 g=∑i,if FixedBathTickets.draw M u=some i then g i else 0 := by
    cases h : FixedBathTickets.draw M u <;> simp
  simp_rw [expand,FixedBathTickets.draw_some_iff]
  rw [Finset.sum_comm]
  simp

private theorem trial {M : ℕ} (hm : 0<M) (g : Fin M→ℝ) (v : ℝ) :
    mean (fun u=>(FixedBathTickets.draw M u).elim v g)=
      (FixedBathTickets.rate M:ℝ)*mean g+(1-FixedBathTickets.rate M)*v := by
  have shift (o : Option (Fin M)) : o.elim v g=o.elim 0 (fun i=>g i-v)+v := by cases o <;> simp
  have pos : (M:ℝ)≠0 := by exact_mod_cast hm.ne'
  simp only [mean,shift,Finset.sum_add_distrib,accepted_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Block,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,FixedBathTickets.rate,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat]
  field_simp [pos]
  ring

noncomputable def miss (M r : ℕ) : ℝ := (1-(FixedBathTickets.rate M:ℝ))^r

theorem miss_band {M : ℕ} (pos : 0<M) (r : ℕ) : 0≤miss M r ∧ miss M r≤(1/2:ℝ)^r := by
  have ⟨lo,hi⟩ := FixedBathTickets.rate_band pos
  have a : ((1:ℝ)/2)≤FixedBathTickets.rate M := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr lo
  have b : (FixedBathTickets.rate M:ℝ)≤1 := by exact_mod_cast hi
  exact ⟨pow_nonneg (sub_nonneg.mpr b) _,pow_le_pow_left₀ (sub_nonneg.mpr b) (by linarith) r⟩

theorem capped_ticket {M : ℕ} (hm : 0<M) (g : Fin M→ℝ) (fallback : ℝ) (r : ℕ) :
    mean (fun u=>(FixedBathTickets.run M r u).elim fallback g)=
      (1-miss M r)*mean g+miss M r*fallback := by
  induction r with
  | zero => simp [FixedBathTickets.run,mean_const,miss]
  | succ r ih =>
    let previous := (1-miss M r)*mean g+miss M r*fallback
    have head (s : Block M) :
        mean (fun u : Fin r→Block M => (FixedBathTickets.run M (r+1) (Fin.cons s u)).elim fallback g)=
          (FixedBathTickets.draw M s).elim previous g := by
      cases h : FixedBathTickets.draw M s with
      | none => simpa only [FixedBathTickets.run,Fin.cons_zero,Fin.tail_cons,h,Option.elim_none,previous] using ih
      | some t => simp [FixedBathTickets.run,h,mean_const]
    rw [mean_head]
    simp only [head,trial hm,previous,miss,pow_succ]
    ring

abbrev Tape (M r T : ℕ) := Fin T → Fin r → Block M

def tick {M : ℕ} (move : X→Fin M→X) (r : ℕ) (x : X) (u : Fin r→Block M) : X :=
  (FixedBathTickets.run M r u).elim x (move x)

def run {M : ℕ} (move : X→Fin M→X) (r : ℕ) : (T : ℕ) → X → Tape M r T → X
  | 0,x,_ => x
  | T+1,x,u => run move r T (tick move r x (u 0)) (Fin.tail u)

noncomputable def ideal {M : ℕ} (move : X→Fin M→X) : ℕ → (X→ℝ) → X → ℝ
  | 0,f,x => f x
  | t+1,f,x => mean (fun ticket=>ideal move t f (move x ticket))

private theorem ideal_band {M : ℕ} (hm : 0<M) (move : X→Fin M→X) (t : ℕ) (f : X→ℝ) (band : ∀x,f x∈Set.Icc (0:ℝ) 1) (x : X) :
    ideal move t f x ∈ Set.Icc (0:ℝ) 1 := by
  letI : NeZero M := ⟨hm.ne'⟩
  induction t generalizing x with
  | zero => exact band x
  | succ t ih => exact mean_band (fun _ => ih _)

private theorem tick_mean {M : ℕ} (hm : 0<M) (move : X→Fin M→X) (r : ℕ) (f : X→ℝ) (x : X) :
    mean (fun u => f (tick move r x u))=(1-miss M r)*mean (fun j=>f (move x j))+miss M r*f x := by
  have score (u : Fin r→Block M) : f (tick move r x u)=(FixedBathTickets.run M r u).elim (f x) (fun j=>f (move x j)) := by
    unfold tick
    cases FixedBathTickets.run M r u <;> rfl
  simp only [score,capped_ticket hm]

/-- One shared ticket may choose both the site and its new value. Local
roundoff is a missing update of probability at most 2^(-r). -/
theorem run_error {M : ℕ} (hm : 0<M) (move : X→Fin M→X) (r T : ℕ) (f : X→ℝ) (band : ∀x,f x∈Set.Icc (0:ℝ) 1) (x : X) :
    |mean (fun u=>f (run move r T x u))-ideal move T f x|≤T*(1/2:ℝ)^r := by
  letI : NeZero M := ⟨hm.ne'⟩
  induction T generalizing x with
  | zero => simp [run,ideal,mean_const]
  | succ T ih =>
    let g := ideal move T f
    have gb := ideal_band hm move T f band
    let A (u : Fin r→Block M) := mean (fun tail : Tape M r T => f (run move r T (tick move r x u) tail))
    let B (u : Fin r→Block M) := g (tick move r x u)
    have eq : mean (fun u=>f (run move r (T+1) x u))=mean A := by rw [mean_head]; rfl
    have close : |mean A-mean B|≤T*(1/2:ℝ)^r := mean_close (fun u=>ih (tick move r x u))
    let expected := mean (fun ticket=>g (move x ticket))
    have good : expected∈Set.Icc (0:ℝ) 1 := mean_band (fun _=>gb _)
    have h := tick_mean hm move r g x
    change mean B=(1-miss M r)*expected+miss M r*g x at h
    have fact : mean B-expected=miss M r*(g x-expected) := by rw [h]; ring
    have unit : |g x-expected|≤1 := by
      have a : g x∈Set.Icc (0:ℝ) 1 := gb x
      rw [abs_sub_le_iff]; constructor <;> linarith only [a.1,a.2,good.1,good.2]
    have ⟨mlo,mhi⟩ := miss_band hm r
    have localErr : |mean B-expected|≤(1/2:ℝ)^r := by
      rw [fact,abs_mul,abs_of_nonneg mlo]
      exact (mul_le_of_le_one_right mlo unit).trans mhi
    rw [eq]
    change |mean A-expected|≤_
    have dist := abs_sub_le (mean A) (mean B) expected
    push_cast
    linarith

def retries (T k : ℕ) := bits (T+1)+k

theorem calibrated (T k : ℕ) : (T:ℝ)*(1/2:ℝ)^retries T k≤(1/2:ℝ)^k := by
  have room : (T:ℝ) ≤ 2^bits (T+1) := by exact_mod_cast (Nat.le_succ T).trans (FixedBathTickets.fits (T+1))
  have bound : (T:ℝ)*(1/2:ℝ)^bits (T+1)≤1 := by
    rw [one_div_pow,mul_one_div,div_le_one (by positivity)]
    exact room
  simpa only [retries,pow_add,←mul_assoc,one_mul] using mul_le_mul_of_nonneg_right bound (by positivity : 0≤(1/2:ℝ)^k)

/-- Reshape an ordinary flat stream of exactly T*r*bits(M) fair bits. -/
def flatEquiv (M r T : ℕ) : (Fin (T*(r*bits M))→Bool) ≃ Tape M r T where
  toFun f i j u := f (finProdFinEquiv (i,finProdFinEquiv (j,u)))
  invFun f z := let outer := finProdFinEquiv.symm z
                let inner := finProdFinEquiv.symm outer.2
                f outer.1 inner.1 inner.2
  left_inv f := by
    funext z
    obtain ⟨⟨i,w⟩,rfl⟩ := (finProdFinEquiv : Fin T × Fin (r*bits M) ≃ _).surjective z
    obtain ⟨⟨j,u⟩,rfl⟩ := (finProdFinEquiv : Fin r × Fin (bits M) ≃ _).surjective w
    simp
  right_inv f := by funext i j u; simp

def sample {M : ℕ} (move : X→Fin M→X) (T k : ℕ) (x : X) (u : Fin (T*(retries T k*bits M))→Bool) :=
  run move (retries T k) T x (flatEquiv M (retries T k) T u)

theorem sample_error {M : ℕ} (hm : 0<M) (move : X→Fin M→X) (T k : ℕ) (f : X→ℝ) (band : ∀x,f x∈Set.Icc (0:ℝ) 1) (x : X) :
    |mean (fun u=>f (sample move T k x u))-ideal move T f x|≤(1/2:ℝ)^k := by
  change |mean (fun u=>(fun tape=>f (run move (retries T k) T x tape)) (flatEquiv M (retries T k) T u))-_|≤_
  rw [mean_equiv (flatEquiv M (retries T k) T) (fun tape=>f (run move (retries T k) T x tape))]
  exact (run_error hm move _ _ _ band x).trans (calibrated T k)

end PhysicalPnp.WarmCoinSampler
