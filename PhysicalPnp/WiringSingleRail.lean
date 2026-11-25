import PhysicalPnp.WiringRectangularMinor
import PhysicalPnp.SharingCircleSize
import Mathlib.Data.Matrix.Notation

/-! Replace any public rail by a single prescribed cyclic successor.
Seven consecutive stations encode each old data site. Three internal
rows pin the first site to zero independently of the incoming rail edge.
Only the copy destinations vary with the old rail and copy permutation. -/
namespace PhysicalPnp.WiringSingleRail

open SharingCircle (Order rot Reduced)

abbrev Lane := Fin 7
def port (i : Fin n) (l : Lane) : Fin (n*7) := finProdFinEquiv (i,l)
def parts (s : Fin (n*7)) : Fin n × Lane := finProdFinEquiv.symm s
@[simp] theorem parts_port (i : Fin n) (l : Lane) : parts (port i l)=(i,l) := finProdFinEquiv.symm_apply_apply _

private def lanes : Order 7 where
  toFun := ![3,0,1,6,2,5,4]
  invFun := ![1,2,4,0,6,5,3]
  left_inv := by decide
  right_inv := by decide

private def route (e p : Order n) (l : Lane) : Order n :=
  if l=6 then e.symm else if l=4 then e else if l=5 then p else Equiv.refl _

def copies (e p : Order n) : Order (n*7) :=
  finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr lanes).trans
    ((Equiv.prodCongrLeft (route e p)).trans finProdFinEquiv))

private theorem destination (e p : Order n) (i : Fin n) (l : Lane) :
    copies e p (port i l)=port (route e p (lanes l) i) (lanes l) := by simp [copies,port]

private theorem inside (i : Fin n) (a b : Lane) (h : a.val+1=b.val) :
    rot (n*7) (port i a)=port i b := WiringIncidence.east rfl i a b h

private theorem cross (i : Fin n) : rot (n*7) (port i 6)=port (rot n i) 0 := by
  have step (k : ℕ) (s : Fin k) : (rot k s).val=(s.val+1)%k := by
    simpa [WiringRectangular.stride] using WiringRectangular.stride_val k 1 s
  apply Fin.ext
  change (rot (n*7) (port i 6)).val=0+7*(rot n i).val
  rw [step,step,show (port i 6).val+1=7*(i.val+1) by change 6+7*i.val+1=_;omega,
    Nat.mul_comm n 7,Nat.mul_mod_mul_left,zero_add]

private theorem neighbor (i : Fin n) (l : Lane) :
    rot (n*7) (port i l)=port (if l=6 then rot n i else i) (rot 7 l) := by
  by_cases last : l=6
  · subst l
    exact cross i
  · rw [if_neg last]
    apply inside
    fin_cases l <;> first | decide | exact (last rfl).elim

private def setting (x : Fin n → Bool) (e : Order n) (i : Fin n) : Lane → Bool :=
  ![false,true,false,false,!(x i),x i,x (e i)]

def install (e : Order n) (x : Fin n → Bool) (s : Fin (n*7)) : Bool :=
  setting x e (parts s).1 (parts s).2

@[simp] private theorem at_port (e : Order n) (x : Fin n → Bool) (i : Fin n) (l : Lane) :
    install e x (port i l)=setting x e i l := by simp [install]

private theorem complement (b : Bool) : (!b).toNat+b.toNat=1 := by cases b <;> rfl

theorem install_correct (e p : Order n) (x : Fin n → Bool) (h : Reduced e p x) :
    Reduced (rot _) (copies e p) (install e x) := by
  intro s
  obtain ⟨⟨i,l⟩,rfl⟩ := (finProdFinEquiv (m:=n) (n:=7)).surjective s
  change (install e x (port i l)).toNat+(install e x (rot _ (port i l))).toNat+
    (install e x (copies e p (port i l))).toNat=1
  rw [neighbor,destination,at_port,at_port,at_port]
  fin_cases l
  · rfl
  · rfl
  · rfl
  · change 0+(!(x i)).toNat+(x (e (e.symm i))).toNat=1
    simpa using complement (x i)
  · change (!(x i)).toNat+(x i).toNat+0=1
    simpa using complement (x i)
  · exact h i
  · change (x (e i)).toNat+0+(!(x (e i))).toNat=1
    simpa [Nat.add_comm] using complement (x (e i))

def extract (z : Fin (n*7) → Bool) (i : Fin n) : Bool := z (port i 5)

/-- Internal rows pin the first four lanes and copy the old neighbor into
the last lane. These pins use only rows internal to their own block. -/
theorem block_values (e p : Order n) (z : Fin (n*7) → Bool)
    (ok : Reduced (rot _) (copies e p) z) (i : Fin n) :
    z (port i 0)=false ∧ z (port i 1)=true ∧ z (port i 2)=false ∧ z (port i 3)=false ∧
      z (port i 4)=!(extract z i) ∧ z (port (e.symm i) 6)=extract z i := by
  have fixed (a b : Lane) (adj : a.val+1=b.val) :
      (z (port i a)).toNat+(z (port i b)).toNat+(z (port (route e p (lanes a) i) (lanes a))).toNat=1 := by
    simpa only [inside i a b adj,destination] using ok (port i a)
  have h0 : (z (port i 0)).toNat+(z (port i 1)).toNat+(z (port i 3)).toNat=1 := fixed 0 1 rfl
  have h1 : (z (port i 1)).toNat+(z (port i 2)).toNat+(z (port i 0)).toNat=1 := fixed 1 2 rfl
  have h2 : (z (port i 2)).toNat+(z (port i 3)).toNat+(z (port i 1)).toNat=1 := fixed 2 3 rfl
  have h3 : (z (port i 3)).toNat+(z (port i 4)).toNat+(z (port (e.symm i) 6)).toNat=1 := fixed 3 4 rfl
  have h4 : (z (port i 4)).toNat+(z (port i 5)).toNat+(z (port i 2)).toNat=1 := fixed 4 5 rfl
  have bit_eq (a b : Bool) (eq : a.toNat=b.toNat) : a=b := by cases a <;> cases b <;> simp_all
  dsimp only [extract]
  refine ⟨bit_eq _ _ ?_,bit_eq _ _ ?_,bit_eq _ _ ?_,bit_eq _ _ ?_,bit_eq _ _ ?_,bit_eq _ _ ?_⟩
  all_goals have both := complement (z (port i 5))
  all_goals try simp only [Bool.toNat_false,Bool.toNat_true]
  all_goals omega

theorem extract_correct (e p : Order n) (z : Fin (n*7) → Bool) (ok : Reduced (rot _) (copies e p) z) :
    Reduced e p (extract z) := by
  intro i
  have row := ok (port i 5)
  rw [inside i 5 6 rfl,destination] at row
  have next := (block_values e p z ok (e i)).2.2.2.2.2
  rw [Equiv.symm_apply_apply] at next
  change (extract z i).toNat+(z (port i 6)).toNat+(extract z (p i)).toNat=1 at row
  rwa [next] at row

theorem file_iff (e p : Order n) :
    HistoryCNF.BinarySAT (SharingCircle.word (rot _) (copies e p)) ↔ HistoryCNF.BinarySAT (SharingCircle.word e p) := by
  rw [SharingCircle.word_iff,SharingCircle.word_iff]
  exact ⟨fun ⟨z,h⟩ => ⟨_,extract_correct e p z h⟩,fun ⟨x,h⟩ => ⟨_,install_correct e p x h⟩⟩

end PhysicalPnp.WiringSingleRail
