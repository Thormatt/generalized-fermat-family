module

public import Proofs.Beal.VariableOrbitRankDigit
public import Proofs.Beal.VariableProbe
public import Proofs.Beal.VariableSplitLocal
public import Proofs.Beal.VariableSplitDigit
public import Proofs.Beal.VariableSplitTorsion
import Mathlib.Tactic

/-! # Signed readings modulo the branch generator

A relation on selected classes suffices. If two power classes differ
by a power of the branch value, their pushed readings agree. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankReads
noncomputable section

open VariableOrbitRankDigit VariableCusp VariableCover VariableCharacter
variable {R L k : Type*} [CommRing R] [Field L] [Field k]
    {q : ℕ} [Fact q.Prime] [CharP L q] {π : R →+* L} {ι : R →+* k}

theorem generator [CharZero k] [Fact (Odd q)] {x d : R} [IsDedekindDomain (Cover q (ι d))]
    (D : VariableSplitLocal.Disk q π x d) (hι : Function.Injective ι) :
    Reads q π ι (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι)
      (VariableSplitStable.generator q (ι D.β) (D.beta_square ι))) (2*shift q (π D.E)) := by
  obtain ⟨z,hz,e⟩ := VariableSplitTorsion.signed_generator (q:=q) (D.beta_square ι) (D.beta_ne hι)
  obtain ⟨g,hg⟩ := (Fact.out : Odd q)
  rw [e]
  exact VariableSplitDigit.reads π hg.symm D.digit z hz

variable {C : Type*} [CommGroup C] {K : Type*} [Field K]

/-- The projection to C can kill any subgroup of the branch line. -/
def Records (q : ℕ) [Fact q.Prime] [CharP L q] (π : R →+* L) (ι : R →+* k)
    (η : PowerClasses q k →* C) (i : K →+* L) (s : L) (a : C) (v : K) : Prop :=
  ∃ U y, η U = a ∧ Reads q π ι U y ∧ push q s y = 2*i v

variable {η : PowerClasses q k →* C} {i : K →+* L} {s : L}
    {a b : C} {v w : K}

theorem Records.mul (h : Records q π ι η i s a v) (g : Records q π ι η i s b w) :
    Records q π ι η i s (a*b) (v+w) := by
  obtain ⟨U,y,rfl,r,hy⟩ := h
  obtain ⟨V,z,rfl,t,hz⟩ := g
  exact ⟨U*V,y+z,map_mul ..,r.mul t,by rw [map_add,hy,hz,map_add,mul_add]⟩

theorem Records.div (h : Records q π ι η i s a v) (g : Records q π ι η i s b w) :
    Records q π ι η i s (a/b) (v-w) := by
  obtain ⟨U,y,rfl,r,hy⟩ := h
  obtain ⟨V,z,rfl,t,hz⟩ := g
  exact ⟨U/V,y-z,map_div ..,r.div t,by rw [map_sub,hy,hz,map_sub,mul_sub]⟩

theorem Records.pow (h : Records q π ι η i s a v) (n : ℕ) :
    Records q π ι η i s (a^n) (n • v) := by
  obtain ⟨U,y,rfl,r,hy⟩ := h
  exact ⟨U^n,n • y,map_pow ..,r.pow n,by
    rw [map_nsmul,hy,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,mul_left_comm]⟩

theorem Records.product {I : Type*} (S : Finset I) {c : I → C} {z : I → K}
    (h : ∀ j ∈ S, Records q π ι η i s (c j) (z j)) :
    Records q π ι η i s (∏ j ∈ S, c j) (∑ j ∈ S, z j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact ⟨1,0,map_one _,Reads.one,by rw [map_zero,map_zero,mul_zero]⟩
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Records.unique {T : PowerClasses q k}
    (two : (2:L) ≠ 0) (ht : Reads q π ι T (2*s))
    (ker : ∀ U, η U=1 → ∃ n : ℤ, U=T^n)
    (det : ∀ y, Reads q π ι 1 y → y=0)
    (h : Records q π ι η i s a v) (g : Records q π ι η i s a w) : v=w := by
  obtain ⟨U,y,e,r,hp⟩ := h.div g
  obtain ⟨n,rfl⟩ := ker U (e.trans (div_self' a))
  have z := r.div (ht.zpow n)
  rw [div_self'] at z
  rw [sub_eq_zero.mp (det _ z),map_zsmul,branch,zsmul_zero] at hp
  rw [map_sub] at hp
  exact i.injective (sub_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_left two))

#print axioms generator
#print axioms Records.mul
#print axioms Records.div
#print axioms Records.pow
#print axioms Records.product
#print axioms Records.unique

end
end Proofs.Beal.VariableOrbitRankReads
