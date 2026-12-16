module

public import Proofs.Beal.VariableOrbitJacobiSupport
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # The reduction of the primitive root lies in the prime field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiSplit
open NumberField IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

section
variable {k F : Type*} [Field k] [Field F] {a b : ℤ}

theorem linear (ι : k →+* F) {x : F} (cop : IsCoprime a b)
    (eq : (a:F)+b*x=0) : ι (-(a:k)/b)=x := by
  have nb : (b:F)≠0 := by
    intro z
    have c : IsCoprime (a:F) (b:F) := cop.map (Int.castRingHom F)
    rw [z,zero_mul,add_zero] at eq
    rw [z,eq] at c
    exact c.isUnit_of_dvd dvd_rfl |>.ne_zero rfl
  rw [map_div₀,map_neg,map_intCast,map_intCast]
  exact (div_eq_iff nb).mpr (by linear_combination -eq)

end

variable {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)

omit [NumberField K] in
theorem primitive {F : Type*} [Field F] (red : 𝓞 K →+* F) (away : (p:F)≠0) :
    IsPrimitiveRoot (red hz.toInteger) p := by
  have h : IsPrimitiveRoot hz.toInteger p :=
    (show IsPrimitiveRoot (algebraMap (𝓞 K) K hz.toInteger) p from hz).of_map_of_injective
      RingOfIntegers.coe_injective
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime
  · rw [←map_pow,h.pow_eq_one,map_one]
  · intro e
    have zero := congrArg red (h.geom_sum_eq_zero hp.out.one_lt)
    simp only [map_sum,map_pow,map_zero,e,one_pow,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one] at zero
    exact away zero

attribute [local instance] Ideal.Quotient.field in
theorem root {a b : ℤ} (cop : IsCoprime a b) (P : HeightOneSpectrum (𝓞 K))
    (away : (p:𝓞 K) ∉ P.asIdeal)
    (hit : (a:𝓞 K)+b*hz.toInteger ∈ P.asIdeal ∨ (b:𝓞 K)+a*hz.toInteger ∈ P.asIdeal) :
    ∃ (l : ℕ) (_ : Fact l.Prime) (u : ZMod l) (ι : ZMod l →+* (𝓞 K ⧸ P.asIdeal)),
      IsPrimitiveRoot u p ∧ ι u=Ideal.Quotient.mk P.asIdeal hz.toInteger := by
  let L := 𝓞 K ⧸ P.asIdeal
  let red : 𝓞 K →+* L := Ideal.Quotient.mk _
  let _ := Fintype.ofFinite L
  obtain ⟨l,hl,_,prime,_⟩ := FiniteField.card' L
  let _ : Fact l.Prime := ⟨prime⟩
  let ι : ZMod l →+* L := ZMod.castHom (dvd_refl l) L
  have e : ∃ u : ZMod l, ι u=red hz.toInteger := by
    rcases hit with h|h
    · have g : red ((a:𝓞 K)+b*hz.toInteger)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [map_add,map_mul,map_intCast,map_intCast] at g
      exact ⟨_,linear ι cop g⟩
    · have g : red ((b:𝓞 K)+a*hz.toInteger)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [map_add,map_mul,map_intCast,map_intCast] at g
      exact ⟨_,linear ι cop.symm g⟩
  obtain ⟨u,e⟩ := e
  refine ⟨l,inferInstance,u,ι,?_,e⟩
  apply IsPrimitiveRoot.of_map_of_injective (f:=ι) _ ι.injective
  rw [e]
  apply primitive hz red
  rw [←map_natCast red p]
  exact fun z => away (Ideal.Quotient.eq_zero_iff_mem.mp z)

#print axioms linear
#print axioms primitive
#print axioms root
end
end Proofs.Beal.VariableOrbitJacobiSplit
