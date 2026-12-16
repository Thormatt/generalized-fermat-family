module

public import Proofs.Beal.VariableOrbitProjectOrder
import Mathlib.Tactic

/-! # Exact residue field of the Witt cyclotomic order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectResidue
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6000

open VariableWitt VariableAmbient VariableIntegral
variable (q : ℕ) [hq : Fact q.Prime] (L : Type*) [Field L] [Finite L] [CharP L q]
open VariableLocalMatrix (Truncated modulus scalar)

def constant : Truncated q L →+* L :=
  Ideal.Quotient.lift (modulus q L) PowerSeries.constantCoeff (by
    intro x hx
    exact PowerSeries.X_dvd_iff.mp ((dvd_pow_self _
      (Nat.sub_ne_zero_of_lt hq.out.one_lt)).trans (Ideal.mem_span_singleton.mp hx)))

def red : order q L →+* L := (constant q L).comp (reduce q L)

theorem red_coeff (a : W q L) :
    red q L (algebraMap (W q L) (order q L) a) = ρ q L a := by
  have h : reduce q L (algebraMap (W q L) (order q L) a) = scalar q (ρ q L a) :=
    (reduceHom q L).commutes a
  rw [red,RingHom.comp_apply,h]
  exact PowerSeries.constantCoeff_C (ρ q L a)

theorem red_z {F : Type*} [Field F] [Finite F] [CharP F q] (w : F) :
    red q F (zOrder q w) = w := red_coeff q F _

theorem red_xi : red q L (xiOrder q L) = 1 := by
  rw [red,RingHom.comp_apply,reduce_xi,map_add,map_one]
  change 1 + (PowerSeries.constantCoeff PowerSeries.X : L) = 1
  rw [PowerSeries.constantCoeff_X,add_zero]

theorem surj : Function.Surjective (red q L) := fun y => ⟨zOrder q y,red_z q y⟩

theorem approx (x : order q L) :
    ∃ a : W q L, 1-xiOrder q L ∣ x - algebraMap (W q L) (order q L) a := by
  obtain ⟨f,hf⟩ := (integralBasis q L).exists_eq_aeval' x
  refine ⟨f.eval 0,?_⟩
  have dv : Polynomial.X - Polynomial.C 0 ∣ f - Polynomial.C (f.eval 0) :=
    Polynomial.X_sub_C_dvd_sub_C_eval
  have h := map_dvd (Polynomial.aeval (integralBasis q L).gen) dv
  rw [map_zero,sub_zero,Polynomial.aeval_X,map_sub,Polynomial.aeval_C,←hf] at h
  have g : (integralBasis q L).gen = uniformizer q L := Algebra.adjoin.powerBasis'_gen _
  rw [g] at h
  simpa only [xiOrder, show 1 - (uniformizer q L + 1) = -(uniformizer q L) by abel, neg_dvd] using h

theorem ker (x : order q L) : red q L x = 0 ↔ 1-xiOrder q L ∣ x := by
  have z (y : order q L) (hy : 1-xiOrder q L ∣ y) : red q L y = 0 := by
    obtain ⟨b,rfl⟩ := hy
    rw [map_mul,map_sub,map_one,red_xi,sub_self,zero_mul]
  refine ⟨fun hx => ?_,z x⟩
  obtain ⟨a,dv⟩ := approx q L x
  have ha := z _ dv
  rw [map_sub,hx,red_coeff,zero_sub,neg_eq_zero] at ha
  have hd := map_dvd (algebraMap (W q L) (order q L)) ((kernel q L a).mp ha)
  rw [map_natCast] at hd
  have hq' := (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hq.out.one_lt)).trans
    (VariableOrbitProjectOrder.ramified q L)
  exact (dvd_sub_left (hq'.trans hd)).mp dv

#print axioms red_coeff
#print axioms red_z
#print axioms red_xi
#print axioms surj
#print axioms approx
#print axioms ker

end
end Proofs.Beal.VariableOrbitProjectResidue
