module

public import Proofs.Beal.VariableOrbitGaussTraceSum
public import Proofs.Beal.VariableOrbitGaussCarries
import Mathlib.Tactic

/-! # Frobenius transport and the inverse Teichmüller character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussOrbit
open VariableOrbitGaussTraceSum
noncomputable section
set_option maxHeartbeats 900000

variable {q : ℕ} [hq : Fact q.Prime] {M R : Type*} [Field M] [CommRing R]

def χ (l : M →* R) : MulChar M R := MulChar.ofUnitHom ((Units.map l)⁻¹)

theorem value (l : M →* R) (x : Mˣ) : χ l x = l (x:M)⁻¹ := by
  rw [χ,MulChar.ofUnitHom_coe,MonoidHom.inv_apply,←map_inv,Units.coe_map,
    Units.val_inv_eq_inv_val]

theorem faithful [Finite M] (l : M →* R) (r : R →+* M) (hr : ∀ x, r (l x)=x)
    (k : ℕ) (pos : 0<k) (lt : k<Nat.card M-1) : (χ l)^k≠1 := by
  classical
  let _ := Fintype.ofFinite M
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Mˣ)
  rw [Nat.card_units] at hx
  intro bad
  have e := congrArg (fun f : MulChar M R => r (f (x:M))) bad
  simp only [MulChar.pow_apply_coe,value,map_pow,hr,MulChar.one_apply_coe,map_one,
    inv_pow,inv_eq_one] at e
  have h := orderOf_dvd_of_pow_eq_one (show x^k=1 from Units.ext (by
    rw [Units.val_pow_eq_pow_val,Units.val_one,e]))
  rw [hx] at h
  exact Nat.not_dvd_of_pos_of_lt pos lt h

variable [Algebra (ZMod q) M] {ξ : R}

theorem trace [Finite M] (x : M) :
    Algebra.trace (ZMod q) M (x^q)=Algebra.trace (ZMod q) M x := by
  let f := algebraMap (ZMod q) M
  have : CharP M q := charP_of_injective_ringHom f.injective q
  apply f.injective
  conv_rhs => rw [←ZMod.pow_card (Algebra.trace (ZMod q) M x),map_pow]
  simp only [f,FiniteField.algebraMap_trace_eq_sum_pow,sum_pow_char,pow_right_comm _ q]

theorem stable [Fintype M] (a : MulChar M R) (hξ : ξ^q=1) (n : ℕ) :
    gaussSum (a^(q*n)) (ψ q M hξ) = gaussSum (a^n) (ψ q M hξ) := by
  classical
  have : CharP M q := charP_of_injective_ringHom (algebraMap (ZMod q) M).injective q
  have inj : Function.Injective (fun x : Mˣ => x^q) := by
    intro x y e
    apply Units.ext
    apply (frobenius M q).injective
    rw [frobenius_def,frobenius_def,←Units.val_pow_eq_pow_val,←Units.val_pow_eq_pow_val]
    exact congrArg Units.val e
  rw [←gauss,←gauss,VariableOrbitGaussTraceSum.sum,VariableOrbitGaussTraceSum.sum]
  refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp inj) _ _ fun x => ?_
  rw [MulChar.pow_apply_coe,MulChar.pow_apply_coe,Units.val_pow_eq_pow_val,
    map_pow,trace,pow_mul]

theorem divides [Finite M] [IsDomain R] (l : M →* R) (r : R →+* M) (hr : ∀ x, r (l x)=x)
    (hξ : ξ^q=1) {k : ℕ} (pos : 0<k) (lt : k<Nat.card M-1) :
    G q (fun x : Mˣ => l (x:M)⁻¹ ^ k) ξ ∣
      G q (fun x : Mˣ => l (x:M)⁻¹) ξ ^ (Nat.digits q k).sum := by
  let _ := Fintype.ofFinite M
  have h := VariableOrbitGaussCarries.reduce (χ l) (ψ q M hξ)
    (faithful l r hr) (stable (χ l) hξ) pos lt
  rw [←gauss,←gauss] at h
  simpa only [MulChar.pow_apply_coe,value] using h

#print axioms faithful
#print axioms stable
#print axioms divides
end
end Proofs.Beal.VariableOrbitGaussOrbit
