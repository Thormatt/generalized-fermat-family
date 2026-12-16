module

public import Proofs.Beal.VariableOrbitRayTame
import Mathlib.Tactic

/-! # Complex conjugation is the branch sign times the tame half turn -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayEvenConjugate
open NumberField VariableAwayFields
open VariableOrbitRayTame (gal)
noncomputable section
set_option maxHeartbeats 1200000

variable {q g : ℕ} [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (gen : IsPrimitiveRoot (g:ZMod q) (q-1))

include gen in
theorem half : (g:ZMod q)^((q-1)/2) = -1 := by
  obtain ⟨n,hn⟩ := ho.out
  have large := hq.out.one_lt
  have sqr : ((g:ZMod q)^((q-1)/2))^2 = 1 := by
    rw [←pow_mul,show (q-1)/2*2=q-1 by omega,gen.pow_eq_one]
  exact (sq_eq_one_iff.mp sqr).resolve_left (fun e =>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (gen.dvd_of_pow_eq_one _ e))

include gen in
theorem even {l : ℕ} (hl : Even l) : (g^l)^((q-1)/2) ≡ 1 [MOD q] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_one,
    pow_right_comm,half gen,hl.neg_one_pow]

variable {p : ℕ} [Fact p.Prime] (E : Type*) [Field E] [NumberField E]
    [IsCyclotomicExtension {p*q} ℚ E] (h : Range p q)
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)
local notation "θ" => j E h

variable [IsCMField E] in
theorem conjugation : σ₀^((q-1)/2) * θ = (IsCMField.complexConj E).toRingEquiv := by
  have comp (f g : E ≃+* E) (a : E) : (f*g) a = f (g a) := rfl
  let w := z E h
  let t := xi E h
  have hw := z_primitive E h
  have ht := xi_primitive E h
  have hwt := product_primitive E h hw ht
  have wc (n : ℕ) : (σ₀^n) w = w := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',comp,ih]
      exact VariableOrbitRayTame.fix h gen E hw.pow_eq_one
  have tc (n : ℕ) : (σ₀^n) t = t^(g^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',comp,ih,map_pow,
        show σ₀ t = t^g from VariableOrbitRayTame.raise h gen E ht.pow_eq_one,
        ←pow_mul,pow_succ']
  have rev : (σ₀^((q-1)/2)) t = t⁻¹ := by
    rw [tc]
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,ht.pow_eq_one_iff_dvd,←ZMod.natCast_eq_zero_iff,
      Nat.cast_add,Nat.cast_one,Nat.cast_pow,half gen,neg_add_cancel]
  have cc : IsCMField.complexConj E (w*t) = (w*t)⁻¹ := by
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [map_inv₀,IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [←map_pow,hwt.pow_eq_one,map_one])
      (NeZero.ne (p*q))
  have eq : (σ₀^((q-1)/2) * θ).toRingHom.toRatAlgHom =
      (IsCMField.complexConj E).toRingHom.toRatAlgHom := by
    apply (hwt.powerBasis ℚ).algHom_ext
    rw [hwt.powerBasis_gen ℚ]
    change (σ₀^((q-1)/2) * θ) (w*t) = IsCMField.complexConj E (w*t)
    rw [comp,map_mul,show θ w=w⁻¹ from j_z E h hw.pow_eq_one,
      show θ t=t from j_xi E h ht.pow_eq_one,map_mul,map_inv₀,wc,rev,cc,mul_inv]
  exact RingEquiv.ext fun x => DFunLike.congr_fun eq x

#print axioms even
#print axioms conjugation

end
end Proofs.Beal.VariableOrbitRayEvenConjugate
