module

public import Proofs.Beal.VariableOrbitProjectWittFrob
public import Proofs.Beal.VariableOrbitRayTraceBranch
public import Proofs.Beal.VariableOrbitRayTame
import Mathlib.Tactic

/-! # Equivariance of the small embeddings for residue Frobenius -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectEmbeddings
noncomputable section
open NumberField VariableAwayFields VariableAmbient IsCyclotomicExtension.Rat
open VariableConductorGenerator (crt)
open VariableOrbitRayTraceBranch (small)
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable (h : Range p q)

def exponent (h : Range p q) : (ZMod (p*q))ˣ where
  val := (crt h).symm (q,1)
  inv := (crt h).symm ((q:ZMod p)⁻¹,1)
  val_inv := by
    have nz : (q:ZMod p) ≠ 0 := (ZMod.unitOfCoprime q
      ((Nat.coprime_primes hq.out hp.out).mpr h.ne)).ne_zero
    rw [←map_mul]
    simp [nz]
  inv_val := by
    have nz : (q:ZMod p) ≠ 0 := (ZMod.unitOfCoprime q
      ((Nat.coprime_primes hq.out hp.out).mpr h.ne)).ne_zero
    rw [←map_mul]
    simp [nz]

theorem spec : (((exponent h).val.val : ℕ) : ZMod p) = q ∧
    (((exponent h).val.val : ℕ) : ZMod q) = 1 := by
  have he : crt h (((exponent h).val.val : ℕ) : ZMod (p*q)) = ((q:ZMod p),1) := by
    rw [ZMod.natCast_zmod_val]
    exact (crt h).apply_symm_apply _
  rw [map_natCast] at he
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

def action : E ≃ₐ[ℚ] E := (galEquivZMod (p*q) E).symm (exponent h)

def ψ : E →+* E := (action E h).toRingEquiv.toRingHom

theorem raise : ψ E h (z E h) = z E h ^ q := by
  have hz := (z_primitive E h).pow_eq_one
  have e : z E h ^ (p*q) = 1 := by rw [pow_mul,hz,one_pow]
  change action E h _ = _
  rw [galEquivZMod_apply_of_pow_eq (p*q) E _ e,action,MulEquiv.apply_symm_apply]
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp (spec h).1) hz

theorem fix : ψ E h (xi E h) = xi E h := by
  have ht := (xi_primitive E h).pow_eq_one
  have e : xi E h ^ (p*q) = 1 := by rw [Nat.mul_comm,pow_mul,ht,one_pow]
  change action E h _ = _
  rw [galEquivZMod_apply_of_pow_eq (p*q) E _ e,action,MulEquiv.apply_symm_apply]
  have eq : (exponent h).val.val ≡ 1 [MOD q] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_one,(spec h).2]
  exact (pow_eq_pow_of_modEq eq ht).trans (pow_one _)

theorem commute (σ : E ≃ₐ[ℚ] E) (x : E) : ψ E h (σ x) = σ (ψ E h x) := by
  have eq : action E h * σ = σ * action E h := by
    apply (galEquivZMod (p*q) E).injective
    rw [map_mul,map_mul]
    exact mul_comm _ _
  exact DFunLike.congr_fun eq x

theorem sign (x : E) : ψ E h (j E h x) = j E h (ψ E h x) := commute E h (sigma E h) x

theorem tame {g : ℕ} (gen : IsPrimitiveRoot (g : ZMod q) (q-1)) (x : E) :
    ψ E h (VariableOrbitRayTame.gal h E gen x) =
      VariableOrbitRayTame.gal h E gen (ψ E h x) :=
  commute E h (VariableOrbitRayTame.gal h E gen) x

theorem period {d : ℕ} (ord : orderOf (q:ZMod p) = d) (x : E) :
    (ψ E h)^[d] x = x := by
  have pow (n : ℕ) : (ψ E h)^[n] (z E h) = z E h ^ (q^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_pow,raise,←pow_mul,pow_succ']
  have e : q^d ≡ 1 [MOD p] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,←ord,pow_orderOf_eq_one]
  have az : (ψ E h)^[d] (z E h) = z E h := by
    rw [pow,pow_eq_pow_of_modEq e (z_primitive E h).pow_eq_one,pow_one]
  have root := product_primitive E h (z_primitive E h) (xi_primitive E h)
  have eq : ((ψ E h)^d).toRatAlgHom = (RingHom.id E).toRatAlgHom := by
    apply (root.powerBasis ℚ).algHom_ext
    rw [root.powerBasis_gen ℚ]
    change (ψ E h ^ d) (z E h * xi E h) = z E h * xi E h
    rw [map_mul,RingHom.coe_pow,az,Function.iterate_fixed (fix E h) d]
  exact DFunLike.congr_fun eq x

variable {K : Type*} [Field K] [Finite K] [CharP K q] {w : K}

theorem semiconj (hw : IsPrimitiveRoot w p) (d : (ZMod p)ˣ) :
    Function.Semiconj (small E h hw d) (ψ E h)
      (VariableOrbitWittInclude.ext q (frobenius K q)) := by
  let a := (small E h hw d).comp (ψ E h)
  let b := (VariableOrbitWittInclude.ext q (frobenius K q)).comp (small E h hw d)
  have root := product_primitive E h (z_primitive E h) (xi_primitive E h)
  have eq : a.toRatAlgHom = b.toRatAlgHom := by
    apply (root.powerBasis ℚ).algHom_ext
    rw [root.powerBasis_gen ℚ]
    change a (z E h * xi E h) = b (z E h * xi E h)
    simp only [a,b,RingHom.comp_apply,map_mul,raise,fix,map_pow,small,
      VariableAwayAssembly.f_z,VariableAwayAssembly.f_xi,
      VariableOrbitWittInclude.teich,VariableOrbitWittInclude.root,frobenius_def]
    rw [Z,Z,VariableWitt.liftRoot_pow,map_pow]
  exact fun x => DFunLike.congr_fun eq x

#print axioms raise
#print axioms fix
#print axioms sign
#print axioms tame
#print axioms period
#print axioms semiconj

end
end Proofs.Beal.VariableOrbitProjectEmbeddings
