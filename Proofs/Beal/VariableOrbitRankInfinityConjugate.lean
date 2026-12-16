module

public import Proofs.Beal.VariableOrbitRankInfinityDisk
public import Proofs.Beal.VariableOrbitRankInfinityTangent
import all Proofs.Beal.VariableRealFactor
import Mathlib.Tactic

/-! # Complex conjugation on all infinity point coordinates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitRankInfinitySign (map_beta map_ref map_scale delta_inv)
open VariableOrbitRankInfinityPoint (ordinate scale ref)
open VariableOrbitRankInfinityDistinct (Labels)
open VariableOrbitRankProduct (Z Y r δ)
open VariableOrbitRankCross (cross)
variable {p q g : ℕ} [hp : Fact p.Prime]
  {B : Type*} [Field B] [NumberField B] [IsCMField B]
  {x j k l u F : B} {a b : ℤ}
local notation "c" => IsCMField.complexConj B
local notation "D₀" => ((a:B)-b)
local notation "S₀" => ((a:B)+b)

include hp in
theorem paired (hx : IsPrimitiveRoot x p) (hj : IsPrimitiveRoot j p) :
    c (Z D₀ S₀ x j) = Z D₀ S₀ x⁻¹ j⁻¹ := by
  simp only [Z,Y,r,map_mul,map_div₀,map_add,map_sub,map_intCast,map_one,
    VariableRealFactor.conj_root hx,VariableRealFactor.conj_root hj]

theorem values (z : Labels p x j k l) (cc : F=cross (δ x) (δ j) (δ k) (δ l))
    (nz : Z D₀ S₀ x l≠0) (pow : u^q=Z D₀ S₀ x j*Z D₀ S₀ x k/(Z D₀ S₀ x l)^2) (g : ℕ) :
    Z D₀ S₀ x⁻¹ l⁻¹≠0 ∧
    (c u)^q=Z D₀ S₀ x⁻¹ j⁻¹*Z D₀ S₀ x⁻¹ k⁻¹/(Z D₀ S₀ x⁻¹ l⁻¹)^2 ∧
    c (scale F*u)=scale F*c u ∧ c (scale F)=scale F ∧ c (ref g F)=ref g F ∧
    c (ordinate g F (Z D₀ S₀ x j) (Z D₀ S₀ x l))=
      ordinate g F (Z D₀ S₀ x⁻¹ j⁻¹) (Z D₀ S₀ x⁻¹ l⁻¹) := by
  have cf : c F=F := by
    rw [cc]
    simp only [cross,map_div₀,map_mul,map_sub,VariableOrbitRankInfinitySign.map_delta,
      VariableRealFactor.conj_root z.xx,VariableRealFactor.conj_root z.jj,
      VariableRealFactor.conj_root z.kk,VariableRealFactor.conj_root z.ll,delta_inv]
  have cs : c (scale F)=scale F := by rw [map_scale,cf]
  refine ⟨?_,?_,by rw [map_mul,cs],cs,by rw [map_ref,cf],?_⟩
  · rw [←paired z.xx z.ll]
    exact (map_ne_zero c).mpr nz
  · rw [←map_pow,pow,map_div₀,map_pow,map_mul,paired z.xx z.jj,paired z.xx z.kk,paired z.xx z.ll]
  simp only [ordinate,VariableOrbitRankInfinityPoint.ratio,map_mul,map_sub,map_div₀,map_beta,
    cf,paired z.xx z.jj,paired z.xx z.ll,map_one,map_ofNat]

#print axioms paired
#print axioms values

end
end Proofs.Beal.VariableOrbitRankInfinityConjugate
