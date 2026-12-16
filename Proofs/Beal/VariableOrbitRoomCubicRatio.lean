module

public import Proofs.Beal.VariableOrbitRoomCubicFraction
public import Proofs.Beal.VariableOrbitRankInfinityConjugate
import Mathlib.Tactic

/-! # Rational normal form for the two qth powers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicRatio
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankProduct (δ Y Z R r invert)
open VariableOrbitRankInfinityDistinct (Labels)
open VariableOrbitRankCross (cross)
open VariableOrbitRoomCubicFraction (frac)
variable {K L : Type*} [Field K] [Field L] {p q : ℕ} [hp : Fact p.Prime]
    {D N S e C x j k l v : K}

theorem send (φ : K →+* L) (C e G U H J : K) :
    φ (frac C e G U H J) = frac (φ C) (φ e) (φ G) (φ U) (φ H) (φ J) := by
  simp only [frac,map_mul,map_sub,map_add,map_one,map_ofNat,map_div₀,map_pow]

theorem normalized (nd : D≠0) (div : S=e*N) :
    S*Y D S (x^2)*(R x j-R x k)/Z D S x l =
      e*(N/D*(R x j-R x k))*((1+e*(N/D*r (x^2)))/
        ((1+e*(N/D*r (x*l)))*(1+e*(N/D*r (x/l))))) := by
  have aux (z : K) : 1+e*(N/D*r z)=Y D S z/D := by rw [Y,div];field_simp
  rw [aux,aux,aux]
  simp only [div]
  rw [Z,div_mul_div_comm,div_div_div_comm]
  field_simp

theorem formula (big : 2<p) (two : (2:K)≠0) (nd : D≠0) (div : S=e*N)
    (z : Labels p x j k l) (cc : C=cross (δ x) (δ j) (δ k) (δ l))
    (nz : Z D S x l≠0) (pow : v^q=Z D S x j*Z D S x k/(Z D S x l)^2) :
    v^q=frac C e (N/D*(R x j-R x k)) (N/D*r (x^2)) (N/D*r (x*l)) (N/D*r (x/l)) := by
  have nx := z.xx.ne_zero hp.out.ne_zero
  have nj := z.jj.ne_zero hp.out.ne_zero
  have nk := z.kk.ne_zero hp.out.ne_zero
  have sq := VariableOrbitRankInfinityLift.square big z.xx
  have linear := VariableOrbitRankProduct.interpolate D S x j k l nx nj nk
    (z.ll.ne_zero hp.out.ne_zero) z.ja z.ka z.la z.jk sq two
  rw [←cc] at linear
  rw [pow,VariableOrbitRankInfinityLinear.product linear nz,
    VariableOrbitRankInfinityLinear.difference D S nx nj nk z.ja z.ka sq,normalized nd div]
  unfold frac VariableOrbitRankInfinityLinear.step
  ring

theorem opposite (big : 2<p) (two : (2:K)≠0) (nd : D≠0) (div : S=e*N)
    (z : Labels p x j k l) (cc : C=cross (δ x) (δ j) (δ k) (δ l))
    (nz : Z D S x⁻¹ l⁻¹≠0)
    (pow : v^q=Z D S x⁻¹ j⁻¹*Z D S x⁻¹ k⁻¹/(Z D S x⁻¹ l⁻¹)^2) :
    v^q=frac C e (-(N/D*(R x j-R x k))) (-(N/D*r (x^2))) (-(N/D*r (x*l))) (-(N/D*r (x/l))) := by
  have nx := z.xx.ne_zero hp.out.ne_zero
  have nl := z.ll.ne_zero hp.out.ne_zero
  have aux (y : K) (ny : y≠0) : R x⁻¹ y⁻¹ = -R x y := by
    rw [R,R,← mul_inv,inv_div_inv,← inv_div,
      invert _ (mul_ne_zero nx ny),invert _ (div_ne_zero nx ny),neg_add]
  rw [formula big two nd div (VariableOrbitRankInfinityTangent.mirrored z)
    (by simpa only [VariableOrbitRankInfinitySign.delta_inv] using cc : C=_) nz pow,
    aux _ (z.jj.ne_zero hp.out.ne_zero),aux _ (z.kk.ne_zero hp.out.ne_zero),
    inv_pow,←mul_inv,inv_div_inv,show l/x=(x/l)⁻¹ by rw [inv_div],invert _ (pow_ne_zero 2 nx),
    invert _ (mul_ne_zero nx nl),invert _ (div_ne_zero nx nl)]
  congr 1 <;> ring

#print axioms formula
#print axioms opposite

end
end Proofs.Beal.VariableOrbitRoomCubicRatio
