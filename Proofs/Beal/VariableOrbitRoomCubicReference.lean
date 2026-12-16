module

public import Proofs.Beal.VariableOrbitRoomCubicCenter
public import Proofs.Beal.VariableNumerators
import all Proofs.Beal.VariableNumerators
import Mathlib.Tactic

/-! # A common integral reference on the cubic cusp disk -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicReference
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700

open VariableCusp
open VariableOrbitRoomCubicCenter (center center_pow center_ne)
variable {R K L : Type*} [CommRing R] [Field K] [Finite K] [Field L] [CharZero L]
    {q g : ℕ} [Fact q.Prime] [CharP K q]
    [IsAdicComplete (Ideal.span {(q:R)}) R]
    {π : R →+* K} {ι : R →+* L} {x d δ : R} {S : R → R}
    (hg : 2*g+1=q) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    (inj : Function.Injective ι) (nd : π δ≠0)
include hg surj ker hd hs hr inj nd

/-- It suffices to know the abscissa and the normalized ordinate modulo the maximal ideal. -/
theorem normalized {X s : R} {A B : L} (curve : A^q=B^2-ι d)
    (a : A=ι X) (b : B=(ι δ)^(g+1)/2*(1-2*ι s)) (zero : π s=0) :
    ∃ t : R, Represents q ι (RingHom.id L) x S t (some (A,B)) ∧
      (X-x)*t^2=1 ∧ π t=center q g (π δ) := by
  have two : IsUnit (2:R) := unit_of_residue surj ker (by rw [map_ofNat];exact residue_two_ne hg)
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp two
  let Y := (δ^(g+1)*u)*(1-2*s)
  have y₀ : (δ^(g+1)*u)*2=δ^(g+1) := by rw [mul_assoc,mul_comm u,hu,mul_one]
  have h₀ : (ι δ)^(g+1)/2=ι (δ^(g+1)*u) := by
    rw [div_eq_iff (by norm_num : (2:L)≠0),←map_ofNat ι 2,←map_mul,y₀,map_pow]
  have h : B=ι Y := by simp only [b,h₀,Y,map_mul,map_sub,map_ofNat,map_one]
  have ry : π Y*2=(π δ)^(g+1) := by
    rw [show π Y=π (δ^(g+1)*u) by simp only [Y,map_mul,map_sub,map_ofNat,map_one,
        zero,mul_zero,sub_zero,mul_one],←map_ofNat π 2,←map_mul,y₀,map_pow]
  have ny : π Y ≠ 0 := fun bad =>
    pow_ne_zero _ nd (ry.symm.trans (by rw [bad,zero_mul]))
  obtain ⟨e,pt⟩ := unscaled (x:=x) (S:=S) inj (RingHom.id L) (e:=ι d) (A:=A) (B:=B)
    rfl (by rw [curve,sub_add_cancel]) a h
  have point : ∃ t : R, t≠0 ∧ (X-x)*t^2=1 ∧ Y*t^q=S t ∧ π Y*(π t)^q=1 := by
    simpa only [one_pow,mul_one,one_mul] using inverse_parameter hg surj ker hd hs hr
      (A:=X) (U:=1) (by simpa only [one_pow,mul_one] using e) ny
  obtain ⟨t,nt,xt,yt,rt⟩ := point
  refine ⟨t,pt t nt xt yt,xt,(frobenius K q).injective ?_⟩
  rw [frobenius_def,frobenius_def,center_pow,eq_div_iff (pow_ne_zero _ nd),
    ←ry,←mul_assoc,mul_comm _ (π Y),rt,one_mul]

theorem reference {A₀ B₀ : L} (ref : A₀^q=B₀^2-ι d)
    (a₀ : A₀=ι δ) (b₀ : B₀=(ι δ)^(g+1)/2) :
    ∃ l h : R, (δ-x)*l^2=1 ∧ π l=center q g (π δ) ∧ 8*h=1 ∧
      Represents q ι (RingHom.id L) x S l (some (A₀,B₀)) := by
  obtain ⟨l,rep,eq,red⟩ := normalized hg surj ker hd hs hr inj nd ref a₀
    (s:=0) (by simp [b₀]) (map_zero π)
  have eight : IsUnit (8:R) := by
    apply unit_of_residue surj ker
    rw [map_ofNat,show (8:K)=2^3 by norm_num]
    exact pow_ne_zero _ (residue_two_ne hg)
  obtain ⟨h,ih⟩ := isUnit_iff_exists_inv.mp eight
  exact ⟨l,h,eq,red,ih,rep⟩

#print axioms normalized
#print axioms reference

end
end Proofs.Beal.VariableOrbitRoomCubicReference
