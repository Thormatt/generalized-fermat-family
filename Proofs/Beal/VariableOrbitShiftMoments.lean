module

public import Proofs.Beal.VariableOrbitShiftLocal
public import Proofs.Beal.VariableOrbitShiftDepth
public import Proofs.Beal.VariableNumerators
import all Proofs.Beal.VariableNumerators
import Mathlib.Tactic

/-! # Represent the two axis points on the disk and read their displacement -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftMoments
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCusp VariableCover
variable {R K L : Type*} [CommRing R] [Field K] [Field L] [CharZero L]
variable {q g m : ℕ} {x d : R} {S : R → R}
variable [Fact q.Prime] [CharP K q] [IsDomain R] [CharZero R]
    [IsAdicComplete (Ideal.span {(q:R)}) R]
    {π : R →+* K} {ι : R →+* L}
set_option maxHeartbeats 2400000

theorem coordinates (hg : 2*g+1=q) (pos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    (inj : Function.Injective ι) {δ v c s : R} (nd : π δ≠0)
    (depth : v^q=1-δ*(q:R)^(m+1)*c) (zero : π s=0)
    {A B A₀ B₀ : L} (curve : A^q=B^2-ι d) (ref : A₀^q=B₀^2-ι d)
    (a : A=ι (δ*v)) (a₀ : A₀=ι δ) (b₀ : B₀=(ι δ)^(g+1)/2)
    (b : B=B₀*(1-2*ι s)) :
    ∃ t t₀ r : R, t-t₀=(q:R)^m*r ∧
      (∀ j < g, π r*π t₀^(2*j)=π c*axisTarget g (π δ) (π x) j) ∧
      Represents q ι (RingHom.id L) x S t (some (A,B)) ∧
      Represents q ι (RingHom.id L) x S t₀ (some (A₀,B₀)) := by
  have two : IsUnit (2:R) := unit_of_residue surj ker (by rw [map_ofNat];exact residue_two_ne hg)
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp two
  let Y₀ := δ^(g+1)*u
  let Y := Y₀*(1-2*s)
  have y₀ : Y₀*2=(1:R)*δ^(g+1) := by
    dsimp [Y₀];rw [mul_assoc,mul_comm u,hu,mul_one,one_mul]
  have h₀ : B₀=ι Y₀ := by
    rw [b₀,div_eq_iff (by norm_num : (2:L)≠0),←map_ofNat ι 2,←map_mul,y₀,one_mul,map_pow]
  have h : B=ι Y := by simp only [b,h₀,Y,map_mul,map_sub,map_ofNat,map_one]
  have ry : π Y=π Y₀ := by simp only [Y,map_mul,map_sub,map_ofNat,map_one,zero,mul_zero,sub_zero,mul_one]
  obtain ⟨e,pt⟩ := unscaled (x:=x) (S:=S) inj (RingHom.id L) (e:=ι d) (A:=A) (B:=B)
    rfl (by rw [curve,sub_add_cancel]) a h
  obtain ⟨e₀,pt₀⟩ := unscaled (x:=x) (S:=S) inj (RingHom.id L) (e:=ι d) (A:=A₀) (B:=B₀)
    rfl (by rw [ref,sub_add_cancel]) a₀ h₀
  obtain ⟨t,t₀,r,diff,nt,n₀,xt,yt,xt₀,yt₀,mom⟩ :=
    VariableOrbitShiftLocal.parameter hg pos surj ker hd hs hr nd (one_pow _) y₀ ry e e₀ depth
  exact ⟨t,t₀,r,diff,by simpa only [map_one,one_mul] using mom,pt t nt xt yt,pt₀ t₀ n₀ xt₀ yt₀⟩

#print axioms coordinates

end
end Proofs.Beal.VariableOrbitShiftMoments
