module

public import Proofs.Beal.VariableOrbitGaussTrace
import Mathlib.Tactic

/-! # A sharp upper bound over any integral lift of the residue field

Frobenius-fixed lifts of nonzero residues are unique. The Jacobi recursion
gives divisibility by the inverse-character sum raised to the digit sum.
Its first order bounds the largest possible uniformizer power.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussInduct
open Finset VariableOrbitGaussTraceSum
noncomputable section
set_option maxHeartbeats 950000

variable {q : ℕ} [hq : Fact q.Prime] {M R : Type*} [Field M] [Finite M]
    [CommRing R] [IsDomain R] {k : ℕ}

theorem unique (r : R →+* M) {a b : R} (ha : a^(Nat.card M)=a) (hb : b^(Nat.card M)=b)
    (e : r a=r b) : a=b := by
  by_contra ne
  let n := Nat.card M
  have ee := geom_sum₂_mul a b n
  rw [show a^n=a from ha,show b^n=b from hb] at ee
  have one := mul_right_cancel₀ (sub_ne_zero.mpr ne) (ee.trans (one_mul (a-b)).symm)
  have h := congrArg r one
  simp only [map_sum,map_mul,map_pow,e,map_one] at h
  have eq (j : ℕ) (hj : j ∈ range n) : r b^j * r b^(n-1-j)= r b^(n-1) := by
    rw [←pow_add, Nat.add_sub_of_le (by have := mem_range.mp hj; omega)]
  rw [sum_congr rfl eq,sum_const,card_range,nsmul_eq_mul] at h
  let _ := Fintype.ofFinite M
  have z : (n:M)=0 := by rw [show n=Nat.card M from rfl,Nat.card_eq_fintype_card,
    FiniteField.cast_card_eq_zero]
  exact zero_ne_one (by rwa [z,zero_mul] at h)

theorem lift_eq (l : M →* R) (r : R →+* M) (hr : ∀ x, r (l x)=x)
    {c : Mˣ → R} (fixed : ∀ x, (c x)^(Nat.card M)=c x)
    (res : ∀ x : Mˣ, r (c x) * (x:M)^k=1) (x : Mˣ) :
    c x=l (x:M)⁻¹ ^ k := by
  refine unique r (fixed x) ?_ ?_
  · let _ := Fintype.ofFinite M
    rw [pow_right_comm,← map_pow l,Nat.card_eq_fintype_card,FiniteField.pow_card]
  · rw [map_pow,hr,inv_pow,eq_inv_of_mul_eq_one_left (res x)]

variable [Algebra (ZMod q) M]

theorem upper (l : M →* R) (r : R →+* M) (hr : ∀ x, r (l x)=x)
    {ξ : R} (hξ : ξ^q=1) (nz : ξ≠1) (one : r ξ=1) {c : Mˣ → R}
    (fixed : ∀ x, (c x)^(Nat.card M)=c x)
    (res : ∀ x : Mˣ, r (c x) * (x:M)^k=1)
    (pos : 0<k) (lt : k<Nat.card M-1) :
    ¬ (ξ-1)^((Nat.digits q k).sum+1) ∣ G q c ξ := by
  have d := VariableOrbitGaussOrbit.divides l r hr hξ pos lt
  rw [show (fun x : Mˣ => l (x:M)⁻¹ ^ k)=c from (funext (lift_eq l r hr fixed res)).symm] at d
  obtain ⟨u,hu,e⟩ := VariableOrbitGaussTrace.first (q:=q) l r hr (by omega) one
  rw [e,mul_pow] at d
  intro div
  have b := div.trans d
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (sub_ne_zero.mpr nz))] at b
  have f := map_dvd r b
  rw [map_sub,one,map_one,sub_self,zero_dvd_iff,map_pow,hu] at f
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) f

#print axioms unique
#print axioms upper
end
end Proofs.Beal.VariableOrbitGaussInduct
