module

public import Proofs.Beal.VariableOrbitSafeHalf
public import Proofs.Beal.VariableOrbitRayFourier
import Mathlib.Tactic

/-! # Symmetric sums for an autocorrelation difference

An integer parameter runs through both endpoints 0 and p. Both terms
of the difference vanish there, so reflection has no correction terms.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeDouble
open Finset VariableOrbitProgressionConvolution VariableOrbitSafeHalf
noncomputable section
set_option maxHeartbeats 1600000

variable {p q k : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {f : R p q} {F : ZMod q → ZMod q}
local notation "U" => (ZMod p)ˣ

structure Model (f : R p q) (F : ZMod q → ZMod q) : Prop where
  row (x : U) : f.coeff x = F (x:ZMod p).val
  pair (x y : U) : f.coeff (-x)*f.coeff (-y)=f.coeff x*f.coeff y

section
open MonoidAlgebra

theorem model (row : ∀ x : U, f.coeff x = F (x:ZMod p).val)
    (par : z p q*f=f ∨ z p q*f= -f) : Model f F := by
  refine ⟨row,fun x y => ?_⟩
  have a (i : U) : f.coeff (-i)=(z p q*f).coeff i := by
    rw [z,coeff_single_mul_apply,inv_neg,inv_one,neg_one_mul,one_mul]
  rw [a x,a y]
  rcases par with e|e
  · rw [e]
  · simp only [e,coeff_neg,Finsupp.neg_apply,neg_mul_neg]

end

def delta (F : ZMod q → ZMod q) (k x : ZMod p) : ZMod q :=
  F x.val * (F (k*x).val - F x.val)

theorem delta_zero (F : ZMod q → ZMod q) (k : ZMod p) : delta F k 0=0 := by
  simp [delta]

variable (m : Model f F)
include m

theorem point (d i : U) :
    delta F (d:ZMod p) (i:ZMod p) =
      f.coeff i * f.coeff (d*i) - f.coeff i * f.coeff i := by
  simp only [m.row,delta,Units.val_mul,mul_sub]

theorem reflect (d : U) (x : ZMod p) :
    delta F (d:ZMod p) (-x) = delta F (d:ZMod p) x := by
  by_cases nx : x=0
  · rw [nx,neg_zero]
  let i := Units.mk0 x nx
  change delta F (d:ZMod p) ((-i:U):ZMod p) = delta F (d:ZMod p) (i:ZMod p)
  rw [point m,point m,mul_neg,m.pair,m.pair]

theorem total (d : U) :
    auto f d - auto f 1 =
      ∑ j ∈ range (p+1), delta F (d:ZMod p) (j:ZMod p) := by
  rw [sum_range_succ,ZMod.natCast_self,delta_zero,add_zero]
  have e : (∑ x : ZMod p, delta F (d:ZMod p) x) =
      ∑ j ∈ range p, delta F (d:ZMod p) (j:ZMod p) := by
    simpa only [ZMod.natCast_zmod_val] using
      (VariableOrbitRayFourier.to_range (p:=p) (fun j => delta F (d:ZMod p) (j:ZMod p)))
  rw [←e,auto,auto,←sum_sub_distrib]
  apply Fintype.sum_of_injective (fun i : U => (i:ZMod p)) Units.val_injective
  · intro x bad
    have z : x = 0 := by
      by_contra nz
      exact bad ⟨Units.mk0 x nz,rfl⟩
    rw [z,delta_zero]
  intro i
  rw [point m,one_mul]

theorem mass (z : F 0=0) (np : F (p:ZMod q)=0) :
    auto f 1 = ∑ j ∈ range (p+1), F (j:ZMod q)^2 := by
  rw [sum_range_succ,np,zero_pow (by decide : 2≠0),add_zero,
    ←VariableOrbitRayFourier.to_range (p:=p) (fun j => F (j:ZMod q)^2),auto]
  apply Fintype.sum_of_injective (fun i : U => (i:ZMod p)) Units.val_injective
  · intro x bad
    have h : x = 0 := by
      by_contra nz
      exact bad ⟨Units.mk0 x nz,rfl⟩
    rw [h,ZMod.val_zero,Nat.cast_zero,z,zero_pow (by decide : 2≠0)]
  intro i
  rw [one_mul,m.row,pow_two]

omit m in
theorem block {A : Type*} [AddCommMonoid A] (f : ℕ → A) (h M : ℕ) :
    (∑ i ∈ range (h*M), f i) = ∑ b ∈ range h, ∑ a ∈ range M, f (b*M+a) := by
  induction h with
  | zero => simp
  | succ h ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ (n:=h)]

theorem twice {N : ℕ} (e : p+1=2*N) (d : U) (hd : (d:ZMod p)=2) :
    auto f d - auto f 1 =
      2*∑ a ∈ range N, F (a:ZMod q) * (F (2*a) - F a) := by
  let a := fun j : ℕ => delta F (d:ZMod p) (j:ZMod p)
  have symm : (∑ j ∈ range N, a (N+j)) = ∑ j ∈ range N, a j := by
    rw [←sum_range_reflect a N]
    apply sum_congr rfl
    intro j hj
    have lt := mem_range.mp hj
    have b : ((N+j:ℕ):ZMod p)= -((N-1-j:ℕ):ZMod p) := by
      rw [←add_eq_zero_iff_eq_neg,←Nat.cast_add,show N+j+(N-1-j)=p by omega,
        ZMod.natCast_self]
    simp only [a,b,reflect m]
  rw [total m]
  change (∑ j ∈ range (p+1), a j)=_
  rw [e,two_mul,sum_range_add,symm,←two_mul]
  apply congrArg (2*·)
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  change delta F (d:ZMod p) (j:ZMod p)=_
  rw [hd,delta,←Nat.cast_two,←Nat.cast_mul,ZMod.val_natCast_of_lt (by omega : j<p),
    ZMod.val_natCast_of_lt (by omega : 2*j<p),Nat.cast_mul,Nat.cast_two]

#print axioms total
#print axioms mass
#print axioms twice

end
end Proofs.Beal.VariableOrbitSafeDouble
