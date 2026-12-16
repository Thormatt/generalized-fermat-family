module

public import Proofs.Beal.VariableOrbitRoomFourier
public import Proofs.Beal.VariableOrbitRoomRoot
import Mathlib.Tactic

/-! # A single derivative of the entire twisted Jacobi product -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomWeighted
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitRoomJacobi (Table)
open VariableOrbitRoomInverse (W)
open VariableOrbitRoomRoot (twist index)
open VariableOrbitRoomFourier (moment fourier)
open VariableOrbitRoomDigit (Digit)
open VariableAwayFields (Range)
open scoped PowerSeries

variable {p q ℓ : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hl : Fact ℓ.Prime]
    (t : Table (p*q) q ℓ) {K : Type*} [Field K] [CharP K q]

def total (n : ℕ) (u : K) : K :=
  ∑ i : ZMod (p*q), (t.weight i:K) * (((index p q * i.val : ℕ):K)^(n+1) *
    moment t.coeff ℓ n (u^(index p q * i.val)))

include t in
theorem tame : (ℓ:K) ≠ 0 := by
  intro eq
  have d := (CharP.cast_eq_zero_iff K q ℓ).mp eq
  have e := (Nat.prime_dvd_prime_iff_eq hq.out hl.out).mp d
  exact t.tame ((ZMod.natCast_eq_zero_iff (p*q) ℓ).mpr (e ▸ dvd_mul_left q p))

omit [CharP K q] in
theorem primitive (h : Range p q) {u : K} (hu : IsPrimitiveRoot u p)
    (i : ZMod (p*q)) (nz : t.weight i ≠ 0) :
    IsPrimitiveRoot (u^(index p q*i.val)) p := by
  have inv := VariableOrbitRoomRoot.inverse h
  rw [Nat.mul_comm (p+q)] at inv
  have cp := Nat.coprime_of_mul_modEq_one (p+q) inv
  exact hu.pow_of_coprime _ ((cp.mul_left (t.cop i nz)).of_dvd_right (dvd_mul_right p q))

theorem factor (h : Range p q) {u : K} (hu : IsPrimitiveRoot u p)
    (i : ZMod (p*q)) (b n : ℕ) :
    Digit q n (VariableOrbitJacobi.J t.coeff ((W u b)^(index p q*i.val)) ^ t.weight i)
      ((b:K)^(n+1) * ((t.weight i:K) * (((index p q*i.val : ℕ):K)^(n+1) *
        moment t.coeff ℓ n (u^(index p q*i.val))))) := by
  by_cases nz : t.weight i = 0
  · simp only [nz,pow_zero,Nat.cast_zero,zero_mul,mul_zero]
    exact VariableOrbitRoomDigit.one q n
  have pr := primitive t h hu i nz
  have root := pr.pow_eq_one
  have ord : (u^(index p q*i.val))^(p*q) = 1 := by rw [pow_mul,root,one_pow]
  rw [VariableOrbitRoomEuler.power]
  have d := (fourier t ord (pr.ne_zero hp.out.ne_zero) (pr.ne_one hp.out.one_lt)
    (tame (K:=K) t) (dvd_mul_left q p) (b*(index p q*i.val)) n).pow (t.weight i)
  rw [Nat.cast_mul,mul_pow] at d
  convert d using 1
  ring

def atInt {R : Type*} [CommRing R] (u : R) (F : ℤ[X]) := aeval u F

theorem atInt_twist {R : Type*} [CommRing R] (x : R) :
    atInt x (twist p q t.F) =
      ∏ i, VariableOrbitJacobi.J t.coeff (x^(index p q*i.val)) ^ t.weight i := by
  rw [atInt,twist,aeval_comp,map_pow,aeval_X,Table.F,VariableOrbitRoomJacobi.eval]
  simp only [←pow_mul]

theorem digit (h : Range p q) {u : K} (hu : IsPrimitiveRoot u p) (b n : ℕ) :
    Digit q n (atInt (W u b) (twist p q t.F)) ((b:K)^(n+1) * total t n u) := by
  rw [atInt_twist,total,Finset.mul_sum]
  exact VariableOrbitRoomDigit.prod _ _ _ fun i _ => factor t h hu i b n

#print axioms tame
#print axioms factor
#print axioms digit

end
end Proofs.Beal.VariableOrbitRoomWeighted
