module

public import Proofs.Beal.VariableOrbitRayOddInfinity
import Mathlib.Tactic

/-! # Reducedness with the exact coprimality condition

The multiplicative q-power permutation requires only gcd(q,p−1)=1.
Additive Fourier inversion uses only p ≠ q.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOddReduced
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
open MonoidAlgebra

theorem inject (cop : q.Coprime (p-1)) : Function.Injective (fun x : P => x^q) := by
  intro x y eq
  change x^q=y^q at eq
  by_cases hx : x=0
  · rw [hx,zero_pow hq.out.ne_zero] at eq
    exact hx.trans (eq_zero_of_pow_eq_zero eq.symm).symm
  have hy : y≠0 := by
    intro zero
    rw [zero,zero_pow hq.out.ne_zero] at eq
    exact pow_ne_zero _ hx eq
  exact (div_eq_one_iff_eq hy).mp ((pow_eq_one_iff_of_coprime cop).mp
    ⟨by rw [div_pow,eq,div_self (pow_ne_zero _ hy)],
    ZMod.pow_card_sub_one_eq_one (div_ne_zero hx hy)⟩)

open VariableOrbitRayReduced (table)

theorem reduced (cop : q.Coprime (p-1)) (f : P → Q) (zero : table f * table f=0) (a : P) :
    f a=0 := by
  let _ : CharP (MonoidAlgebra Q P) q :=
    (CharP.charP_iff_prime_eq_zero hq.out).mpr (by
      rw [←map_natCast (algebraMap Q (MonoidAlgebra Q P)),CharP.cast_eq_zero Q q,map_zero])
  have nil : table f ^ q = 0 := by
    calc
      _ = table f ^ (2+(q-2)) := congrArg (fun n : ℕ => table f ^ n)
        (Nat.add_sub_of_le hq.out.two_le).symm
      _ = 0 := by rw [pow_add,sq,zero,zero_mul]
  have eq := congrArg (fun z : MonoidAlgebra Q P => z.coeff (a^q)) nil
  simp only [table,sum_pow_char,single_pow,ZMod.pow_card,coeff_sum,
    Finsupp.finsetSum_apply,coeff_single,Finsupp.single_apply,coeff_zero,Finsupp.coe_zero,Pi.zero_apply] at eq
  simpa [show ∀ i : P, i^q=a^q ↔ i=a from fun _ => (inject cop).eq_iff] using eq


open VariableOrbitRayOrbitSum (phase)
open VariableOrbitRayOddConvolution (inversion fourier square)
variable {K : Type*} [Field K] [Algebra (ZMod q) K] {w : K}
local notation "ι" => algebraMap (ZMod q) K

theorem injective (hw : IsPrimitiveRoot w p) (ne : p≠q) (f : MonoidAlgebra Q P)
    (zero : ∀ b, fourier w b f=0) : f=0 := by
  have np : (p:Q) ≠ 0 := (ZMod.natCast_eq_zero_iff p q).not.mpr
    (hq.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq.out hp.out).mpr ne.symm))
  have n : (p:K) ≠ 0 := by
    rw [←map_natCast ι]
    exact (map_ne_zero_iff _ (algebraMap Q K).injective).mpr np
  apply MonoidAlgebra.ext
  ext a
  have e := inversion hw f a
  simp only [zero,zero_mul,sum_const_zero] at e
  exact (map_eq_zero_iff _ (algebraMap Q K).injective).mp
    ((mul_eq_zero.mp e.symm).resolve_right n)

theorem vanishing (hw : IsPrimitiveRoot w p) (ne : p≠q) (cop : q.Coprime (p-1)) (f : P → Q)
    (zero : ∀ b, ∑ i : P, ι (f i)*∑ j : P, ι (f j)*phase w ((b*i)*j)=0) :
    ∀ i, f i = 0 := by
  intro i
  apply reduced cop f _ i
  apply injective hw ne
  intro b
  rw [square,zero]


#print axioms inject
#print axioms reduced
#print axioms injective
#print axioms vanishing
end
end Proofs.Beal.VariableOrbitRayOddReduced
