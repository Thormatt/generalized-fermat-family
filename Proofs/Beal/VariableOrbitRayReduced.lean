module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # The multiplicative convolution square cannot vanish -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayReduced
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
open MonoidAlgebra

theorem inject (lt : p < q) : Function.Injective (fun x : P => x^q) := by
  intro x y eq
  change x^q=y^q at eq
  by_cases hx : x=0
  · rw [hx,zero_pow hq.out.ne_zero] at eq
    exact hx.trans (eq_zero_of_pow_eq_zero eq.symm).symm
  have hy : y≠0 := by
    intro zero
    rw [zero,zero_pow hq.out.ne_zero] at eq
    exact pow_ne_zero _ hx eq
  have cop : q.Coprime (p-1) := hq.out.coprime_iff_not_dvd.mpr
    (fun dv => by have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) dv;omega)
  exact (div_eq_one_iff_eq hy).mp ((pow_eq_one_iff_of_coprime cop).mp
    ⟨by rw [div_pow,eq,div_self (pow_ne_zero _ hy)],
    ZMod.pow_card_sub_one_eq_one (div_ne_zero hx hy)⟩)

def table (f : P → Q) : MonoidAlgebra Q P := ∑ i, single i (f i)

theorem reduced (lt : p < q) (f : P → Q) (zero : table f * table f=0) (a : P) :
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
  simpa [show ∀ i : P, i^q=a^q ↔ i=a from fun _ => (inject lt).eq_iff] using eq

#print axioms reduced

end
end Proofs.Beal.VariableOrbitRayReduced
