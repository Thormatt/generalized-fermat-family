module

public import Proofs.Beal.VariableOrbitOddDeepTranspose
public import Proofs.Beal.VariableOrbitOddDeepReflect
import Mathlib.Tactic

/-! # Convert a vanishing weighted row into the ceiling identity -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepSummation
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentCarry
open VariableOrbitOddDeepTranspose (transpose tail)
open VariableOrbitOddDeepGeometric (weight sum_eq)
variable {q a h : ℕ} [hq : Fact q.Prime] {l d z : ZMod q}

def Equation (l z c : ZMod q) (h : ℕ) : Prop :=
  (h:ZMod q)*c + ∑ n ∈ Ico 1 q, (-(l^n)*(n:ZMod q)⁻¹)*
    ((↑((n*h+q-1)/q : ℕ) : ZMod q) - (1-z^((n*h+q-1)/q))/(1-z)) = 0

theorem sum_weight (ne : z≠1) (v : ℕ) :
    ∑ i ∈ range v, (1-z^i) = (v:ZMod q) - (1-z^v)/(1-z) := by
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sum_eq ne,weight]

theorem equation (nl : l≠0) (na : l^a≠1) (nz : z≠1)
    (e : span q∣a+1) (hh : 0<h) (pow : z^h=1)
    (weighted : ∑ b ∈ range h, (1-z^b)*series a l d (q*b/h) = 0) :
    Equation l z (-series a l d (q-1)) h := by
  let g (b : ℕ) := 1-z^b
  let f (n : ℕ) := -(l^n)*(n:ZMod q)⁻¹
  have h1 (b : ℕ) (hb : b∈range h) :
      (∑ n ∈ Ico 1 q, if q*b/h<n then f n else 0) =
        series a l d (q-1) - series a l d (q*b/h) :=
    (tail nl na d e ((Nat.div_lt_iff_lt_mul hh).mpr
      (Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hq.out.pos))).symm
  have u := transpose hh g f
  rw [sum_congr rfl (fun b hb => congrArg (g b * ·) (h1 b hb))] at u
  simp only [mul_sub,sum_sub_distrib] at u
  have h2 : ∑ b ∈ range h, g b = (h:ZMod q) := by
    simp only [g,sum_weight nz,pow,sub_self,zero_div,sub_zero]
  have u' : (h:ZMod q)*series a l d (q-1) =
      ∑ n ∈ Ico 1 q, f n*((↑((n*h+q-1)/q : ℕ) : ZMod q) - (1-z^((n*h+q-1)/q))/(1-z)) := by
    rw [←h2, sum_mul, ←sub_zero (∑ x ∈ range h, g x * series a l d (q-1)),
      ←weighted]
    simp only [g,sum_weight nz] at u
    exact u
  unfold Equation
  change (h:ZMod q) * -series a l d (q-1) +
    ∑ n ∈ Ico 1 q, f n*((↑((n*h+q-1)/q : ℕ) : ZMod q) - (1-z^((n*h+q-1)/q))/(1-z)) = 0
  rw [←u',mul_neg,neg_add_cancel]

#print axioms equation

end
end Proofs.Beal.VariableOrbitOddDeepSummation
