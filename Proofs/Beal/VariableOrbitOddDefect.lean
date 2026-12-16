module

public import Proofs.Beal.VariableOrbitOddTarget
public import Proofs.Beal.VariableOrbitBernoulliParity
import Mathlib.Tactic

/-! # All admissible Jacobi shifts from one polynomial gcd -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDefect
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset
open VariableOrbitGroupPolynomial (ev ev_X ev_repr)
open VariableOrbitProgressionConvolution (R M z z_sq)
open VariableOrbitBernoulliOdd (factor unit)
open VariableOrbitBernoulliParity (col)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitOddTarget (diff)
open VariableOrbitJacobiLinear (Certificate)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "F" => ZMod q
variable (large : 2<p) (odd : Odd q) {g : (ZMod p)ˣ} (hg : orderOf g=p-1)

def defect (q : ℕ) [Fact q.Prime] (g : (ZMod p)ˣ) : (ZMod q)[X] :=
  GCDMonoid.gcd (X^((p-1)/2)+1) (col q g 1)

theorem translate (d : ℕ) :
    ev g ((X:F[X])^d-1) = diff q (g^d)⁻¹ := by
  rw [diff,inv_inv,map_sub,map_one,map_pow,ev_X,←map_pow]

include large hg in
theorem forward (d : ℕ) (h : defect q g ∣ X^d-1) :
    row p q 1 ∣ diff q (g^d)⁻¹ * M p q := by
  let W : F[X] := X^((p-1)/2)+1
  let A := col q g 1
  have a : ev g A = row p q 1 := ev_repr hg (ZMod.card_units p) _
  have w : ev g W * M p q = 0 := by
    unfold W M
    rw [map_add,map_one,VariableOrbitBernoulliOdd.flip large hg]
    linear_combination -z_sq p q
  have dv : EuclideanDomain.gcd W A ∣ X^d-1 :=
    (dvd_gcd (EuclideanDomain.gcd_dvd_left W A) (EuclideanDomain.gcd_dvd_right W A)).trans h
  obtain ⟨b,hb⟩ := dv
  rw [EuclideanDomain.gcd_eq_gcd_ab] at hb
  have e := congrArg (ev g) hb
  rw [translate,map_mul,map_add,map_mul,map_mul,a] at e
  refine ⟨ev g (EuclideanDomain.gcdB W A) * ev g b * M p q,?_⟩
  rw [e]
  linear_combination ev g (EuclideanDomain.gcdA W A) * ev g b * w

include large odd hg in
theorem reverse (d : ℕ) (h : row p q 1 ∣ diff q (g^d)⁻¹ * M p q) :
    defect q g ∣ X^d-1 := by
  let W : F[X] := X^((p-1)/2)+1
  let E : F[X] := 1-X^((p-1)/2)
  let A := col q g 1
  have a : ev g A = row p q 1 := ev_repr hg (ZMod.card_units p) _
  have w : ev g E = M p q := by rw [show E=1-X^((p-1)/2) from rfl,map_sub,map_one,VariableOrbitBernoulliOdd.flip large hg,M]
  have cop : IsCoprime E W := by
    obtain ⟨u,hu⟩ := isUnit_iff_dvd_one.mp (unit odd)
    refine ⟨u,u,?_⟩
    unfold E W
    linear_combination -hu
  obtain ⟨k,eq⟩ := h
  obtain ⟨K,hK⟩ := VariableOrbitGroupPolynomial.onto hg (ZMod.card_units p) k
  have vanish : ev g ((X^d-1)*E - A*K) = 0 := by
    rw [map_sub,map_mul,translate,w,map_mul,a,hK,eq,sub_self]
  have l : defect q g ∣ W := gcd_dvd_left _ _
  have r : defect q g ∣ A := gcd_dvd_right _ _
  have div : W ∣ (X^(p-1)-1 : F[X]) := by
    rw [factor large]
    exact dvd_mul_right _ _
  have c := cop.symm.of_isCoprime_of_dvd_left l
  apply c.dvd_of_dvd_mul_right
  have sub := (l.trans div).trans ((VariableOrbitGroupKernel.kernel hg
    (Nat.sub_pos_of_lt hp.out.one_lt) _).mp vanish)
  simpa only [sub_add_cancel] using dvd_add sub (dvd_mul_of_dvd_left r K)

include large odd hg in
theorem criterion (ne : p≠q) (d : ℕ) :
    (∃ L, Certificate q (g^d)⁻¹ L) ↔ defect q g ∣ X^d-1 := by
  rw [VariableOrbitOddTarget.criterion ne]
  exact ⟨reverse large odd hg d,forward large hg d⟩

#print axioms translate
#print axioms forward
#print axioms reverse
#print axioms criterion

end
end Proofs.Beal.VariableOrbitOddDefect
