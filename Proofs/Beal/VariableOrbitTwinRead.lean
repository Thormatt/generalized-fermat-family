module

public import Proofs.Beal.VariableOrbitRankReads
import Mathlib.Tactic

/-! # A split endpoint ratio is the ratio of its leading tangents -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinRead
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankDigit VariableCusp VariableCover VariableOrbitRankReads
variable {R L k : Type*} [CommRing R] [Field L] [Field k]
    {q : ℕ} [hq : Fact q.Prime] [CharP L q] {π : R →+* L} {ι : R →+* k}
    {C : Type*} [CommGroup C] {η : PowerClasses q k →* C} {i : ZMod q →+* L}
    {T : PowerClasses q k} {s B M v₁ v₂ : ZMod q} {a₁ a₂ : C}

theorem scalar (ns : s≠0) (B M v : ZMod q) : digit q s B M v = s * B * v := by
  have p : s^(q-1)=1 := by
    apply mul_right_cancel₀ ns
    rw [one_mul,←pow_succ,Nat.sub_add_cancel hq.out.one_le,ZMod.pow_card]
  change (s*B+M)^q * v^q - M*s^(q-1)*v=_
  rw [p,ZMod.pow_card,ZMod.pow_card]
  ring

theorem cancel (two : (2:L) ≠ 0) (ht : Reads q π ι T (2*i s))
    (ker : ∀ U, η U=1 → ∃ n : ℤ, U=T^n) (det : ∀ y, Reads q π ι 1 y → y=0)
    (ns : s≠0) (nb : B≠0)
    (h₁ : Records q π ι η i (i s) a₁ (digit q s B M v₁))
    (h₂ : Records q π ι η i (i s) a₂ (digit q s B M v₂))
    (n : ℕ) (eq : a₂=a₁^n) : v₂=(n:ZMod q)*v₁ := by
  rw [eq] at h₂
  have e := Records.unique two ht ker det h₂ (h₁.pow n)
  rw [scalar ns,scalar ns,nsmul_eq_mul,mul_left_comm (n:ZMod q)] at e
  exact mul_left_cancel₀ (mul_ne_zero ns nb) e

#print axioms scalar
#print axioms cancel

end
end Proofs.Beal.VariableOrbitTwinRead
