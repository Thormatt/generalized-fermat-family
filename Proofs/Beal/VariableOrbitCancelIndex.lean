module

public import Proofs.Beal.VariableOrbitCancelCollision
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-! # Recovering two small substitutions from a single root -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelIndex
noncomputable section

open Polynomial
variable {p q v : ℕ} [Fact p.Prime] [Fact q.Prime]
  {K : Type*} [Field K] [Algebra (ZMod q) K] [CharP K q] {w : K}

theorem along {f : (ZMod q)[X]} (zero : aeval w f = 0) (i : ℕ) :
    aeval (w^(q^i)) f = 0 := by
  let φ := algebraMap (ZMod q) K
  let σ := iterateFrobenius K q i
  have fix : σ.comp φ = φ := Subsingleton.elim _ _
  rw [aeval_def,←eval_map] at zero ⊢
  have eq := eval_map_apply (p:=f.map φ) σ w
  rw [Polynomial.map_map,fix,zero,_root_.map_zero,iterateFrobenius_def] at eq
  exact eq

theorem witness (ne : p≠q) (small : v+1<p) (wide : p ≤ v * orderOf (q:ZMod p))
    (hw : IsPrimitiveRoot w p) (f : (ZMod q)[X]) (zero : aeval w f = 0) :
    ∃ a b : ℕ, 0<a ∧ a<b ∧ b≤v+1 ∧
      ∃ z : K, IsPrimitiveRoot z p ∧ aeval (z^a) f = 0 ∧ aeval (z^b) f = 0 := by
  obtain ⟨a,b,pos,lt,le,i,j,eq⟩ := VariableOrbitCancelCollision.collision small wide
  have ha : (a : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt pos (by omega))
  let r := (q:ZMod p)^j / (a:ZMod p)
  have nr : r ≠ 0 := div_ne_zero (pow_ne_zero _ (ZMod.prime_ne_zero p q ne)) ha
  have left : r*(a:ZMod p) = (q:ZMod p)^j := div_mul_cancel₀ _ ha
  have right : r*(b:ZMod p) = (q:ZMod p)^i := by
    apply mul_right_cancel₀ ha
    rw [mul_right_comm,left,mul_comm _ (b:ZMod p),←eq,mul_comm]
  have shift {n t : ℕ} (e : r*(n:ZMod p) = (q:ZMod p)^t) :
      aeval ((w^r.val)^n) f = 0 := by
    have congr : r.val*n ≡ q^t [MOD p] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_pow,e]
    rw [←pow_mul,pow_eq_pow_of_modEq congr hw.pow_eq_one]
    exact along zero _
  exact ⟨a,b,pos,lt,le,w^r.val,hw.pow_of_coprime _ (ZMod.val_coe_unit_coprime
    (Units.mk0 r nr)),shift left,shift right⟩

#print axioms along
#print axioms witness

end
end Proofs.Beal.VariableOrbitCancelIndex
