module

public import Proofs.Beal.VariableDiagonalChecks
import Mathlib.Tactic

/-! # Restricting the auxiliary-prime sieve to a single trace fiber -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepFiber
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableDiagonalChecks (candidate)
open VariableRamifiedSieve (Checks twist coeffs)
variable {ℓ h n p q k : ℕ} [hl : Fact ℓ.Prime]
local notation "R" => ZMod ℓ

theorem cover [NeZero h] (g A B d c e : R) (root : IsPrimitiveRoot g h)
    (na : A*d ≠ 0) (nb : B ≠ 0) (hc : A*(1-d*c)=0) (he : -(A*d)*e=B)
    (x : R) (ok : A*(1-d*x)=0 ∨ (A*(1-d*x))^h=B^h) :
    ∃ i : Fin (h+1), x=c+e*candidate g i := by
  have val : ∃ i : Fin (h+1), A*(1-d*x)=B*candidate g i := by
    rcases ok with z|eq
    · exact ⟨⟨h,Nat.lt_succ_self h⟩,by simp [candidate,z]⟩
    have pow : (A*(1-d*x)/B)^h = 1 := by rw [div_pow,eq,div_self (pow_ne_zero _ nb)]
    obtain ⟨j,hj,w⟩ := root.eq_pow_of_pow_eq_one pow
    refine ⟨⟨j,by omega⟩,?_⟩
    rw [candidate,ite_eq_left hj,w,mul_div_cancel₀ _ nb]
  obtain ⟨i,v⟩ := val
  refine ⟨i,mul_left_cancel₀ na ?_⟩
  linear_combination hc - v + (candidate g i)*he

abbrev Test (p q k ℓ : ℕ) [Fact ℓ.Prime] (equal : Bool) {n : ℕ} (s : Fin n → ZMod ℓ)
    (i : Fin n) (g c e : ZMod ℓ) : Prop :=
  let h := (ℓ-1)/q
  let d := fun j => 2 - s j
  let D := fun j => twist equal (d j)
  let A := (p:ZMod ℓ)^(2*k)
  let B := fun j => (p:ZMod ℓ)^2*D j
  0 < h ∧ g^h = 1 ∧ (∀ j : Fin h, 0 < j.val → g^j.val ≠ 1) ∧
  A*d i ≠ 0 ∧ B i ≠ 0 ∧ A*(1-d i*c)=0 ∧ -(A*d i)*e=B i ∧
  (∀ j : Fin (h+1), ∃ l, let N := A*(1-d l*(c+e*candidate g j))
    N ≠ 0 ∧ N^h ≠ (B l)^h)

theorem verify {equal : Bool} {s : Fin n → R} (i : Fin n) (g c e : R)
    (base : let h := (ℓ-1)/q
            (p:R) ≠ 0 ∧ (p ∣ ℓ-1 ∨ p ∣ ℓ+1) ∧ q*h = ℓ-1 ∧
            (∀ j, s j ≠ 2 ∧ coeffs (s j) p = (1,0)))
    (inf : let h := (ℓ-1)/q
           let d := fun j => 2 - s j
           let D := fun j => twist equal (d j)
           ∃ j l, (d j*D l)^h ≠ (d l*D j)^h)
    (small : Test p q k ℓ equal s i g c e) : Checks p q k ℓ equal s := by
  obtain ⟨np,split,prod,tr⟩ := base
  obtain ⟨pos,one,ord,na,nb,hc,he,all⟩ := small
  let h := (ℓ-1)/q
  let _ : NeZero h := ⟨pos.ne'⟩
  have root : IsPrimitiveRoot g h :=
    IsPrimitiveRoot.mk_of_lt g pos one (fun j hj lt => ord ⟨j,lt⟩ hj)
  refine ⟨np,split,prod,tr,?_,inf⟩
  intro x
  by_contra bad
  push Not at bad
  have no := bad i
  obtain ⟨j,eq⟩ := cover g _ _ _ c e root na nb hc he (x*(1-x)) (or_iff_not_imp_left.mpr (fun hn => Classical.byContradiction fun hn' => no ⟨hn,hn'⟩))
  obtain ⟨l,nl,fail⟩ := all j
  apply bad l
  rw [←eq] at nl fail
  exact ⟨nl,fail⟩

#print axioms cover
#print axioms verify

end
end Proofs.Beal.VariableOrbitSweepFiber
