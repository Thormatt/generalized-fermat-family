module

public import Proofs.Beal.VariableOrbitProjectFrob
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic

/-! # A nonfixed sum of leading ordinates detects the projected character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectSignal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectFrob
variable {R K : Type*} [CommRing R] [Field K] {red : R →+* K}
  {π t : R} {I : Type*} [Fintype I] {u : I → R} {a : I → K}

/-- The signed ratio is evaluated as a quotient of two products. -/
def minus (u : I → R) : R := ∏ i, (1-u i)
def plus (u : I → R) : R := ∏ i, (1+u i)

theorem products (zero : red t=0) (lead : ∀ i, ∃ v, u i=t*v ∧ red v=a i) :
    First red t (minus u) (-(∑ i, a i)) ∧ First red t (plus u) (∑ i, a i) := by
  constructor
  · rw [←Finset.sum_neg_distrib]
    apply First.prod _ zero
    intro i
    obtain ⟨v,h,r⟩ := lead i
    exact ⟨-v,by rw [h,mul_neg,←sub_eq_add_neg],by rw [map_neg,r]⟩
  apply First.prod _ zero
  intro i
  obtain ⟨v,h,r⟩ := lead i
  exact ⟨v,by rw [h],r⟩

theorem unit [IsLocalRing R] {x : R} (h : red x=1) : IsUnit x := by
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self x).resolve_right fun e => ?_
  exact (e.map red).ne_zero (by rw [map_sub,map_one,h,sub_self])

variable {q : ℕ} [hp : Fact q.Prime] [CharP K q] {φ : R →+* R}

theorem read (zero : red t=0) (fix : φ t=t) (fro : ∀ v, red (φ v)=red v^q)
    (lead : ∀ i, ∃ v, u i=t*v ∧ red v=a i) :
    let S := ∑ i, a i
    First red t ((minus u * φ (plus u))^2) (2*(-S+S^q)) ∧
      First red t ((plus u * φ (minus u))^2) (2*(S-S^q)) := by
  obtain ⟨h,k⟩ := products zero lead
  refine ⟨(h.mul (k.frobenius fix fro) zero).square zero,?_⟩
  have e : (-(∑ i, a i))^q = -(∑ i, a i)^q := by
    simpa only [zero_sub,zero_pow hp.out.ne_zero] using sub_pow_char (0:K) (∑ i, a i)
  simpa only [e,sub_eq_add_neg] using (k.mul (h.frobenius fix fro) zero).square zero

variable [IsLocalRing R] [IsDomain R] [IsIntegrallyClosed R]
  {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]
local notation "ι" => algebraMap R L

theorem detect (ker : ∀ v, red v=0 ↔ π ∣ v) (ram : π^(q-1) ∣ (q:R)) (nz : π≠0)
    (two : (2:K)≠0) (fix : φ π=π) (fro : ∀ v, red (φ v)=red v^q)
    (lead : ∀ i, ∃ v, u i=π^(q-1)*v ∧ red v=a i)
    (live : (∑ i, a i)≠(∑ i, a i)^q) :
    ¬ ∃ w : L, w^q=ι ((minus u * φ (plus u))^2) / ι ((plus u * φ (minus u))^2) := by
  have zero : red (π^(q-1))=0 := (ker _).mpr
    (dvd_pow_self _ (Nat.sub_pos_of_lt hp.out.one_lt).ne')
  obtain ⟨h,k⟩ := read zero (by rw [map_pow,fix] : φ (π^(q-1))=π^(q-1)) fro lead
  apply distinguish ker ram nz (unit (k.residue zero)) h k
  intro e
  apply mul_ne_zero two (sub_ne_zero.mpr live)
  have eq := mul_left_cancel₀ two e
  linear_combination -eq

#print axioms products
#print axioms read
#print axioms detect

end
end Proofs.Beal.VariableOrbitProjectSignal
