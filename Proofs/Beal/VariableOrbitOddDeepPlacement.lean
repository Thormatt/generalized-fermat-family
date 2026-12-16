module

public import Proofs.Beal.VariableOrbitOddDeepAudit
import Mathlib.Tactic

/-! # A divisibility obstruction for all three placements and all multiples -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepPlacement
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddDeepAudit (Forces)
variable {p q : ℕ} [hq : Fact q.Prime] {A B C : ℕ}

def Placements (p q : ℕ) : Prop :=
  ∀ {A B C x y z : ℕ}, A≠0 → B≠0 → C≠0 →
    ((p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z)) → A^x+B^y=C^z →
    q∣A*B*C ∨ 1 < Finset.gcd {A,B,C} id

omit hq in
theorem common (ha : A≠0) (h : A.gcd (B.gcd C) ≠ 1) : 1 < Finset.gcd {A,B,C} id := by
  have hn : A.gcd (B.gcd C) ≠ 0 := fun e => ha ((Nat.gcd_eq_zero_iff.mp e).1)
  simpa [Finset.gcd_insert,Finset.gcd_singleton,gcd_eq_nat_gcd] using
    (show 1 < A.gcd (B.gcd C) by omega)

omit hq in
theorem right (h : Forces p q) (ha : A≠0) (off : ¬q∣A*B*C) (eq : A^p+B^p=C^q) :
    1 < Finset.gcd {A,B,C} id := by
  apply common ha
  intro hg
  apply off
  have t := h (a:=(A:ℤ)) (b:=(B:ℤ)) (c:=(C:ℤ))
    (by change (A.gcd B).gcd C=1; rwa [Nat.gcd_assoc]) (by exact_mod_cast eq)
  exact_mod_cast t

omit hq in
theorem left (h : Forces p q) (ho : Odd p) (ha : A≠0) (off : ¬q∣A*B*C)
    (eq : A^q+B^p=C^p) : 1 < Finset.gcd {A,B,C} id := by
  apply common ha
  intro hg
  apply off
  have t := h (a:=(C:ℤ)) (b:=-(B:ℤ)) (c:=(A:ℤ))
    (by rw [Int.gcd_neg];change (C.gcd B).gcd A=1; rwa [Nat.gcd_comm _ A,Nat.gcd_comm C B])
    (by rw [ho.neg_pow,←sub_eq_add_neg,sub_eq_iff_eq_add]; exact_mod_cast eq.symm)
  rw [show (C:ℤ)* -B*A= -((A:ℤ)*B*C) by ring, dvd_neg] at t
  exact_mod_cast t

theorem powers {i j k : ℕ} (off : ¬q∣A*B*C) : ¬q∣A^i*B^j*C^k := by
  simp only [hq.out.dvd_mul] at off ⊢
  exact fun h => off (h.imp (fun h' => h'.imp hq.out.dvd_of_dvd_pow hq.out.dvd_of_dvd_pow)
    hq.out.dvd_of_dvd_pow)

theorem multiples (h : Forces p q) (ho : Odd p) : Placements p q := by
  intro A B C x y z ha hb hc sig eq
  by_cases off : q∣A*B*C
  · exact .inl off
  right
  rcases sig with ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ | ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ |
    ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩
  · rw [Nat.mul_comm p i,Nat.mul_comm p j,Nat.mul_comm q k,pow_mul,pow_mul,pow_mul] at eq
    exact one_lt_gcd_of_pow ha (right h (pow_ne_zero i ha) (powers off) eq)
  · rw [Nat.mul_comm q i,Nat.mul_comm p j,Nat.mul_comm p k,pow_mul,pow_mul,pow_mul] at eq
    exact one_lt_gcd_of_pow ha (left h ho (pow_ne_zero i ha) (powers off) eq)
  rw [Nat.mul_comm p i,Nat.mul_comm q j,Nat.mul_comm p k,pow_mul,pow_mul,pow_mul,add_comm] at eq
  rw [Finset.insert_comm]
  rw [Nat.mul_comm A B] at off
  exact one_lt_gcd_of_pow hb (left h ho (pow_ne_zero j hb) (powers off) eq)

#print axioms multiples

end
end Proofs.Beal.VariableOrbitOddDeepPlacement
