module

public import Proofs.Beal.VariableOrbitTameNormalize
import Mathlib.Tactic

/-! # The subgroup of differences invisible at a chosen place -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTamePlaces
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitTameNormalize VariableOrbitCubicTransfer
variable {G F : Type*} [CommGroup G] [CommGroup F]
    (P : Subgroup G) (J S τ : G →* G) (f : G →* F) (b : ℕ)

def differences : Subgroup G :=
  (space P J S b ⊓ f.ker).map (τ / MonoidHom.id G)

theorem mem {d : G} :
    d ∈ differences P J S τ f b ↔ ∃ x ∈ space P J S b, f x=1 ∧ τ x/x=d := by
  change (∃ x, (x ∈ space P J S b ∧ f x=1) ∧ τ x/x=d) ↔ _
  simp only [and_assoc]

theorem outside {d : G} :
    d ∉ differences P J S τ f b ↔ Detects τ J S f (· ∈ P) b d := by
  rw [mem]
  constructor
  · intro h x hx neg wt eq zero
    exact h ⟨x,⟨hx,neg,wt⟩,zero,eq⟩
  · rintro det ⟨x,⟨hx,neg,wt⟩,zero,eq⟩
    exact det x hx neg wt eq zero

theorem unscale (A : Subgroup G) {d : G} {u q : ℕ} (cop : Nat.Coprime u q)
    (exp : d^q=1) (hd : d^u ∈ A) : d ∈ A := by
  have c : IsCoprime (u:ℤ) (q:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr
    (by simpa using cop.gcd_eq_one)
  obtain ⟨i,j,e⟩ := c
  have h := A.zpow_mem hd i
  rw [←zpow_natCast,←zpow_mul,mul_comm _ i,
      show i*(u:ℤ)=1-j*q by linear_combination e,zpow_sub,zpow_one,mul_comm j (q:ℤ),
      zpow_mul,zpow_natCast,exp,one_zpow,inv_one,mul_one] at h
  exact h

variable (R : G →* G) (stable : ∀ z ∈ P, R z ∈ P)
  (jr : Function.Commute J R) (sr : Function.Commute S R)

include stable jr sr in
theorem acts {x : G} (hx : x ∈ space P J S b) : R x ∈ space P J S b := by
  obtain ⟨a,c,d⟩ := hx
  exact ⟨stable x a, by rw [jr _,c,map_inv], by rw [sr _,d,map_pow]⟩

variable {r q : ℕ} (conj : ∀ z, τ (R z)=R (τ^[r] z))
    (cop : r.Coprime q) (tors : ∀ z : G, z^q=1)

include stable jr sr conj cop tors in
theorem rotated {x d : G} (hx : x ∈ space P J S b) (fixed : τ d=d)
    (eq : τ x/x=d) (zero : f (R x)=1) : R d ∈ differences P J S τ f b := by
  apply unscale _ cop (tors _)
  exact (mem P J S τ f b).mpr
    ⟨R x,acts P J S b R stable jr sr hx,zero,VariableOrbitCubicTrace.rotated R τ conj fixed eq⟩

/-- Membership on a local line can be replaced by fixedness of the restriction. -/
theorem fixed_of_line {x d : G} (base : S d=d)
    (stable : ∀ z, f z=1 → f (S z)=1) (line : ∃ n : ℤ, f x=f d^n) :
    f (S x)=f x := by
  obtain ⟨n,hn⟩ := line
  have h := stable (x/d^n) (by rw [map_div,map_zpow,hn,div_self'])
  rw [map_div,map_zpow,base,map_div,map_zpow,div_eq_one] at h
  exact h.trans hn.symm

#print axioms mem
#print axioms outside
#print axioms unscale
#print axioms rotated
#print axioms fixed_of_line

end
end Proofs.Beal.VariableOrbitTamePlaces
