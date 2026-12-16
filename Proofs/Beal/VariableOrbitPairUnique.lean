module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Ordered representations of products of two primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairUnique

open Finset
set_option maxHeartbeats 1000000

def products (Q : Finset ℕ) : Finset ℕ := (Q ×ˢ Q).image (fun t => t.1*t.2)

def squares (Q : Finset ℕ) : Finset ℕ := Q.image (fun n => n*n)

theorem card_products (Q : Finset ℕ) : (products Q).card ≤ Q.card^2 := by
  unfold products
  exact card_image_le.trans (by rw [card_product,sq])

theorem card_squares (Q : Finset ℕ) : (squares Q).card ≤ Q.card := card_image_le

theorem mem_products {Q : Finset ℕ} {n : ℕ} :
    n ∈ products Q ↔ ∃ a ∈ Q, ∃ b ∈ Q, a*b=n := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,mem,eq⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp mem).1,b,(mem_product.mp mem).2,eq⟩
  rintro ⟨a,ha,b,hb,eq⟩
  exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,eq⟩

theorem mem_squares {Q : Finset ℕ} {n : ℕ} :
    n ∈ squares Q ↔ ∃ a ∈ Q, a*a=n := mem_image

theorem subset (Q : Finset ℕ) : squares Q ⊆ products Q := by
  intro n h
  obtain ⟨a,ha,eq⟩ := mem_squares.mp h
  exact mem_products.mpr ⟨a,ha,a,ha,eq⟩

theorem unique {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime) (hd : d.Prime)
    (e : a*b = c*d) : a=c ∧ b=d ∨ a=d ∧ b=c := by
  rcases ha.dvd_mul.mp (show a ∣ c*d by rw [←e]; exact dvd_mul_right ..) with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq ha hc).mp h
    subst c
    exact Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.pos e⟩
  have eq := (Nat.prime_dvd_prime_iff_eq ha hd).mp h
  subst d
  rw [mul_comm c] at e
  exact Or.inr ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.pos e⟩

theorem multiplicity (Q : Finset ℕ) (pr : ∀ n ∈ Q, n.Prime) {n : ℕ}
    (mem : n ∈ products Q) :
    #{t ∈ Q ×ˢ Q | t.1*t.2=n} + (if n ∈ squares Q then 1 else 0) = 2 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_products.mp mem
  have eq : {t ∈ Q ×ˢ Q | t.1*t.2=a*b} = {(a,b),(b,a)} := by
    ext ⟨c,d⟩
    simp only [mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hc,_⟩,e⟩
      exact unique (pr c hc) (pr a ha) (pr b hb) e
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨⟨ha,hb⟩,rfl⟩
    exact ⟨⟨hb,ha⟩,mul_comm ..⟩
  have square : a*b ∈ squares Q ↔ a=b := by
    constructor
    · intro h
      obtain ⟨c,hc,e⟩ := mem_squares.mp h
      rcases unique (pr a ha) (pr c hc) (pr c hc) e.symm with ⟨ac,bc⟩|⟨ac,bc⟩ <;>
        exact ac.trans bc.symm
    rintro rfl
    exact mem_squares.mpr ⟨a,ha,rfl⟩
  simp only [eq,square]
  by_cases h : a=b
  · subst b
    simp
  simp [h]

#print axioms mem_products
#print axioms multiplicity

end Proofs.Beal.VariableOrbitPairUnique
