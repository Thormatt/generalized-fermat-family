module

public import Proofs.Beal.VariableOrbitPrimeCRT
public import Proofs.Beal.VariableOrbitPrimeSigns
import Mathlib.Tactic

/-! # Unbounded primes with one prescribed small nonsquare -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPrimeProgression

open VariableOrbitPrimeCRT (prescribe)
open VariableOrbitPrimeSigns (flip extend two)

variable {q ℓ : ℕ} [Fact q.Prime] [Fact ℓ.Prime]

/-- The prescribed residue r may be any unit, even before imposing the
additional reduction r ≡ −1 modulo q used by the order argument. -/
theorem prime (hq : 5≤q) (lo : ℓ < q) (hi : q < 2*ℓ)
    {r : ZMod (q^2)} (hr : IsUnit r) (n : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), n < p ∧ q < p ∧ p%8=7 ∧ (p:ZMod (q^2))=r ∧
      ∀ i : ℕ, 0 < i → i < q → legendreSym p i = if i=ℓ then -1 else 1 := by
  have large : 2 < ℓ := by omega
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F:=ZMod ℓ)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have nz : u≠0 := by rintro rfl; exact hu (by simp)
  obtain ⟨p,hp,pr,h8,atq,atl,rest⟩ := prescribe lo large hr nz (max n q)
  let _ : Fact p.Prime := ⟨pr⟩
  have h4 : p%4=3 := by omega
  refine ⟨p,inferInstance,(max_lt_iff.mp hp).1,(max_lt_iff.mp hp).2,h8,atq,
    extend hi ?_ ?_⟩
  · rw [flip h4 large.ne',legendreSym.eq_neg_one_iff,Int.cast_neg,Int.cast_natCast,atl]
    exact hu
  intro i pi lt ne
  by_cases eq : i=2
  · subst i
    exact two h8
  let _ : Fact i.Prime := ⟨pi⟩
  rw [flip h4 eq,legendreSym,Int.cast_neg,Int.cast_natCast,rest i pi lt eq ne,
    MulChar.map_one]

theorem infinite (hq : 5≤q) (lo : ℓ < q) (hi : q < 2*ℓ)
    {r : ZMod (q^2)} (hr : IsUnit r) :
    {p : ℕ | ∃ _ : Fact p.Prime, q < p ∧ p%8=7 ∧ (p:ZMod (q^2))=r ∧
      ∀ i : ℕ, 0 < i → i < q → legendreSym p i = if i=ℓ then -1 else 1}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨p,hp,gt,prop⟩ := prime hq lo hi hr n
  exact ⟨p,⟨hp,prop⟩,gt⟩

#print axioms prime
#print axioms infinite
end Proofs.Beal.VariableOrbitPrimeProgression
