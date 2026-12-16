module

public import Proofs.Beal.VariableOrbitSevenVirtual
public import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic

/-! # Descending divisibility of all finite orders through a small extension -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTopOrder
open NumberField IsDedekindDomain
open VariableCover VariableLocalization VariableExclusion
noncomputable section
set_option maxHeartbeats 1200000

variable {B E : Type*} [Field B] [Field E] [NumberField B] [NumberField E] [Algebra B E]

theorem bound (P : HeightOneSpectrum (𝓞 B)) (Q : HeightOneSpectrum (𝓞 E))
    [Q.asIdeal.LiesOver P.asIdeal] :
    Q.asIdeal.ramificationIdx (𝓞 B) ≤ Module.finrank B E := by
  let _ : Fintype (P.asIdeal.primesOver (𝓞 E)) :=
    (Algebra.QuasiFinite.finite_primesOver _).fintype
  let a : P.asIdeal.primesOver (𝓞 E) := ⟨Q.asIdeal,Q.isPrime,inferInstance⟩
  have eq := Ideal.sum_ramification_inertia_eq_finrank P.asIdeal (𝓞 E)
  rw [← IsFractionRing.finrank_eq (𝓞 B) B (𝓞 E) E] at eq
  refine (Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos Q.asIdeal (𝓞 B))).trans ?_
  rw [← eq]
  exact Finset.single_le_sum (f := fun a : P.asIdeal.primesOver (𝓞 E) =>
    a.1.ramificationIdx (𝓞 B) * a.1.inertiaDeg (𝓞 B)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)

variable {q : ℕ} [hq : Fact q.Prime]

/-- No unramifiedness assumption is needed. At every prime the ramification
index is positive and bounded by the extension degree, hence prime to q. -/
theorem descend (small : Module.finrank B E < q) {x : Bˣ} {y : Eˣ}
    (eq : powerMap q (algebraMap B E) (powerClass q x) = powerClass q y)
    (virt : ∀ Q : HeightOneSpectrum (𝓞 E), (q:ℤ) ∣ WithZero.log (Q.valuation E (y:E)))
    (P : HeightOneSpectrum (𝓞 B)) :
    (q:ℤ) ∣ WithZero.log (P.valuation B (x:B)) := by
  obtain ⟨a⟩ := P.asIdeal.nonempty_primesOver (S := 𝓞 E)
  let Q : HeightOneSpectrum (𝓞 E) :=
    ⟨a.1,a.2.1,Ideal.ne_bot_of_mem_primesOver P.ne_bot a.2⟩
  have : Q.asIdeal.LiesOver P.asIdeal := a.2.2
  have h := VariableOrbitSevenVirtual.transfer (x := Units.map (algebraMap B E).toMonoidHom x)
    eq Q (virt Q)
  change (q:ℤ) ∣ WithZero.log (Q.valuation E (algebraMap B E (x:B))) at h
  rw [← P.valuation_liesOver E Q (x:B), WithZero.log_pow, nsmul_eq_mul] at h
  have nd : ¬q ∣ Q.asIdeal.ramificationIdx (𝓞 B) :=
    Nat.not_dvd_of_pos_of_lt (Ideal.ramificationIdx_pos (𝓞 B) Q.asIdeal)
      ((bound P Q).trans_lt small)
  exact ((Nat.prime_iff_prime_int.mp hq.out).dvd_mul.mp h).resolve_left
    (fun hd => nd (Int.natCast_dvd_natCast.mp hd))

#print axioms descend

end
end Proofs.Beal.VariableOrbitRayTopOrder
