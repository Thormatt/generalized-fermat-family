module

public import Proofs.Beal.VariableOrbitRoomCubicDivision
import Mathlib.Tactic

/-! # Reading a division point after correction at equal residues -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicReading
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableCusp VariableCover Finset
open VariableOrbitRoomCubicDivision (corrected_division)

variable {R L k : Type*} [CommRing R] [IsDomain R] [CharZero R]
variable [Field L] [Field k] [CharZero k] {π : R →+* L} {ι : R →+* k}
variable {q g m : ℕ} [Fact q.Prime] [CharP L q] [IsAdicComplete (Ideal.span {(q:R)}) R]
variable {x d : R} {S : R → R} [IsDedekindDomain (Cover q (ι d))]
variable {I : Type*} [Fintype I]

variable {T : Multiset R} {u : ℕ → L}

/-- A digit formula restricted to a safe set of residues suffices.
The initial parameters do not need the safety assumption. -/
theorem division (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ y, π y = 0 ↔ (q:R) ∣ y) (hd : (q:R) ∣ x^q+d)
    (hι : Function.Injective ι) (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1) (v : I → R) (w : I → ℤ)
    (b : Fin g → R) (hb : Function.Injective (fun i => π (b i)^2))
    (hm : 1 ≤ m)
    (stamp : Marked π q (radicand q x d) (factors T) T.card m (-mark g u))
    (mom : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (v i)) j = u j)
    (χ : ClassGroup (Cover q (ι d)) →* PowerClasses q k)
    (safe : L → Prop) (value : L → L)
    (sv : ∀ i, safe (π (v i))) (sb : ∀ i, safe (π (b i)))
    (eval : ∀ y : R, safe (π y) → Reads q π ι (χ (pointClass hι hs y)) (value (π y))) :
    ∃ U : ClassGroup (Cover q (ι d)), (T.map (pointClass hι hs)).prod = U^(q^m:ℕ) ∧
      Reads q π ι (χ U) (∑ i, w i • value (π (v i))) := by
  obtain ⟨a,ha,e⟩ := corrected_division hg hgpos surj ker hd hι hs hr v w b hb hm stamp mom
  refine ⟨_,e,?_⟩
  let f := pointClass hι hs
  have first : Reads q π ι (∏ y, χ (f (v y))^w y) (∑ y, w y • value (π (v y))) :=
    Reads.prod _ (fun y _ => (eval _ (sv y)).zpow _)
  have second : Reads q π ι (∏ y, χ (f (b y)) / χ (f (a y))) 0 := by
    have zero (y : Fin g) : Reads q π ι (χ (f (b y)) / χ (f (a y))) 0 := by
      have h := (eval _ (sb y)).div (eval (a y) (by rw [ha y]; exact sb y))
      rwa [ha y,sub_self] at h
    simpa only [sum_const_zero] using Reads.prod univ (fun y _ => zero y)
  simp only [map_mul,map_prod,map_zpow,_root_.map_div]
  simpa only [add_zero] using first.mul second

#print axioms division

end
end Proofs.Beal.VariableOrbitRoomCubicReading
