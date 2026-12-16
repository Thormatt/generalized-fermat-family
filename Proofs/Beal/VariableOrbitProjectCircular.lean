module

public import Proofs.Beal.VariableOrbitProjectWords
import Mathlib.Tactic

/-! # The doubled and quadrupled circular units and the coordinate axis -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectCircular
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableUnits
open VariableOrbitRayUnitTransfer (Test)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)
variable [IsCMField K]
local notation "δ" => delta hz
local notation "η" => (4-δ)
local notation "Ω" => O K

theorem twice (odd : Odd p) :
    delta (hz.pow_of_coprime 2 odd.coprime_two_left) = δ*η := by
  apply FaithfulSMul.algebraMap_injective Ω K
  rw [map_mul,map_sub,map_ofNat,map_delta,map_delta]
  have nz := hz.ne_zero hp.out.ne_zero
  field_simp
  ring

theorem indices (large : 7≤p) (odd : Odd p) :
    ∃ j k : J p, j ≠ k ∧ (circular hz j : Ω) = η ∧
      (circular hz k : Ω) = η * (4-delta (hz.pow_of_coprime 2 odd.coprime_two_left)) := by
  let j : J p := ⟨0,by omega⟩
  let k : J p := ⟨if p=7 then 1 else 2,by obtain ⟨a,e⟩ := odd; split <;> omega⟩
  have diff : j≠k := by
    intro h
    have e := congrArg Fin.val h
    simp only [j,k] at e
    split at e <;> omega
  have first : (circular hz j : Ω) = η := by
    apply mul_left_cancel₀ (delta_ne_zero hz)
    rw [circular_spec,←twice hz odd]
  refine ⟨j,k,diff,first,?_⟩
  apply mul_left_cancel₀ (delta_ne_zero hz)
  rw [circular_spec,←mul_assoc,←twice hz odd,←twice _ odd]
  apply FaithfulSMul.algebraMap_injective Ω K
  rw [map_delta,map_delta,←pow_mul,show 2*2=4 by rfl]
  by_cases seven : p=7
  · have inv : z^(k.val+2)=(z^4)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_add,show k.val+2+4=p by simp [k,seven],hz.pow_eq_one]
    rw [inv,inv_inv,add_comm (z^4)⁻¹]
  rw [show k.val+2=4 by simp [k,seven]]

omit [NumberField K] [IsCMField K] in
private theorem cast_dvd {m : ℕ} {u : ℤ} (dv : (m:ℤ)^2 ∣ u) : (m:Ω)^2 ∣ (u:Ω) := by
  simpa only [Int.coe_castRingHom,Int.cast_pow,Int.cast_natCast] using
    map_dvd (Int.castRingHom Ω) dv

/-- A single column already excludes a product divisible by q². -/
theorem axis (large : 7≤p) (test : Test q hz) {a b t : ℤ} {Y : Ω}
    (ht : ¬(q:ℤ) ∣ t) (hs : ¬(q:ℤ) ∣ a+b)
    (eq : (t:Ω)*quadratic hz a b=η*Y^q) (axis : (q:ℤ)^2 ∣ a*b) : False := by
  have odd := hp.out.odd_of_ne_two (by omega)
  obtain ⟨j,_,_,hj,_⟩ := indices hz large odd
  have prime := Nat.prime_iff_prime_int.mp hq.out
  have good : ¬ (q:ℤ) ∣ t*(a+b)^2 := by
    intro h
    exact (prime.dvd_or_dvd h).elim ht (fun e => hs (prime.dvd_of_dvd_pow e))
  have dv : (q:Ω)^2 ∣ (circular hz j:Ω)*Y^q - ((t*(a+b)^2:ℤ):Ω) := by
    rw [hj,←eq,quadratic,Int.cast_mul,Int.cast_pow,Int.cast_add]
    convert dvd_mul_of_dvd_left (cast_dvd (K:=K) axis) (-((t:Ω)*δ)) using 1
    rw [Int.cast_mul]
    ring
  apply VariableOrbitProjectWords.single hz test j (n:=1) one_pos hq.out.one_lt
    (embed K Y) _ good
  simpa only [map_pow,map_sub,map_mul,map_natCast,map_intCast,pow_one] using
    map_dvd (embed K) dv

#print axioms twice
#print axioms indices
#print axioms axis

end
end Proofs.Beal.VariableOrbitProjectCircular
